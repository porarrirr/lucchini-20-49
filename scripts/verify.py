#!/usr/bin/env python3
"""Build, replay, and audit the project using the pinned Lean toolchain."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from generate_status import STATUS, load_graph, render


ROOT = Path(__file__).resolve().parents[1]
TARGET_DIGEST = "203d55dabb025f9a465013b86d37a83df72971677df0a5e8894bd16a458d83cc"
MODULE_PATH = re.compile(r"Lucchini/(?:[A-Za-z][A-Za-z0-9_]*/)*[A-Za-z][A-Za-z0-9_]*\.lean")
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|unsafe|run_cmd|run_elab|run_tac|"
    r"initialize|builtin_initialize|elab|elab_rules|macro|macro_rules|by_elab|"
    r"extern|implemented_by|debug\.skipKernelTC)\b|\+native\b|#eval\b"
)


LEAN_TOKEN = re.compile(r'--|/-|"(?:\\.|[^"\\])*"|«[^»]*»', re.DOTALL)
COMMENT_TOKEN = re.compile(r"/-|-/")


def strip_comments(source):
    chunks = []
    start = 0
    cursor = 0
    while match := LEAN_TOKEN.search(source, cursor):
        cursor = match.end()
        if match[0] == "--":
            newline = source.find("\n", cursor)
            cursor = len(source) if newline == -1 else newline
        elif match[0] == "/-":
            depth = 1
            while depth and (delimiter := COMMENT_TOKEN.search(source, cursor)):
                depth += 1 if delimiter[0] == "/-" else -1
                cursor = delimiter.end()
            if depth:
                cursor = len(source)
        else:
            continue
        comment = source[match.start():cursor]
        chunks.extend((source[start:match.start()], "\n" * comment.count("\n"), " "))
        start = cursor
    chunks.append(source[start:])
    return "".join(chunks)


def run(*command, env=None):
    subprocess.run(command, cwd=ROOT, check=True, env=env)


def replay_modules(modules, env):
    # Lean 4.36.0's prefix replay can crash when it replays several project
    # modules in one process. Keep every source-validated module in the audit.
    for module in modules:
        run("lake", "env", "leanchecker", "--verbose", module, env=env)


def project_modules(*, check_sources=True):
    modules = []
    if (ROOT / "Lucchini").is_symlink():
        raise SystemExit("Lucchini/ must be a real directory.")
    for directory, subdirectories, files in os.walk(ROOT):
        subdirectories[:] = sorted(set(subdirectories) - {".git", ".lake", "__pycache__"})
        if Path(directory).is_relative_to(ROOT / "Lucchini"):
            for name in subdirectories:
                path = Path(directory) / name
                if path.is_symlink():
                    raise SystemExit(f"Symlinked Lean module directory: {path.relative_to(ROOT)}")
        for name in sorted(files):
            path = Path(directory) / name
            if path.suffix != ".lean":
                continue
            relative = path.relative_to(ROOT).as_posix()
            if path.is_symlink() or not MODULE_PATH.fullmatch(relative):
                raise SystemExit(f"Invalid Lean module path: {relative}")
            if check_sources:
                text = strip_comments(path.read_text(encoding="utf-8"))
                if match := FORBIDDEN.search(text):
                    line = text.count("\n", 0, match.start()) + 1
                    raise SystemExit(f"{relative}:{line}: disallowed token {match[0]!r}")
            modules.append(relative.removesuffix(".lean").replace("/", "."))
    return sorted(modules)


def lean_name(name):
    return f"({json.dumps(name)}.toName)"


def import_report_command(modules):
    names = ", ".join(lean_name(module) for module in modules)
    template = (ROOT / "scripts" / "Imports.lean.in").read_text(encoding="utf-8")
    return f"{template}\nset_option maxHeartbeats 0 in\nrun_cmd reportImports [{names}]\n"


def parse_import_report(output, modules):
    metrics = {
        module: {"direct_imports": int(direct), "transitive_imports": int(transitive)}
        for module, direct, transitive in re.findall(
            r"RESEARCH_IMPORTS (\S+) (\d+) (\d+)", output
        )
    }
    if set(metrics) != set(modules):
        raise SystemExit("Lean did not report imports for every requested module.")
    return metrics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-result", action="store_true",
                        help="Fail unless Lucchini/Result.lean verifies.")
    parser.add_argument("--report", type=Path, help="Write verified module import counts as JSON.")
    parser.add_argument("--update-status", action="store_true",
                        help="Write STATUS.md after successful Lean verification.")
    args = parser.parse_args()
    if sha256((ROOT / "Lucchini" / "Target.lean").read_bytes()).hexdigest() != TARGET_DIGEST:
        raise SystemExit("Lucchini/Target.lean differs from the fixed statement source.")
    if args.report:
        args.report.unlink(missing_ok=True)
    graph, reachable = load_graph()
    nodes = graph["nodes"]
    modules = project_modules()
    if args.require_result and "Lucchini.Result" not in modules:
        raise SystemExit("No final theorem: Lucchini/Result.lean is absent.")

    run("lake", "build")
    replay_env = dict(os.environ)
    replay_env.setdefault("LEAN_NUM_THREADS", "2")
    replay_modules(modules, replay_env)

    with tempfile.TemporaryDirectory() as directory:
        audit = Path(directory) / "Audit.lean"
        imports = ["Lean", "Lean.Util.CollectAxioms", "Lean.Util.FoldConsts", *modules]
        declarations = [f"({lean_name(node['declaration'])}, {lean_name(node['module'])})"
                        for node in nodes.values() if node["state"] == "formal"]
        links = [f"({lean_name(node['declaration'])}, {lean_name(nodes[dependency]['declaration'])})"
                 for node in nodes.values() for dependency in node["linked"]]
        arguments = " ".join("[" + ", ".join(items) + "]"
                             for items in (declarations, links))
        audit.write_text(
            "".join(f"import {module}\n" for module in imports)
            + (ROOT / "scripts" / "Audit.lean.in").read_text(encoding="utf-8")
            + f"\nset_option maxHeartbeats 0 in\nrun_cmd auditGraph {arguments}\n"
            + (import_report_command(modules) if args.report else ""),
            encoding="utf-8",
        )
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(audit)],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "Lucchini.Result" in modules:
            run("lake", "env", "leanchecker", "--fresh", "--verbose", "Lucchini.Result",
                env=replay_env)
        expected_status = render(graph, reachable)
        if args.update_status:
            STATUS.write_text(expected_status, encoding="utf-8")
        elif not STATUS.exists() or STATUS.read_text(encoding="utf-8") != expected_status:
            raise SystemExit("STATUS.md is stale. Run python3 scripts/generate_status.py.")
        if args.report:
            metrics = parse_import_report(result.stdout, modules)
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
