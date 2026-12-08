#!/usr/bin/env python3
"""Build, replay, and audit the project using the pinned Lean toolchain."""

import argparse
from hashlib import sha256
import json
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


def run(*command):
    subprocess.run(command, cwd=ROOT, check=True)


def project_modules():
    modules = []
    for path in sorted((ROOT / "Lucchini").rglob("*")):
        if path.is_symlink():
            raise SystemExit(f"Symlinks are disallowed in the proof tree: {path}")
        if path.suffix != ".lean":
            continue
        relative = path.relative_to(ROOT).as_posix()
        if not MODULE_PATH.fullmatch(relative):
            raise SystemExit(f"Invalid Lean module path: {relative}")
        text = path.read_text(encoding="utf-8")
        if match := FORBIDDEN.search(text):
            line = text.count("\n", 0, match.start()) + 1
            raise SystemExit(f"{relative}:{line}: disallowed token {match[0]!r}")
        modules.append(relative.removesuffix(".lean").replace("/", "."))
    return modules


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
    for module in modules:
        print(f"Kernel replay: {module}", flush=True)
        run("lake", "env", "leanchecker", module)

    with tempfile.TemporaryDirectory() as directory:
        audit = Path(directory) / "Audit.lean"
        imports = ["Lean", "Lean.Util.CollectAxioms", "Lean.Util.FoldConsts", *modules]
        declarations = [f"(`{node['declaration']}, `{node['module']})"
                        for node in nodes.values() if node["state"] == "formal"]
        links = [f"(`{node['declaration']}, `{nodes[dependency]['declaration']})"
                 for node in nodes.values() for dependency in node["linked"]]
        measured_modules = [f"`{module}" for module in modules] if args.report else []
        arguments = " ".join("[" + ", ".join(items) + "]"
                             for items in (declarations, links, measured_modules))
        audit.write_text(
            "".join(f"import {module}\n" for module in imports)
            + (ROOT / "scripts" / "Audit.lean.in").read_text(encoding="utf-8")
            + f"\nset_option maxHeartbeats 0 in\nrun_cmd auditGraph {arguments}\n",
            encoding="utf-8",
        )
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(audit)],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        expected_status = render(graph, reachable)
        if args.update_status:
            STATUS.write_text(expected_status, encoding="utf-8")
        elif not STATUS.exists() or STATUS.read_text(encoding="utf-8") != expected_status:
            raise SystemExit("STATUS.md is stale. Run python3 scripts/generate_status.py.")
        if args.report:
            metrics = {
                module: {"direct_imports": int(direct), "transitive_imports": int(transitive)}
                for module, direct, transitive in re.findall(
                    r"RESEARCH_IMPORTS (\S+) (\d+) (\d+)", result.stdout
                )
            }
            if set(metrics) != set(modules):
                raise SystemExit("Lean audit did not report imports for every project module.")
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
