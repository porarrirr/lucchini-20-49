#!/usr/bin/env python3
"""Compile selected Lean modules and measure their current import closure."""

import argparse
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile

from verify import ROOT, import_report_command, parse_import_report, project_modules


def measure(source, output, setup):
    system = platform.system()
    if system == "Darwin":
        timing = ["/usr/bin/time", "-l"]
        elapsed_pattern = r"(?m)^\s*([\d.]+)\s+real\b"
        rss_pattern = r"(\d+)\s+maximum resident set size"
        divisor = 1024
    elif system == "Linux":
        timing = ["/usr/bin/time", "-f", "LEAN_TIME %e %M"]
        elapsed_pattern = r"LEAN_TIME ([\d.]+)"
        rss_pattern = r"LEAN_TIME [\d.]+ (\d+)"
        divisor = 1
    else:
        raise SystemExit("Benchmarking requires Linux (GNU time) or macOS.")

    result = subprocess.run(
        ["lake", "env", *timing, "lean", "--setup", str(setup),
         "-o", str(output), "-i", str(output.with_suffix(".ilean")),
         "-c", str(output.with_suffix(".c")), str(source)],
        cwd=ROOT, stderr=subprocess.PIPE, text=True, env={**os.environ, "LC_ALL": "C"},
    )
    elapsed = re.search(elapsed_pattern, result.stderr)
    rss = re.search(rss_pattern, result.stderr)
    if result.returncode or not elapsed or not rss:
        raise SystemExit(f"Could not benchmark {source}:\n{result.stderr}")
    return {"compile_seconds": float(elapsed[1]), "peak_rss_kib": int(rss[1]) // divisor}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".lake" / "benchmark.json")
    parser.add_argument("modules", nargs="*", help="Optional list of modules to measure.")
    args = parser.parse_args()
    args.output.unlink(missing_ok=True)
    available = project_modules(check_sources=False)
    modules = list(dict.fromkeys(args.modules or available))
    if unknown := set(modules) - set(available):
        raise SystemExit(f"Unknown modules: {', '.join(sorted(unknown))}")

    results = {}
    git_status = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT, text=True)
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        setup = temp / "setup.json"
        for module in modules:
            path = Path(*module.split("."))
            source = path.with_suffix(".lean")
            output = temp / path.with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            # Lake prepares the current dependency artifacts and compiler options.
            setup.write_bytes(subprocess.check_output(["lake", "setup-file", str(source)], cwd=ROOT))
            results[module] = measure(source, output, setup)

        # Lean resolves a module prefix in the first matching search directory.
        # Fill the overlay with any project imports that were built by Lake.
        project_library = ROOT / ".lake" / "build" / "lib" / "lean"
        for artifact in (project_library / "Lucchini").rglob("*"):
            if artifact.is_file():
                overlay = temp / artifact.relative_to(project_library)
                if not overlay.exists():
                    overlay.parent.mkdir(parents=True, exist_ok=True)
                    overlay.symlink_to(artifact)

        audit = temp / "BenchmarkImports.lean"
        audit.write_text("import Lean\n" + "".join(f"import {module}\n" for module in modules)
                         + "open Lean Elab Command\n" + import_report_command(modules), encoding="utf-8")
        lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                            cwd=ROOT, text=True).rstrip("\n")
        report = subprocess.run(
            ["lake", "env", "env", f"LEAN_PATH={temp}{os.pathsep}{lean_path}", "lean", str(audit)],
            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if report.returncode:
            raise SystemExit(report.stdout)
        for module, counts in parse_import_report(report.stdout, modules).items():
            results[module].update(counts)
            print(f"{module}: {results[module]}", flush=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    record = {
        "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "dirty": bool(git_status),
        "platform": platform.platform(),
        "modules": results,
    }
    args.output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
