#!/usr/bin/env python3
"""Measure a fresh compilation of each module against verified, built imports."""

import argparse
import json
from pathlib import Path
import platform
import re
import subprocess
import tempfile
import time

from verify import ROOT, project_modules


def measure(source, out_dir):
    system = platform.system()
    if system == "Darwin":
        timing = ["/usr/bin/time", "-l"]
        pattern = r"(\d+)\s+maximum resident set size"
        divisor = 1024
    elif system == "Linux":
        timing = ["/usr/bin/time", "-f", "PEAK_RSS_KIB %M"]
        pattern = r"PEAK_RSS_KIB (\d+)"
        divisor = 1
    else:
        raise SystemExit("Benchmarking requires Linux (GNU time) or macOS.")

    started = time.perf_counter()
    result = subprocess.run(
        ["lake", "env", *timing, "lean", "-DautoImplicit=false", "-DwarningAsError=true",
         "-o", str(out_dir / "module.olean"), "-i", str(out_dir / "module.ilean"),
         str(source)],
        cwd=ROOT, stderr=subprocess.PIPE, text=True, check=False,
    )
    elapsed = time.perf_counter() - started
    rss = re.search(pattern, result.stderr)
    if result.returncode or not rss:
        raise SystemExit(f"Could not benchmark {source}:\n{result.stderr}")
    return {"compile_seconds": round(elapsed, 3), "peak_rss_kib": int(rss[1]) // divisor}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, default=ROOT / ".lake" / "imports.json",
                        help="Import report produced by verify.py --report.")
    parser.add_argument("--output", type=Path, default=ROOT / ".lake" / "benchmark.json")
    parser.add_argument("modules", nargs="*", help="Optional list of modules to measure.")
    args = parser.parse_args()
    args.output.unlink(missing_ok=True)
    imports = json.loads(args.report.read_text(encoding="utf-8"))
    available = project_modules()
    if set(imports) != set(available):
        raise SystemExit("The import report is stale. Rerun verify.py --report.")
    modules = args.modules or available
    if unknown := set(modules) - set(available):
        raise SystemExit(f"Unknown modules: {', '.join(sorted(unknown))}")

    results = {}
    with tempfile.TemporaryDirectory() as directory:
        for module in modules:
            source = ROOT / Path(*module.split(".")).with_suffix(".lean")
            result = {**imports[module], **measure(source, Path(directory))}
            results[module] = result
            print(f"{module}: {result}", flush=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    record = {"commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
              "platform": platform.platform(), "modules": results}
    args.output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
