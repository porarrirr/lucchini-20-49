"""Build G0 shared-table certificate modules using the pinned Lean kernel.

Run with lake env from the checkout. See research/strategies/crown-g0-striped.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("export", type=Path)
    p.add_argument("scratch", type=Path)
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--through", choices=["sample","blocks","kernel"], default="kernel")
    a = p.parse_args()
    if a.jobs < 1:
        p.error("jobs must be positive")
    raw = a.export.resolve(strict=True)
    dst = a.scratch.resolve()
    dst.mkdir(parents=True,exist_ok=True)
    env = dict(os.environ)
    paths = env.get("LEAN_PATH","").split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join([str(dst),*(str(Path(x).resolve()) for x in paths if x)])
    paths = env.get("PYTHONPATH","").split(os.pathsep)
    env["PYTHONPATH"] = os.pathsep.join(str(Path(x).resolve()) for x in paths if x)

    def build(args):
        name, script, *opts = args
        t = time.monotonic()
        with (dst/f"{name}.lean").open("w") as f:
            subprocess.run([sys.executable, str(HERE/script), str(raw), *opts], env=env,
                           stdout=f, check=True)
        log = dst/f"{name}.log"
        with log.open("w") as f:
            rc = subprocess.run(["lean","-o",f"{name}.olean",f"{name}.lean"], env=env,
                                cwd=dst, stdout=f, stderr=subprocess.STDOUT).returncode
        if rc:
            raise RuntimeError(f"{name} failed, see {log}")
        print(f"{name} {time.monotonic()-t:.3f}s",flush=True)

    data = "gen_g0_shared_replay.py"
    norm = "gen_g0_shared_normalizer.py"
    build(("G0SharedData",data,"data"))
    build(("G0SharedRouteData",data,"plans"))
    if a.through == "sample":
        build(("G0Shard12",data,"block","--block","12"))
        build(("G0NormShard12",norm,"--block","12"))
        return
    work = [("G0SharedRouteChecks",data,"routes")]
    work += [(f"G0Shard{i}",data,"block","--block",str(i)) for i in range(60)]
    work += [(f"G0NormShard{i}",norm,"--block",str(i)) for i in range(60)]
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        list(pool.map(build,work))
    if a.through == "blocks":
        return
    build(("G0CheckedAll",data,"assemble"))
    with ThreadPoolExecutor(max_workers=min(a.jobs,3)) as pool:
        list(pool.map(build,[(f"G0NormMark{i}",norm,"--mark",str(i)) for i in range(3)]))
    build(("G0KernelVerified",norm,"--kernel"))


if __name__ == "__main__":
    main()
