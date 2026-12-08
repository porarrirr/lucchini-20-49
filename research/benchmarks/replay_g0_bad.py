"""Replay the G0 forbidden lifts against the checked shared-table extension."""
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
    p.add_argument("shared", type=Path, help="Output of replay_g0_shared.py --through kernel")
    p.add_argument("scratch", type=Path)
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--through", choices=["sample","blocks","result"], default="result")
    p.add_argument("--audit", action="store_true", help="Run leanchecker --fresh on the endpoint")
    a = p.parse_args()
    if a.jobs < 1:
        p.error("jobs must be positive")
    raw = a.export.resolve(strict=True)
    shared = a.shared.resolve(strict=True)
    if not (shared/"G0KernelVerified.olean").is_file():
        p.error("the shared kernel replay must be completed before this replay")
    dst = a.scratch.resolve()
    dst.mkdir(parents=True,exist_ok=True)
    env = dict(os.environ)
    paths = env.get("LEAN_PATH","").split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join([str(dst),str(shared),*(str(Path(x).resolve()) for x in paths if x)])
    paths = env.get("PYTHONPATH","").split(os.pathsep)
    env["PYTHONPATH"] = os.pathsep.join(str(Path(x).resolve()) for x in paths if x)

    def build(args):
        name,*opts = args
        t = time.monotonic()
        with (dst/f"{name}.lean").open("w") as f:
            subprocess.run([sys.executable,str(HERE/"gen_g0_bad_replay.py"),str(raw),*opts],
                           env=env,stdout=f,check=True)
        log = dst/f"{name}.log"
        with log.open("w") as f:
            rc = subprocess.run(["lean","-DautoImplicit=false","-DwarningAsError=true","-o",f"{name}.olean",f"{name}.lean"], env=env,
                                cwd=dst,stdout=f,stderr=subprocess.STDOUT).returncode
        if rc:
            raise RuntimeError(f"{name} failed, see {log}")
        print(f"{name} {time.monotonic()-t:.3f}s",flush=True)

    build(("G0BadPlanData","plan"))
    if a.through == "sample":
        build(("G0BadB12","block","--block","12"))
        return
    work = [(f"G0BadChecks{i}","check","--first",str(3*i),"--last",str(3*i+3)) for i in range(7)]
    work += [(f"G0BadB{i}","block","--block",str(i)) for i in range(60)]
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        list(pool.map(build,work))
    if a.through == "blocks":
        return
    build(("G0BadFinal","assemble"))
    result = (dst/"G0BadFinal.log").read_text(encoding="utf-8")
    expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in result or "sorryAx" in result:
        raise RuntimeError("Unexpected endpoint axiom audit; inspect G0BadFinal.log")
    print(result,end="")
    if a.audit:
        subprocess.run(["leanchecker","--fresh","--verbose","G0BadFinal"],
                       cwd=dst,env=env,check=True)


if __name__ == "__main__":
    main()
