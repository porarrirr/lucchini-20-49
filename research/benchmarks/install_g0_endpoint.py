"""Materialize already generated G0 proof sources in a separate audit checkout.

Does not run Lean or claim that any input has been verified. The unchanged
repository verifier must build and audit the newly materialized sources.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import re
import subprocess
import sys


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("shared", type=Path)
    p.add_argument("bad", type=Path)
    p.add_argument("checkout", type=Path)
    a = p.parse_args()
    root = a.checkout.resolve(strict=True)
    shared = ("G0SharedData G0SharedRouteData G0SharedRouteChecks G0CheckedAll "
              "G0KernelVerified G0NormMark0 G0NormMark1 G0NormMark2").split()
    shared += [f"G0Shard{i}" for i in range(60)]
    shared += [f"G0NormShard{i}" for i in range(60)]
    bad = ["G0BadPlanData","G0BadFinal"]
    bad += [f"G0BadChecks{i}" for i in range(7)]
    bad += [f"G0BadB{i}" for i in range(60)]
    all_names = set(shared + bad)
    prefix = "Lucchini.Generated.G0"
    destination = root/"Lucchini/Generated/G0"
    result = root/"Lucchini/Result.lean"
    graph = root/"research/proof_graph.json"
    if destination.exists() or result.exists():
        p.error("use a separate checkout without an existing G0 or Result module")
    if not (root/"Lucchini/Target.lean").is_file() or not graph.is_file():
        p.error("checkout is not a Lucchini 20.49 project")
    sources = {}
    for files, source_dir in ((shared,a.shared),(bad,a.bad)):
        for name in files:
            src = (source_dir/(name+".lean")).read_text(encoding="utf-8")
            def qualify(m):
                return f"import {prefix}.{m[1]}" if m[1] in all_names else m[0]
            sources[name] = re.sub(r"^import ([A-Za-z0-9_.]+)$",qualify,src,flags=re.MULTILINE)
    data = json.loads(graph.read_text(encoding="utf-8"))
    if "g0-bad-orbit-coverage" not in data["nodes"]:
        p.error("checkout is missing the verified BAD quotient cover dependency")
    data["phase"] = "completion"
    data["active_route"] = "refutation"
    node = "g0-generated-refutation"
    data["nodes"]["target"]["depends_on"] = [node]
    data["nodes"]["target"]["linked"] = [node]
    data["nodes"][node] = dict(
        title="共有証明書から反例の全条件をカーネル検証する", issue=5,state="formal",
        declaration="G0BadFinal.counterexample",module=f"{prefix}.G0BadFinal",
        depends_on=["g0-bad-orbit-coverage"],linked=["g0-bad-orbit-coverage"],
    )
    destination.mkdir(parents=True)
    for name,src in sources.items():
        (destination/(name+".lean")).write_text(src,encoding="utf-8")
    result.write_text(f"""import {prefix}.G0BadFinal

namespace Lucchini.Result

theorem refutation : ¬ Kourovka.«20.49».kourovka_20_49 :=
  G0BadFinal.counterexample

end Lucchini.Result
""",encoding="utf-8")
    graph.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    # Render deterministic metadata only. The stock CLI would trigger an
    # expensive audit here; the caller runs verify.py --require-result below.
    render = ("import runpy; m = runpy.run_path('scripts/generate_status.py'); "
              "m['STATUS'].write_text(m['render'](*m['load_graph']()), encoding='utf-8')")
    subprocess.run([sys.executable,"-c",render],cwd=root,check=True)
    print(f"Materialized {len(sources)} proof modules and the endpoint in {root}.")
    print("Now run: python3 scripts/verify.py --require-result")


if __name__ == "__main__":
    main()
