#!/usr/bin/env python3
"""Render a reproducible research overview from the checked proof graph."""

import argparse
from functools import cache
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GRAPH = ROOT / "research" / "proof_graph.json"
STATUS = ROOT / "STATUS.md"
PHASES = {"exploration": "探索", "routing": "経路の確立", "completion": "証明の完成"}
ROUTES = {None: "未選定", "proof": "証明", "refutation": "反証"}
STATES = {
    "open": "未解決",
    "hypothesis": "仮説",
    "experiment": "実験済み",
    "candidate": "数学的証明候補",
    "formal": "形式検証済み",
    "refuted": "反証済み",
    "obstructed": "障害あり",
}
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def load_graph():
    data = json.loads(GRAPH.read_text(encoding="utf-8"))
    if set(data) != {"phase", "active_route", "nodes"}:
        raise ValueError("Expected phase, active_route and nodes")
    phase, route, nodes = (data[key] for key in ("phase", "active_route", "nodes"))
    if phase not in PHASES or route not in ROUTES:
        raise ValueError("Unknown phase or route")
    if phase == "exploration" and route is not None:
        raise ValueError("Set phase to routing or completion when selecting a route")
    if phase == "completion" and route is None:
        raise ValueError("Completion phase requires an active route")
    root = nodes["target"]
    if route is None and root["depends_on"]:
        raise ValueError("Select a route before adding target dependencies")
    if root["state"] != "open":
        raise ValueError("Target status comes from the audited endpoint, not the graph state")
    if (ROOT / "Lucchini" / "Result.lean").exists():
        if route is None:
            raise ValueError("Select proof or refutation in active_route for the endpoint")
        root.update(state="formal", declaration=f"Lucchini.Result.{route}", module="Lucchini.Result")

    declarations = set()
    for key, node in nodes.items():
        if not re.fullmatch(r"[a-z][a-z0-9-]*", key):
            raise ValueError(f"Invalid node ID: {key}")
        required = {"title", "state", "depends_on", "linked"}
        optional = {"issue", "evidence", "declaration", "module"}
        if not required <= node.keys() <= required | optional:
            raise ValueError(f"{key}: missing or unknown fields")
        for field in ("title", "evidence"):
            if field in node and (not isinstance(node[field], str) or not node[field].strip()):
                raise ValueError(f"{key}: {field} must be nonempty text")
        if node["state"] not in STATES:
            raise ValueError(f"{key}: unknown evidence state")
        if "issue" in node and (type(node["issue"]) is not int or node["issue"] < 1):
            raise ValueError(f"{key}: expected a positive GitHub issue number")
        deps, links = node["depends_on"], node["linked"]
        if any(not isinstance(items, list) or not all(isinstance(item, str) for item in items)
               for items in (deps, links)):
            raise ValueError(f"{key}: dependencies and links must be lists of node IDs")
        if len(set(deps)) != len(deps) or not set(deps) <= nodes.keys() - {"target"}:
            raise ValueError(f"{key}: duplicate or unknown dependency")
        if len(set(links)) != len(links) or not set(links) <= set(deps):
            raise ValueError(f"{key}: linked must be a unique subset of depends_on")
        if node["state"] in {"hypothesis", "experiment", "candidate", "refuted", "obstructed"} and not node.get("evidence"):
            raise ValueError(f"{key}: record evidence for the current state")
        if node["state"] == "formal":
            declaration = node.get("declaration", "")
            module = node.get("module", "")
            if not LEAN_NAME.fullmatch(declaration) or declaration in declarations:
                raise ValueError(f"{key}: invalid or duplicate Lean declaration")
            if not LEAN_NAME.fullmatch(module) or not module.startswith("Lucchini."):
                raise ValueError(f"{key}: expected a Lucchini module")
            if key != "target" and (module == "Lucchini.Result" or declaration.startswith("Lucchini.Result.")):
                raise ValueError(f"{key}: final declarations belong to the target node")
            declarations.add(declaration)
        elif "declaration" in node or "module" in node or links:
            raise ValueError(f"{key}: registered declarations and checked links require formal status")
        for dependency in links:
            if nodes[dependency]["state"] != "formal":
                raise ValueError(f"{key}: checked dependency {dependency} must be formal")

    visited, visiting = set(), set()

    def visit(key):
        if key in visiting:
            raise ValueError(f"Proof graph has a cycle at {key}")
        if key in visited:
            return
        visiting.add(key)
        for dependency in nodes[key]["depends_on"]:
            visit(dependency)
        visiting.remove(key)
        visited.add(key)

    visit("target")
    reachable = visited.copy()
    for key in nodes:
        visit(key)
    if root["state"] == "formal":
        for key in reachable:
            node = nodes[key]
            if node["state"] != "formal" or set(node["depends_on"]) != set(node["linked"]):
                raise ValueError(f"{key}: resolve the selected route before marking the target complete")
    return data, reachable


def node_label(key, node):
    label = f"{node['title']} (`{key}`)"
    if issue := node.get("issue"):
        label += f" [#{issue}](https://github.com/porarrirr/lucchini-20-49/issues/{issue})"
    return label


def table_cell(value):
    return " ".join(value.splitlines()).replace("|", r"\|")


def render(data, reachable):
    nodes = data["nodes"]
    consumers = {key: set() for key in reachable}
    for key in reachable:
        for dependency in nodes[key]["depends_on"]:
            consumers[dependency].add(key)

    @cache
    def discharged(key):
        node = nodes[key]
        return (node["state"] == "formal"
                and set(node["depends_on"]) == set(node["linked"])
                and all(discharged(dep) for dep in node["depends_on"]))

    connected = {
        key for key, parents in consumers.items()
        if parents and discharged(key) and all(key in nodes[parent]["linked"] for parent in parents)
    }
    headline = "完了" if nodes["target"]["state"] == "formal" else "未解決"
    lines = [
        "# Lucchini 20.49 の研究状況",
        "",
        "<!-- Generated by scripts/generate_status.py from research/proof_graph.json. -->",
        "",
        f"- **最終定理** {headline} · [親Issue](https://github.com/porarrirr/lucchini-20-49/issues/1)",
        f"- **段階** {PHASES[data['phase']]}",
        f"- **選定経路** {ROUTES[data['active_route']]}",
        "",
    ]
    if data["active_route"] is None:
        lines += ["経路選定前です。構造的帰着、文献、反例候補の調査を進めます。", ""]
    elif headline == "未解決":
        proof_tasks = []
        integration_tasks = []
        for key, node in nodes.items():
            if key not in reachable or discharged(key):
                continue
            if node["state"] in {"refuted", "obstructed"}:
                continue
            if not all(discharged(dep) for dep in node["depends_on"]):
                continue
            tasks = integration_tasks if node["state"] == "formal" else proof_tasks
            tasks.append(node_label(key, node))
        for label, tasks in [
            ("着手可能な証明義務", proof_tasks),
            ("着手可能な接続作業", integration_tasks),
        ]:
            if tasks:
                lines += [f"**{label}** " + "、".join(tasks), ""]
        blocked = [node_label(key, node) for key, node in nodes.items()
                   if key in reachable and node["state"] in {"refuted", "obstructed"}]
        if blocked:
            lines += ["**経路の再検討が必要な義務** " + "、".join(blocked), ""]
    for title, keys in [
        ("選定経路の証明義務", [key for key in nodes if key in reachable]),
        ("経路外の成果・候補", [key for key in nodes if key not in reachable]),
    ]:
        lines += [f"## {title}", ""]
        if not keys:
            lines += ["記録なし。", ""]
            continue
        lines += ["| 証明義務 | 根拠の段階 | Lean宣言・証拠 | 依存先 |", "| --- | --- | --- | --- |"]
        for key in keys:
            node = nodes[key]
            state = "完了" if key == "target" and headline == "完了" else STATES[node["state"]]
            if key in connected:
                state = "接続済み"
            elif node["state"] == "formal" and not discharged(key):
                state = "形式検証済み・依存未解消"
            label = node_label(key, node)
            evidence = f"`{node['declaration']}`" if "declaration" in node else node.get("evidence", "—")
            deps = ", ".join(f"`{dep}` ({'参照確認済み' if dep in node['linked'] else '予定'})"
                             for dep in node["depends_on"]) or "—"
            cells = (label, state, evidence, deps)
            lines.append("| " + " | ".join(map(table_cell, cells)) + " |")
        lines.append("")
    lines += [
        "形式検証済みの宣言と参照確認済みのエッジはCIで照合します。"
        "接続済みは、依存義務がすべて解消され、選定経路上のすべての利用先から参照を確認した状態です。",
        "",
        "[探索候補](research/strategies/) · [失敗・反証の記録](research/failures/)",
        "",
    ]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Fail if STATUS.md is out of date.")
    args = parser.parse_args()
    expected = render(*load_graph())
    if args.check:
        if not STATUS.exists() or STATUS.read_text(encoding="utf-8") != expected:
            raise SystemExit("STATUS.md is stale. Run python3 scripts/generate_status.py.")
    elif (ROOT / "Lucchini" / "Result.lean").exists():
        subprocess.run([sys.executable, str(ROOT / "scripts" / "verify.py"), "--update-status"],
                       cwd=ROOT, check=True)
    else:
        STATUS.write_text(expected, encoding="utf-8")


if __name__ == "__main__":
    main()
