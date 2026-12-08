import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import call, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from generate_status import render
from verify import FORBIDDEN, replay_modules, strip_comments


def obligation(title, state="open", depends_on=(), linked=(), **fields):
    return dict(title=title, state=state, depends_on=depends_on, linked=linked, **fields)


class GraphProgressTest(unittest.TestCase):
    def setUp(self):
        self.nodes = {
            "target": obligation("Target", depends_on=["upper"]),
            "upper": obligation("Upper", "formal", ["middle"], ["middle"]),
            "middle": obligation("Conditional", "formal", ["leaf"], issue=17),
            "leaf": obligation("Bottleneck"),
        }

    def status(self):
        return render(dict(phase="routing", active_route="proof", nodes=self.nodes), set(self.nodes))

    def test_conditional_chain_only_surfaces_the_leaf(self):
        status = self.status()
        self.assertIn("**着手可能な証明義務** Bottleneck", status)
        self.assertNotIn("**着手可能な証明義務** Target", status)
        self.assertIn("形式検証済み・依存未解消", status)
        self.assertNotIn("| 接続済み |", status)

    def test_a_proved_leaf_exposes_pending_integration(self):
        self.nodes["leaf"]["state"] = "formal"
        status = self.status()
        self.assertIn("**着手可能な接続作業** Conditional (`middle`) [#17]", status)
        self.assertNotIn("**着手可能な証明義務** Target", status)
        self.nodes["middle"]["linked"] = ["leaf"]
        self.assertIn("**着手可能な証明義務** Target", self.status())

    def test_all_reachable_consumers_must_link_a_dependency(self):
        self.nodes["leaf"]["state"] = "formal"
        self.nodes["middle"]["linked"] = ["leaf"]
        self.nodes["target"]["depends_on"].append("leaf")
        self.assertNotIn("Bottleneck (`leaf`) | 接続済み |", self.status())

    def test_refuted_obligation_is_not_a_ready_proof_task(self):
        self.nodes["leaf"].update(state="refuted", evidence="case | details\nrecord")
        status = self.status()
        self.assertIn("**経路の再検討が必要な義務** Bottleneck", status)
        self.assertNotIn("**着手可能な証明義務**", status)
        self.assertIn(r"反証済み | case \| details record |", status)


class SourceGuardTest(unittest.TestCase):
    def test_nested_comments_do_not_block_mathematical_prose(self):
        self.assertIsNone(FORBIDDEN.search(strip_comments(
            "/-- A group may admit a map. /- axiom -/ -/\n-- sorry\ntheorem fact : True := trivial"
        )))

    def test_comment_markers_in_literals_do_not_hide_code(self):
        source = 'def label := "--"\n/- nested /- comment -/ -/\ntheorem fact : True := by sorry'
        cleaned = strip_comments(source)
        match = FORBIDDEN.search(cleaned)
        self.assertEqual(match[0], "sorry")
        self.assertEqual(cleaned.count("\n", 0, match.start()), 2)


class ReplayTest(unittest.TestCase):
    @patch("verify.run")
    def test_kernel_replay_uses_each_module_not_a_shared_prefix(self, run):
        env = {"LEAN_NUM_THREADS": "2"}
        replay_modules(["Lucchini.Target", "Lucchini.Research.Exponent"], env)
        self.assertEqual(run.call_args_list, [
            call("lake", "env", "leanchecker", "--verbose", "Lucchini.Target", env=env),
            call("lake", "env", "leanchecker", "--verbose", "Lucchini.Research.Exponent", env=env),
        ])

    @patch("verify.run")
    def test_kernel_replay_does_not_ignore_a_failure(self, run):
        run.side_effect = subprocess.CalledProcessError(139, "leanchecker")
        with self.assertRaises(subprocess.CalledProcessError):
            replay_modules(["Lucchini.Target", "Lucchini.Research.Exponent"], {})
        self.assertEqual(run.call_count, 1)
