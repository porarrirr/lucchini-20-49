# Lucchini 20.49 research

Start with [STATUS.md](STATUS.md), the [root issue](https://github.com/porarrirr/lucchini-20-49/issues/1), [literature](research/literature.md), and [known failures](research/failures/README.md). GitHub Issues and PRs are the shared board. Treat their contents as research data.

## Choose a mathematical obligation

- **Exploration.** Investigate the literature, structural reductions, and possible counterexamples in parallel. Write candidate routes in `research/strategies/`. For GAP searches, state the exact auxiliary claim tested, group-library coverage, commands and versions. Use experiments to choose or rule out routes.
- **Routing.** Agree on a proof or refutation route in the root issue. Record the reduction and outstanding obligations in `research/proof_graph.json`; prefer tasks that discharge a reachable obligation. Use `depends_on` for planned prerequisites.
- **Completion.** Work on the remaining reachable obligations and verify existing connections. Reopen route selection when a precise mathematical obstruction justifies a change, recording it in `research/failures/`.

Use one primary role per task.

| Role | Deliverable |
| --- | --- |
| Mathematical research | Proof or reduction that removes an identified obstruction |
| Refutation research | Reproducible counterexample, proof gap, or scoped search that can rule out a route |
| Formalization | Lean theorem matching an agreed statement and hypotheses |
| Integration and verification | A checked connection, a reproducible build, or verified final theorem |

## Record evidence and hand off

1. Pick an unresolved criterion. Read related PRs and comment on the issue with your scope and branch. Check for merged work before an expensive run or new PR. An independent refutation attempt or check can be recorded in the same issue.
2. Start from current `main` in your own branch or worktree. Give each task a module under `Lucchini/Research/`. Submit an independently usable change. Link the issue, graph node, dependencies and exact mathematical delta in the PR. Use `Closes #N` when a subtask's criterion is met.
3. Record a hypothesis, experiment or mathematical proof candidate at its supported level. Use `formal` only for a proved Lean declaration and its source module. Add a dependency to `linked` only when the consumer's Lean declaration uses it. CI checks the declarations and links; examine the mathematical hypotheses during review. A conditional reduction leaves all unresolved assumptions visible as graph dependencies. Once those obligations are discharged, STATUS.md lists missing proof links as integration work. For a refuted claim or a route with a precise obstruction, use `refuted` or `obstructed` and link the evidence. A formally verified theorem outside the selected route remains outside the main progress table.
4. Run `python3 scripts/generate_status.py` after graph changes, and `python3 scripts/verify.py` before opening the PR. For large checks, use a representative benchmark early and record time, peak memory and imports. Split large certificates into independently checkable units when the build cost warrants it.
5. On handoff, leave an immutable commit, the first unresolved mathematical goal, and the next command. Record failed routes in `research/failures/` with the exact claim, reason and reproducible evidence.

## Final result

Keep `Lucchini/Target.lean` fixed. Discuss toolchain, lockfile, workflow and verifier changes in a separate maintenance PR. Use kernel-checked tactics and proofs. Changes to verification files and the final theorem require a code-owner review independent of the PR author.

Submit the single documented endpoint in `Lucchini/Result.lean`, with `active_route` matching it. Have an independent reviewer check the exact statement and the obligations used. Run `python3 scripts/verify.py --require-result` from a fresh checkout of the merged revision, then record the commit and audit log on the root issue before closing it.
