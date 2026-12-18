# Local agent handoff / task claim template

Copy this template to your local task report (not a shared file edited by
multiple agents). A coordinator may keep reports together outside the repo.
Use the report when resuming after a context reset, handing off a blocked
proof, or integrating multiple agents' patches. The code, manifests and
audit artifacts remain authoritative; a report is not an evidence receipt.

```text
Task / subtask ID:
Owner / local branch / worktree:
Base commit:
Mode: candidate-only | targeted local Lean check | authorized consolidated audit
State: claimed | in-progress | blocked | candidate-ready | locally-checked | integrated
Broad catalogue parent ID(s):
Existing related group(s) and module path(s):
Precise target (model + theorem obligations):
  Inputs/outputs, quantities/units, shape, geometry, conventions:
  Physical assumptions and valid domain:
  Required mathematical claims:
  Excluded and still-open cases:
Work completed:
  Files/definitions/theorems (fully qualified names):
  Exact proof group name and scope/outside_scope:
  Independent fixture IDs and why the expected result is independent:
  Non-identifiability / inadmissible cases and relevant limitations:
Integration changes completed or required:
  Root imports:
  Theorem manifest + Audit.lean:
  L2 manifest and L3 prerequisite campaign ID:
  Catalogue child ID / parent mappings (preserve broad parent):
  Benchmark case and checker additions:
  Ledger / generated views:
Checks (command, exit, count, log, wall time if useful):
  Python benchmarks:
  Gate self-tests:
  Progress self-tests/render:
  Lean elaboration/kernel:
  Full axiom/campaign audit:
  Patch application/replay:
Unresolved failures (exact error, module/line, minimal reproduction):
  Mathematical blocker or environment/toolchain blocker:
  Attempts / unsuccessful approaches:
  Proposed next action or dependency:
What NOT to claim (scope, unverified statements, skipped tests):
Local commit(s) / patch path / application order / expected base:
Recommended next independent task:
Ready for consolidated verification? yes/no + reason:
```

## Starting prompts for a local coding agent

Candidate-only continuation:

> Read AGENTS.md and the linked documentation. Inspect the current local
> branch and proof inventory, claim the next unclaimed useful subtask in
> the L2 work queue, build meaningful proof candidates and independent
> fixtures, and follow the integration/checklist for your role. Do not
> launch consolidated Lean verification, promote scopes or push anything.
> Leave a local commit/patch and a completed handoff. If blocked by a
> difficult proof, document it precisely and propose another independent
> scope; do not weaken the target.

Continuous local development (for a longer autonomous session):

> Read AGENTS.md and the work queue. Work through successive independent
> L2 subtasks within the allowed time/context budget. After each subtask,
> run the required checks for your mode, make a local checkpoint commit,
> and update a task handoff outside the shared repository. Re-read the
> current branch and inventory before selecting the next one. If a
> difficult target is blocked, record the exact blocker and switch to an
> independent useful scope. Pause for specification decisions or shared
> file conflicts. Keep working until the budget, assigned queue or a
> genuine blocker is reached, then provide the local commits and next
> actionable task. No push, no remote audit, no proof weakening.

Local proof debugging (give this when you want the agent to execute Lean):

> Read AGENTS.md and the project guidance. Work in local proof-debugging
> mode on the assigned task and the pinned toolchain. Inspect the latest
> failures and existing lemmas, run targeted Lean elaboration/kernel
> checks where dependencies are built, and repair the actual proofs
> without weakening theorem statements. Record commands, failures and
> results. Do not run a remote workflow, push, change audited snapshots
> or claim consolidated verification. Leave a reviewable local commit.

Integration:

> Review all assigned agents' handoffs against their exact bases; integrate
> only intended, non-overlapping changes and resolve shared manifest/import
> registrations according to WORKFLOW.md. Verify complete theorem/fixture/
> catalogue coverage, run candidate-mode checks, preserve the snapshot and
> produce one replay-tested local patch. Report blockers and next tasks.
