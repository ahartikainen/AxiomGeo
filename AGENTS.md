# AxiomGeo — repository instructions for development agents

These instructions apply throughout the repository. Read them at the start of
each task, including when resuming an interrupted local agent session.

## Mission and source of truth

Build a **Lean-first, uncertainty-aware field-geophysics forward and inverse
modelling library**, followed by efficient Rust kernels, Python interfaces,
a reproducible problem bank (GeoInverseDB) and interactive AxiomGeo Studio.
Support identifiable, partially identifiable and non-identifiable problems
honestly. The intended product is not just a collection of formulas, proofs,
plots or optimizers; it connects physically meaningful observations to
admissible earth models, with explicit uncertainty and auditable guarantees.

Read these files, in order (then inspect only relevant modules):

1. [Product and architecture](docs/PRODUCT.md): target users, required
   capabilities, data contracts, release acceptance and boundaries.
2. [Agent work queue](docs/agents/WORK-QUEUE.md): prioritized, dependency-aware
   packages mapped to the existing stable catalogue IDs.
3. [Agent workflow and verification](docs/agents/WORKFLOW.md): how to select,
   implement, check, integrate and report a task.
4. [L2 completion roadmap](docs/l2-completion.md) and
   [offline campaign ledger](docs/l2-offline-campaign.md): actual open
   obligations, existing scopes/exclusions and known build failures.
5. [Campaign history](docs/roadmap.md) and
   [progress inventory](docs/progress/progress.md) as needed.
6. [Handoff template](docs/agents/HANDOFF.md) for resumable work.

The live authority for declared theorems, scopes and evidence is
`verification/theorems.json`, `verification/campaign-l2.json`,
`verification/campaign-l3.json`, `verification/Audit.lean`,
`verification/progress_catalog.json` and
`docs/progress/progress-snapshot.json`. Read the current working tree, not
numbers embedded in an old conversation or handoff. The queue is a planning
aid, not a second proof registry.

## Current development mode: offline L2 completion

- Work locally on the agreed development base. Do not push, merge into main,
  dispatch GitHub Actions or publish packages without specific user approval.
- A continuation request means choose the next useful, unclaimed L2 work
  package/subtask, implement real proof candidates, and leave an inspectable
  local commit/patch and handoff. Do not ask for routine choices already
  resolved by the roadmap. Ask for clarification if physical assumptions,
  scope or a breaking change cannot be resolved from the repository.
- L2 first: develop mathematical correctness for every applicable agreed
  scientific scope, including governing equations, domain conditions,
  inverse ambiguity, discretization and numerical mathematical guarantees.
  Keep existing L3 scopes and prerequisites; do not extend L3/L4 or implement
  the native/UI product prematurely.
- The offline campaign defers consolidated Lean verification. In
  candidate-only mode do not launch the full Lean build/audit. In an
  explicitly requested local checking phase, use the pinned toolchain for
  targeted and dependency-aware Lean checks; only the full evidence gate
  can establish campaign certification. Never confuse writing, syntax,
  elaboration, fixture checks or a single passing file with full audit.
- Preserve the last successful evidence snapshot. Do not promote a scope or
  report a completion percentage based on theorem count. An audit failure
  is not permission to redefine the target.

## Rules for scientific and proof work

- Start from the intended physical/algorithm claim, its domain, units,
  geometry, boundary/initial conditions, unknowns, measured observable and
  identifiability. State which laws are assumed versus derived. Test limiting,
  singular and inadmissible cases.
- Use the existing definitions and pinned Mathlib where suitable; reusable
  general lemmas before duplicated per-method algebra. Keep namespaces,
  dimension/sign/index conventions and stable theorem names.
- Prove meaningful, noncircular theorems. Never use proof placeholders, new
  axioms, proof-of-the-conclusion assumptions, hidden domain exclusions,
  vacuous propositions, tautological redefinitions or weakened statements
  to obtain a pass. Allowed axiom dependencies are the existing gate's
  `propext`, `Classical.choice`, and `Quot.sound` only. If a target is false,
  provide a counterexample and propose an explicit corrected specification;
  do not silently change the intended theorem.
- A small analytical or discrete model can deserve its own L2 scope, not the
  broad parent method. Distinguish exact-real mathematics, continuum
  derivation, exact discrete correctness, convergence, executable reference,
  native correspondence and floating-point/numerical errors.
- No accidental field validity claims: a perfect proof of a model does not
  establish its physical adequacy. Keep provenance and original independent
  benchmark derivations in `docs/research/` and benchmark metadata, not
  copied literature text inside Lean files.

## Local delivery discipline

- Start with `git status --short`, `git rev-parse HEAD`, inspect existing
  work (including local commits) and pin a base. Never overwrite another
  agent's changes, use destructive Git commands or force-push.
- Make one reviewable scope/fix per commit; if batching independent scopes,
  record each separately in the manifest and handoff. For concurrent agents,
  use separate worktrees and disjoint task ownership. One integrator owns
  shared manifests, root imports, audit and rendered maps.
- Every new in-scope group needs the implementation, root import, actual
  theorem inventory and axiom audit registration, scoped L2 manifest,
  corresponding L3 prerequisite campaign identity, independent fixture(s),
  catalogue mapping, ledger scope/exclusions and regenerated views. Follow
  [the exact integration checklist](docs/agents/WORKFLOW.md).
- Run the applicable Python fixture and gate/progress tests; record exact
  commands, results and any skipped checks. Do not fabricate receipts.
- Make the next task obvious: provide a local commit and/or `git format-patch`,
  report the base, changed paths, scope/assumptions, tests, missing
  dependencies, unresolved obligations, and suggested next step. A blocked
  difficult proof remains a documented blocker; move to an independent task
  when appropriate instead of putting a placeholder in production Lean.

For a docs-only change, leave proof inputs and audited snapshot unchanged.
