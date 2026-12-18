# Local agent workflow and audit discipline

Follow the root [AGENTS.md](../../AGENTS.md) and
[product definition](../PRODUCT.md). This procedure is intended for coding
agents working locally, independently or concurrently, without GitHub writes.

## 1. Orient and select work

From the repository root:

```sh
git status --short
git rev-parse HEAD
git log -5 --oneline
cat lean-toolchain
cat lakefile.toml
```

Read the current [work queue](WORK-QUEUE.md), completion roadmap, latest
offline ledger and relevant existing Lean source/manifest entries. The
committed snapshot is historical evidence; a group can be declared but
unverified, or its proof inputs may have changed.

A quick inventory (Python standard library, no Lean or network required):

```sh
python3 - <<'PY'
import json
from pathlib import Path
from collections import Counter
v = Path("verification")
read = lambda p: json.loads(p.read_text(encoding="utf-8"))
for level in ("l2", "l3"):
    m = read(v / f"campaign-{level}.json")
    g = m["groups"]
    print(level, m["campaign"], len(g), "groups",
          sum(len(x["theorems"]) for x in g.values()), "theorems")
c = read(v / "progress_catalog.json")
print("Catalogue:", Counter("mapped" if "audit_group" in i else "broad"
    for s in c["sections"] for i in s["items"]))
s = read(Path("docs/progress/progress-snapshot.json"))
print("Historical evidence:", s["commit"], s["run_id"], s["theorems"])
PY
```

Use the actual current catalogue and campaign, not a stale count. Search for
existing definitions, theorems and their outside-scope clauses before adding
new algebra. Select the smallest useful uncovered obligation or a known
blocking fix. Prefer reusable mathematical foundations and groups that unblock
many later methods. Work on independent scopes when a prerequisite is missing;
do not assume it as an unproved axiom.

**Task definition before changes:** identify packet ID, stable broad parent
ID(s), base commit, existing modules and precise mathematical statement;
list domains, assumptions, units, conventions, theorem obligations, failure
cases and independent fixtures. For a larger model, split tasks by explicit
submodel, geometry, material law, boundary/initial conditions, observable,
correctness, inverse behavior and discretization. A child theorem group does
not close its broad parent by itself.

## 2. Local branches and concurrent agents

When several local agents are used, the caller/coordinator assigns a unique
packet/subtask ID and base, preferably disjoint modules. For example, from a
clean agreed base (substitute a unique task ID/name):

```sh
git worktree add -b agent/geo-06-coordinate-operators ../axiomgeo-geo-06 HEAD
cd ../axiomgeo-geo-06
git status --short
```

Each agent owns its new modules, proof declarations, independent fixture data
and task report. Use task-qualified names/IDs to avoid collisions. Check the
other agents' claims and changed paths before editing. The integrator owns the
shared root import, manifest files, shared benchmark dispatcher,
catalogue, campaign identity, ledger and rendered map. Workers in parallel
mode give the integrator exact registration additions and fixtures in their
handoff; their individual branch need not be a passing aggregated audit
until integrated. A solo agent or the integrator must complete the entire
integration checklist below before delivery of a campaign patch.

Do not rewrite unrelated files, change dependency pins casually, overwrite
local results, commit cache directories or use destructive Git commands. Do
not merge autonomously into main or push. Use explicit review of overlapping
changes and reconcile manifests/case IDs after each integrated batch.

## 3. Mathematical implementation

- Prefer existing `lean/AxiomGeo/Foundations`, `L2`, `Physics`,
  `Methods` and `Inverse` definitions. Read imports before adding
  dependencies. Use Mathlib results when applicable to the exact claim.
- For a new scoped group, choose one coherent mathematical model and stable
  fully qualified names. Derive the claim (e.g. actual derivative, integral,
  conservation, minimizer condition, inverse witness) from its definitions.
  Separate physical law assumptions from consequences. Do not equate an
  assumed analytic formula to a general governing-equation solution.
- Prove all relevant domain, correctness, uniqueness/ambiguity, limiting
  and failure properties; include stability/convergence only at the
  level actually established. Choose actual continuous derivatives/integrals
  when claiming continuum results, actual finite operator identities when
  claiming discretization, and prove correspondence before combining them.
- No placeholders or new axioms even temporarily in a delivered Lean file.
  A counterexample or missing theorem should be documented in the task
  report, not disguised by an extra assumption or proof flag.
- If a proof fails but the mathematical statement is correct, isolate a
  minimal failing lemma or dependency, inspect exact pinned definitions,
  use explicit intermediate equalities/inequalities and small lemmas, and
  preserve the original target. If the specification itself is wrong,
  record a minimal counterexample, explain the smallest correct
  specification and seek review before changing existing targets.
- Record original derivations and provenance in `docs/research/`.
  Maintain SI, normalization, real/complex, orientation, sign and domain
  conventions; specify empirical assumptions and validity ranges.

## 4. Integrate every scope (solo agent/integrator)

For a new mathematical work group, update the following as a transaction.
Copy the structure of an actual current group, such as `GraphTV`, rather
than creating a new schema.

| Path | Required change |
|---|---|
| `lean/AxiomGeo/L2/*.lean` or `lean/AxiomGeo/Physics/*.lean` | Actual definitions and completed proof terms for the declared scope, using shared definitions where appropriate. |
| `lean/AxiomGeo.lean` | Import new modules so the standard build reaches them. |
| `verification/theorems.json` | Add fully qualified names of every required theorem, exactly once; retain all existing targets. |
| `verification/Audit.lean` | Add one `#print axioms <fully-qualified-name>` per registered theorem, no duplicate/unregistered records. |
| `verification/campaign-l2.json` | New/extended group with `scope`, `outside_scope`, and list of required `theorems`. New campaign identity for expanded batch. |
| `verification/campaign-l3.json` | Update `requires_l2_campaign` to the exact current L2 campaign ID; retain existing L3 groups, theorem names and `requires_l2_groups`. |
| `benchmarks/cases.json` | Add unique case IDs, explicit parameters/units and expected independent results; include invalid/singular/ambiguous cases as applicable. Inspect the existing case schema. |
| `benchmarks/check_cases.py` / `benchmarks/offline_l2_*.py` | Register a deterministic independent check for each added case. Use exact rational arithmetic where appropriate, independent analytic or numerical checks with meaningful error tolerances otherwise. Do not calculate expected answers by calling the code being tested. |
| `verification/progress_catalog.json` | Add stable scoped child ID with title and exact `audit_group` in the relevant section. Keep every broad parent item and stable ID. A group can map to at most one catalogue item. |
| `docs/l2-offline-campaign.md` | Update inventory and pending status; map scoped child to parent IDs, state precise proved/candidate contract and remaining exclusions. |
| `docs/l2-completion.md`, `docs/roadmap.md`, `README.md` | Update campaign sequence, counts, unresolved obligations and current evidence boundary; historical successful counts stay historical. |
| `docs/progress/progress.{svg,html,md}` | Regenerate using the existing render command. Do not edit by hand or alter the historical snapshot to show progress. |
| `verification/test_campaign.py` / `verification/test_progress.py` | Add fail-closed regression tests when modifying evidence/coverage rules; no weakening of existing tests or allowlists. |

Check locally that every manifest name is unique; L2 and L3 partition the
full theorem inventory, every audit command matches a required theorem, the
L3 prerequisite points at the current L2 campaign, all group keys and
fixture IDs are unique, and every new group has exactly one catalogue
mapping. Maintain scope/exclusion prose with enough specificity to review
the mathematical claim. A newly declared group is **pending**.

## 5. Verification modes and commands

### Mode A — offline candidate construction (current campaign default)

From the repository root, run the inexpensive checks after a scientific patch:

```sh
python3 benchmarks/check_cases.py
python3 verification/test_campaign.py
python3 verification/test_progress.py
python3 verification/progress.py render
git diff --exit-code -- docs/progress/progress-snapshot.json
git diff --check
```

Inspect exit statuses and counts; do not ignore failing tests. Fixture
checks, synthetic gate tests and render consistency are not Lean
elaboration or proof evidence. Label new proofs "written, awaiting Lean
elaboration/kernel check." Docs-only changes do not require rendering.
Never use synthetic receipts as proof evidence.

### Mode B — local proof debugging (when local Lean checking is requested)

Use the installed pinned versions from `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json`; report missing tools/cache or changed pins.
Establish the dependency build/cache with approval if needed. When
dependencies already have compiled objects, an individual file can be
checked with (example existing module):

```sh
lake env lean lean/AxiomGeo/L2/FiniteOperators.lean
```

Use the actual edited file path. A missing imported object is a dependency
build issue, not mathematical failure. Record exact diagnostics and
elapsed time; if checking requires a broader build, request/confirm the
verification phase or record the blocker. Re-check dependents when changing
a shared lemma. Do not change theorem statements or increase limits blindly
to make errors disappear. A passing targeted check is valuable local
evidence, not a complete campaign certification.

### Mode C — consolidated verification (after explicit readiness/approval)

The existing `Lean audit` workflow is the authoritative CI pipeline. The
following Bash sequence mirrors its mathematical gates locally, using a
fresh ignored `verification-output/` directory, a prepared pinned
Lean/Mathlib cache, and no fabricated metadata (archive older outputs first):

```sh
set -euo pipefail
mkdir -p verification-output
git rev-parse HEAD > verification-output/commit.txt
lean --version
lake --version
python3 benchmarks/check_cases.py | tee verification-output/benchmark-receipt.json
python3 verification/test_campaign.py 2>&1 | tee verification-output/gate-self-test.log
python3 verification/test_progress.py 2>&1 | tee verification-output/progress-self-test.log
lake build 2>&1 | tee verification-output/build.log
lake env lean verification/Audit.lean 2>&1 | tee verification-output/axioms.log
python3 verification/check_audit.py verification-output/axioms.log verification-output/axiom-receipt.json
python3 verification/check_campaign.py verification-output
```

If dependencies are missing, use the repository's pinned dependency/cache
setup from README and CI, preserving `lake-manifest.json`; no automatic
dependency upgrades. The actual workflow also captures environment,
manifests, run identity and final status; it uploads
`zip-axiomgeo-audit-<run-id>-<attempt>` even on failure. Preserve evidence
for both successful and failing attempts. Do not run `capture --ci` on
local or synthetic records. Use the genuine successful matching artifact
and existing [progress capture procedure](../progress/UPDATE.md) only after
the authorized audit, with unchanged audited proof inputs. Do not publish
or dispatch the workflow as part of this offline phase.

### Campaign readiness is not proof completion

The integrator reviews **all applicable** scientific parent obligations
against their child scopes (not just the latest batch). A consolidated
verification can be recommended only when the intended candidate inventory
is reviewed, existing failures are addressed or explicitly reported,
domain/failure/ambiguity obligations and fixtures are present, dependencies
and registration are coherent, and the gates remain intact. Document and
review remaining blockers before recommending verification; never call
the whole library complete if blockers remain.

After a full successful audit, certify only the matched verified scopes,
not unrelated broad science, validation or native/software items. Keep
the remaining scope list and next steps visible.

## 6. Commit, replay and hand off

Run `git diff --check` and review all changes; add only intended files.
Local example (use a meaningful task-specific commit title):

```sh
git add <reviewed-paths>
git commit -m "L2: prove scoped mathematical contract"
git format-patch -1 HEAD --stdout > ../axiomgeo-task.patch
```

For a standalone patch, test application in a clean disposable worktree
created at the exact base; use `git apply --check` and `git am` in that
worktree, then compare the resulting Git tree with the candidate tree.
Do not reset or discard the user's worktree. If multiple commits depend on
one another, provide patches in base order. Preserve existing committed
proof statements, fixtures, and snapshot. Report the patch, base commit,
tasks covered, unresolved tasks, results and explicit skipped checks using
[the handoff template](HANDOFF.md). Leave an actionable next task.
