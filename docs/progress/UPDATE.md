# Maintain the progress map

The source of the roadmap is `verification/progress_catalog.json`. The source
of checked L2/L3 obligations is the existing campaign and theorem manifests.
`progress-snapshot.json` records the last successful audit, per-group scope and
fingerprint, the audited commit/tree, proof-input digest and counts. Its initial
snapshot was seeded from the successful run 49469645888: all 319 named axiom
records, both group receipts, 61 benchmark fixtures and eight gate tests were
reviewed against the pinned source tree. No synthetic evidence was used for
that snapshot. The audit log is linked from the map.

## Refresh after each successful audit

The workflow creates `progress/` in its consolidated evidence archive only
after the full build, axiom audit, fixture checks and L2/L3 gate have passed.
To update the committed README graphic from a newer audit, download the real
successful run's archive, then run the capture command from the repo root:

```sh
# Substitute the successful run ID (and run attempt if not 1).
gh run download RUN_ID -n zip-axiomgeo-audit-RUN_ID-1 -D /tmp/axiomgeo-evidence
python3 verification/progress.py capture /tmp/axiomgeo-evidence
git add docs/progress/progress-snapshot.json docs/progress/progress.svg docs/progress/progress.html docs/progress/progress.md
git commit -m "Refresh verified AxiomGeo progress map"
```

Use a fresh extraction directory for each run. The downloaded evidence must
be from the current proof inputs (a later docs-only commit is fine). The
capture command checks the recorded successful job status, run provenance,
proof-input digest from the audited Git commit, copied manifests, complete
axiom/benchmark receipts, both recomputed campaign receipts and the gate
self-test result. It rejects failed or mismatched evidence rather than
promoting roadmap tasks. These checks are consistency checks, not a signed
attestation: use the actual trusted GitHub Actions artifact.

The workflow needs only `contents: read`; it does not make commits or push to
the repository. The README shows the last committed snapshot; refresh it via
the command above or include the refreshed files in the next development
patch. Changes limited to `docs/progress/` do not trigger another Lean audit.
The baseline run predates the new run-ID metadata and generation step, so use
the committed initial snapshot for that run, not the capture command.

## Update the roadmap in a development patch

1. Keep each scoped work item's ID stable. Add new items under the appropriate
   section, or split overly broad tasks with new IDs. Map an item to an audit
   group by its exact `audit_group` key once the corresponding proof scope is
   declared. A group can map to at most one item.
2. Add/extend actual obligations in the proof campaign manifests as usual.
   Run `python3 verification/progress.py render` to regenerate the views from
   the last successful snapshot. An unchanged verified scope retains its
   historical level; new or modified groups appear pending. If the proof
   inputs changed, the view also carries a prominent historical-evidence
   notice. Newly declared groups without catalogue mappings are displayed in
   an unmapped section rather than disappearing.
3. Run `python3 verification/test_progress.py`. Include the generated views
   in the patch. Capture new evidence only after CI passes.

The generator uses the Python standard library. The SVG is suitable for a
GitHub README (no executable HTML is required), the Markdown inventory can
be browsed on GitHub, and the HTML is self-contained with search, level filters,
and expandable scope details. There are no CDN dependencies.

## Level semantics

- Planned/ungraded: no checked proof scope; some implementation may exist.
- Pending: a scope is declared or changed but lacks matching audit evidence.
- L0: specification; L1: checked mathematical properties.
- L2: applicable correctness under documented assumptions.
- L3: verified reference algorithm and applicable numerical guarantees.
- L4: native correspondence and applicable floating-point error guarantees.

Only L2/L3 promotion is implemented because those are the existing gates.
The L0/L1/L4 colors are reserved; add explicit appropriate gates before
capturing those levels. In particular a successful L3 exact-rational proof
must never turn a native Rust/GPU task green. A broad method is not certified
by a narrow analytical submodel. Gray roadmap entries include not-yet-graded
implementation and validation tasks, and counts are not a weighted project
completion estimate. Laboratory characterization remains deferred.
