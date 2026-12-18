# AxiomGeo: product definition and engineering direction

Status: target specification. Capabilities and interface shapes below describe
the intended product, not claims that a released implementation exists.
The current phase is the [L2 mathematical campaign](l2-completion.md).

## 1. Purpose

AxiomGeo enables geoscientists, geophysicists and data scientists to express
field measurements, compute forward predictions, infer physical parameters
or earth structures, and understand what the observations can and cannot
resolve. Use a single scientific backbone for different methods instead of
isolated formulas and method-specific scripts. Lean supplies precise model
and algorithm contracts; Rust eventually supplies fast computational kernels;
Python exposes composable workflows; Studio makes geometry, signals, models,
residuals and uncertainty inspectable.

An important use case is exploring an unknown subsurface **without pretending
that a unique true model is recoverable**. When different admissible models
produce equivalent observations, return compatible models, recoverable
features, bounds or a prior-dependent posterior, as appropriate. A good fit
is not evidence of unique identification.

Field geophysics is the initial scope. Laboratory characterization is
deferred. Be explicit about unsupported physics, geometry, material laws and
uncertainty. A limited model is useful when clearly scoped; it is not a
substitute for the complete target.

## 2. User workflows

1. **Define/import a survey.** Coordinates and CRS, topography, boreholes,
   source and receiver geometry/orientation, channels, time/frequency,
   calibrated SI quantities, masks, covariance/noise and provenance.
   Accept regular grids, irregular point/line layouts and multidimensional
   meshes; retain raw measurements and calibration metadata.
2. **Choose physics and admissible model.** Examples: stratified layers,
   spatial fields, bodies/objects, interfaces, anisotropic tensors,
   heterogeneous or coupled properties. Declare applicable material laws,
   boundary and initial conditions, parameter constraints, units and model
   discrepancy. Select an analytical, discrete or native implementation
   whose domain matches this problem.
3. **Forward model and diagnose.** Evaluate observables at the actual survey
   geometry, predict signals/profiles/time series, sensitivities and
   instrument response. Compare to measured data using the correct mask,
   likelihood/weights and units. Expose domain failures and discretization
   or numerical error rather than silently returning an invalid prediction.
4. **Inverse model.** Fit a deterministic objective or infer a posterior;
   support an optional initial model, data-informed initialization, multi-start
   and coarse-to-fine strategies. Do not promise globally optimal solutions
   or an initialization-free universal solver. Distinguish fixed geometry,
   layer/object parameters, unknown model dimensions and spatial fields;
   support constraints, regularization and priors explicitly.
5. **Quantify what is learnable.** Find null directions, observationally
   equivalent models, parameter trade-offs, conditional recoverable
   features, resolution, credible/compatibility intervals and predictive
   checks. Distinguish measurement noise, calibration uncertainty, prior
   sensitivity, model discrepancy and numerical errors. Support simultaneous
   calibration/inversion and joint, time-lapse or multi-method inversion when
   justified by a shared model.
6. **Explore/report.** Link maps, profiles, sections/volumes, boreholes,
   waveforms, spectra, fit diagnostics and posterior/uncertainty views.
   Preserve physical coordinate axes and units; edit assumptions and rerun
   models while keeping reproducible result and provenance exports.
7. **Reproduce and compare.** Save configuration, data hashes/versions,
   seeds, solver settings, numerical precision, environment, assumptions,
   code/proof scope and diagnostics. Compare against independent analytical,
   synthetic and licensed field cases in GeoInverseDB.

## 3. Scientific method coverage

The living catalogue in `verification/progress_catalog.json` is the canonical
scope inventory. The following capabilities are intended end states;
each may need numerous separately demonstrated models, geometry cases and
algorithms. Every listed scope requires a precise admissible domain.

| Family | Forward and inverse targets | Important boundaries |
|---|---|---|
| Electrical DC/IP/SP | 1D vertical electric sounding, 2D/2.5D and 3D resistivity tomography (surface, topography, irregular/electrode/borehole configurations); spectral/time-domain polarization, SP, time-lapse | Current/voltage convention, signed geometric coefficient, interface/point-source flux, anisotropy, contact/instrument response, inverse null spaces |
| Gravity/gradiometry | Analytical bodies, distributed density, vector/tensor observations, terrain and elevation corrections, depth/shape/density/void estimation | Singularities, coordinates, equivalent mass/distribution, continuation instability |
| Magnetics | Vector/dipole and distributed bodies, induced/remanent/anisotropic magnetization, susceptibility, correction and spatial inversion | Field orientation and sign, magnetization/demagnetization, source equivalence |
| Seismic | First arrivals and refraction on lines/grids/irregular arrays; ray/eikonal tomography, reflection, imaging, acoustic/elastic full waveform inversion, surface waves, ambient and borehole measurements | Admissibility, ray family vs actual first arrival, boundary traction, mode conversion, source uncertainty, nonconvexity |
| GPR | Layered and finite-offset/CMP time/reflection, antenna coupling, direct/air wave and time-zero, waveform modelling, deconvolution/migration and permittivity imaging | Conductive/dispersive media, antenna/source model, attenuation and depth/velocity/time-zero tradeoffs |
| EM | FDEM/Slingram (including low-induction reduction), TEM transients and waveform response, MT/AMT, VLF and controlled-source, 2D/3D irregular/airborne/borehole configurations | Complex phasor convention, coil height/tilt/geometry, electric vs magnetic amplitudes, passivity, validity of approximations |
| Radiometrics/particles | Decay and equilibrium, spectral counts, response matrices, activity and K/eU/eTh, transport/attenuation/height, neutron and muon methods | Count law vs count mean, detector dead time/efficiency, calibration, equilibrium and abundance ambiguity |
| Other methods | NMR/Bloch/relaxation, flow/tracers, thermal/freeze, poromechanics/geotechnical, geodetic and borehole, acoustic/remote sensing | Constitutive assumptions, multi-physics coupling, sensor operators, limited domain and uncertainties |

Shared foundations (dimensions, coordinate transforms, observations,
calibration, probability, inverse mathematics, signal processing and
numerical methods) must be reusable across these families. A physical proof
of a forward equation, a statistical inverse problem and a numerical solver
are separate contracts.

## 4. Data and mathematical contracts

The names below are proposed interface concepts, not final Python/Rust class
names. Keep interfaces simple initially; stabilize shapes and semantics before
adding wrappers or orchestration. Use SI units internally with explicit
conversion/semantic tags at boundaries (e.g. frequency vs activity;
absolute temperature vs increment). Record frame, CRS, handedness, depth
sign, phasor and axis conventions. Indices must refer to the same sources,
receivers, times and channels in every related array.

| Concept | Required information and intended shape |
|---|---|
| Survey | Spatial source/receiver positions `(n_source, 3)`, `(n_receiver, 3)` in a declared frame (2D represented explicitly or embedded); source/receiver orientation and IDs; optional mesh, terrain and trajectories |
| Observations | Indexed rows `(n_obs,)` or labeled axes such as `(trace, time, component)` and `(configuration, frequency, component)`; real/complex/count values as appropriate, unit and boolean validity mask of matching shape; observation-to-geometry mapping |
| Calibration/noise | Known or inferred instrument parameters with SI units, response domain, uncertainty; covariance logically `(n_obs, n_obs)` for the selected real representation (or an equivalent operator/factor), or explicit count/complex/missing-data law |
| Model | Typed parameters `(n_param,)`, spatial field on cells/nodes or variable-size object/layer structure, physical properties, admissible domain, parameter-to-field map, mesh/index/frame metadata |
| Forward problem | Problem definition including source, boundary/initial conditions, forward map `F: admissible model -> predicted observations`, instrument response, and discretization; output matches observation indexing and units |
| Sensitivity | Linear map from parameter perturbations to observation perturbations; logical Jacobian `(n_obs, n_param)`, JVP/VJP/adjoint operators where dense allocation is unsuitable; explicit complex representation and weighted inner products |
| Inverse problem | Objective or normalized likelihood/prior (or explicitly unnormalized posterior kernel with conditions for propriety), constraints, noise/mask semantics, optional starting point and termination controls |
| Result | Predicted observations, parameter estimates/compatible sets or posterior samples `(chain, draw, parameter)` when fixed-dimensional, uncertainty/resolution and residual diagnostics, trace of termination, failure/out-of-domain reasons, assumptions and evidence IDs. Variable-dimensional models need a structured/ragged representation. |

Missing observations are not zero measurements. Count-model means are not
observed counts. Covariance positive semidefiniteness alone does not justify
an ordinary nonsingular density. A real function's totalization (e.g. division
by zero in Lean) does not make an invalid physical model admissible. Use
explicit checked failure/diagnostic contracts for native execution.

Scientific comparisons must use compatible geometry, units, indexing,
boundary conditions, model domain and reference definitions. Never collapse
complex values to amplitudes without explicitly defining the observation
model. Avoid dense matrices by default for large spatial problems; provide
well-defined matrix-free and sparse operators.

## 5. Architecture and Axiom-family roles

The sequence is a staged design, not an instruction to create all directories
or APIs now.

| Layer | Responsibility |
|---|---|
| Lean (`lean/AxiomGeo/`) | Physical quantities, geometry, forward laws, probability/inverse problem statements, L2 correctness obligations, then L3 exact/reference algorithms and numerical guarantees. The current namespaces are Foundations, Methods, Physics, Inverse, L2 and L3. |
| Evidence (`verification/`, `benchmarks/`, `docs/`) | Named theorem and scoped group manifests, independent fixtures, gate and progress tests, scientific sources, traceable audit outputs; stable task IDs and explicit exclusions. |
| Rust (future) | Typed, efficient kernels and problem/solver structures; explicit checked inputs, sparse/matrix-free operations, deterministic and documented parallel reductions; reference correspondence and applicable floating-point error analysis before L4 claims. |
| Python (future) | Thin, ergonomic bindings and composable forward/inverse APIs; NumPy/xarray, explicit units and scientific IO interoperability; no divergent duplicate core physics. |
| GeoInverseDB | Versioned original/reference problems, synthetic and field data where licensing permits, intentional ambiguity examples, documented independent derivations, cross-solver results and reproducible benchmarks. |
| Studio (future) | Linked plots and modelling on native/portable backends; interactive 2D/3D, optional offline WebGPU/WASM exploration after core API stabilizes. |

AxiomAD should provide verified differentiation of supported mathematical
objectives/forward operators (including sensitivity and adjoint
correspondence); AxiomInfer should provide posterior, optimization/inference
algorithms only where their actual verified contracts cover the problem;
AxiomGP should provide spatial kernels, stochastic processes, GP/kriging,
filtering/smoothing and model uncertainty. Verify provider versions,
capabilities, array/parameter ordering, real/complex conventions, constraint
transforms/Jacobians and numerical semantics before claiming integration.
Until then prove local provider-independent contracts; do not invent provider
APIs or introduce circular proof dependencies. AxiomGeo owns domain physics,
surveys, calibration, inverse modelling semantics, benchmark data and the
user-facing geological problem workflow.

## 6. What each proof level means

Follow [the current roadmap](roadmap.md) and
[progress semantics](progress/UPDATE.md).

| Level | Required meaning for an applicable scoped mathematical feature |
|---|---|
| L0 | Explicit mathematical/algorithm specification and domains, assumptions, contracts and goals. |
| L1 | Kernel-checked mathematical properties of definitions; not yet sufficient correctness. |
| L2 | Applicable mathematical correctness of the specified algorithm/model: soundness, applicable existence/uniqueness or explicit ambiguity, physical derivation/conditional assumptions, limits/failure cases, and relevant stability/consistency/convergence contracts. Scope must say exactly what is excluded. |
| L3 | Executable reference algorithm matched to the L2 contract with applicable exact/finite-iteration/numerical guarantees. Existing exact-rational pilot scopes are not general floating-point or native correctness. |
| L4 | Native implementation/reference correspondence with applicable IEEE/special-function/error, reduction and platform-domain guarantees. |

The current automation certifies scoped L2/L3 only; other levels require
their own appropriate gates. Candidate, elaborated, audited and release-ready
are different statuses. Full mathematical completion is not an unlimited
promise to solve every conceivable geology/PDE: every intended method must
have a reviewed, finite, explicitly bounded scope decomposition, with
uncovered scientific capabilities and blockers visible. Do not remove tasks
or narrow the agreed targets merely to close a progress indicator.

## 7. Milestones and acceptance

**M1: L2 campaign.** Finish reviewing the complete intended scientific
inventory, decompose each broad task into genuine mathematical child
obligations, write proofs and independent cases, resolve known build errors,
then complete the consolidated kernel and axiom audit. Keep engineering-only
tasks separately tracked. Explicit unresolved blockers mean the applicable
scope is not complete; a clean build of existing scopes does not by itself
close the broad library. No requirement to prove physically false claims.

**M2: L3 reference.** Executable reference implementation of each agreed
algorithm with mismatch rejection, exact/reference correspondence, defined
termination, error enclosures/limits and cross-comparisons with L2
contracts. Extend only after agreed L2 priority is met.

**M3: Native correctness and integration.** Implement Rust incrementally
against references and independent cases, add provider contracts and
applicable L4 arithmetic guarantees. Establish representation, I/O,
platform, parallel/reduction and failure contracts. Measure runtime/memory
against independent implementations on documented data sizes; never assert
speedups without measurements. Sparse/matrix-free/streaming first where
appropriate, GPU only where justified and checked.

**M4: Public usable geophysics library.** Stable Python APIs, reproducible
end-to-end examples for method families, benchmark corpus, versioned
interfaces and metadata, documented license and distribution, uncertainty
diagnostics and field validation. Release per supported scope; no blanket
claim of certified field accuracy. Test representative Linux/Windows
environments and any additional platforms actually supported.

**M5: Studio.** Usable linked geometry, models, observations and uncertainty;
interactive inversion/survey design and result export grounded in M4.
Test coordinate and selection linkage, data/mask integrity, reproducibility,
latency and accessibility as engineering evidence, not L2 theorem counts.

The end product requires proof evidence *and* independent validation
(analytical identities, mesh-refinement/solver tests, intentional
non-identifiability, noise/missing data, synthetic and properly licensed
field cases, comparisons and performance). GeoInverseDB should be able to
demonstrate both a uniquely recoverable ideal case and a deliberately
non-identifiable case for applicable families. The catalogue remains the
authoritative full-library checklist. See [the agent work queue](agents/WORK-QUEUE.md)
for recommended order and dependency boundaries.
