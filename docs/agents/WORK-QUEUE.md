# AxiomGeo work queue

This queue decomposes the agreed broad library inventory into **assignable
work packages**. It is not a new verification manifest, and package IDs
below are scheduling labels, not audited scope IDs. The source of truth
for parent items is `verification/progress_catalog.json`; for actual
proof scopes use the campaign manifests and
[offline ledger](../l2-offline-campaign.md).

## Start here

At batch 020, there are 966 L2 and 59 retained L3 theorem candidates in
107 L2 and five L3 groups. The historical successful audit covers 319
statements (284 L2, 35 L3). Thus 682 L2 and 24 L3 candidates are pending,
not proved by the historical audit. 173 original broad ungraded catalogue
items remain (146 outside the three delivery/evidence sections and 27
in those sections). Some of the 146 have engineering or validation
components; do not force inappropriate L2 claims on them. Recalculate
counts from the live tree; these are a dated starting baseline, not a
permanent progress counter.

1. For a known failing proof, claim GEO-00. In candidate-only mode do not
   endlessly guess fixes without current diagnostics; record exact known
   errors and move on when the fix is already drafted.
2. Prefer shared foundations GEO-01–GEO-12. Especially useful next
   slices: actual continuum operator identities (GEO-06), full
   correlated likelihoods (GEO-03), general optimizer conditions
   (GEO-04), mesh/discrete-to-continuum guarantees (GEO-10),
   and Krylov/conditioning mathematics (GEO-09).
3. Method packages GEO-13–GEO-23 may proceed in parallel where real
   prerequisites already exist. Start from the closest existing scoped
   model and extend its explicitly listed excluded obligation.
4. Integration GEO-24 and cross-method checks GEO-25 establish
   mathematical interfaces and benchmark readiness. GEO-26–GEO-27 are
   later implementation/delivery work, not new L2 campaigns.

A package is intentionally larger than a single agent turn. Claim a
specific subtask such as `GEO-06/coordinate-divergence` with exact parent
IDs. The listed first slices are recommended starting points, not a
license to ignore other scope obligations or write redundant proofs.
Read existing child scope/exclusions before choosing. Dependencies below
are helpful prior contracts, not hard requirements to prove every member
of a prior package before independent work; explicitly record any
unavailable prerequisite and the resulting narrower scope. Do not invent
a provider theorem or assume the desired result.

Each mathematical package is complete only after the parent scopes have
been decomposed and reviewed, all applicable subcontracts are proved and
audited, independent cases pass, and remaining gaps or deliberately
excluded capabilities are explicitly reviewed. See
[workflow](WORKFLOW.md) and [handoff](HANDOFF.md). An agent should normally
finish one well-defined scope and report the next, rather than mark the
whole package complete.

## Suggested next concrete tickets (batch 020 starting point)

These are proposed child-scope targets, not claims that no equivalent proof
exists in a later checkout. Check the existing definitions and ledger
before claiming one. They may be assigned independently when dependencies
are available.

| Ticket | Target and required check |
|---|---|
| GEO-06/coordinate-operators | Define actual coordinate derivatives, gradient and divergence for smooth scalar/vector fields in a fixed Cartesian frame. Derive a product rule and curl-gradient identity from precise differentiability/mixed-derivative conditions; state whether commutation is proved or supplied. Test a nonconstant multivariate polynomial, signs and constant field. |
| GEO-06/point-source | Link radial flux normalization to the weak point-source equation on an identified domain, using test functions and an excised-ball limit. If the necessary integration theorem is missing, isolate the boundary-limit lemma and keep distributional equality outside scope. |
| GEO-03/whitening | Define correlated Gaussian whitened residual and log-likelihood for a certified nonsingular factor. Prove equivalence with the covariance quadratic form and determinant scale; normalize by actual change of variables, or leave normalization explicitly outside the narrower scope. Reject singular factors; test off-diagonal covariance. |
| GEO-04/convex-optimality | Prove necessary directional variational inequality for a differentiable convex feasible problem, and sufficiency/gap under convexity. Include active inequality constraints and distinguish strict convexity from mere convexity. |
| GEO-09/cg-step | Define an actual exact-real CG step using SPD matrix and nonzero residual/direction; prove denominator sign, step minimizes the quadratic along that direction, and residual orthogonality under stated invariants. Follow with conjugacy and finite dimension termination, not assumed in the first scope. |
| GEO-10/summation-by-parts | Prove discrete integration by parts on a finite interval with explicit endpoint terms and spacing; show the correct adjoint for a chosen boundary convention. Test nonzero boundary flux and a one-cell limiting case. General mesh convergence remains separate. |
| GEO-13/spectral-layer | Derive the positive scalar layered spectral DC transfer from actual two-exponential homogeneous solutions and potential/current continuity, with positive thickness and wavenumber and nonzero denominators. Recover the existing transfer formula and zero-thickness/homogeneous limits; Hankel surface integration remains separate. |
| GEO-19/vector-energy | Derive Poynting energy balance under a precise smooth field and constitutive/source domain; require actual differential identities, including the divergence term. Isolate a reduced contract if the general tensor calculus dependency is missing. |
| GEO-21/poisson-thinning | Derive the observed count-mass law after an independent Bernoulli detection process with efficiency in [0,1] and Poisson incident counts, including endpoint efficiencies and mean/variance. Do not equate the existing linear expectation model with the count distribution. |
| GEO-24/implicit-sensitivity | Derive the directional solution sensitivity for a parameterized invertible linear forward system and its objective adjoint, conditional on actual differentiability and solvability. Verify weighted inner-product and finite perturbation cases; leave provider APIs and native differentiation outside scope. |

## GEO-00 — Existing failures and inventory integrity (first priority)

Current known failure evidence: audit #12 failed at IntervalEnclosures,
CompositeMidpoint and CovariancePropagation; candidate fixes are already
present from batch 018. Graph energy and detector fixes compiled in that
audit. Inspect the latest actual error logs and working tree; verify the
fixes with targeted Lean checks only when local execution is requested.
Retain theorem statements, the pinned toolchain and gate requirements.

- Check all declared theorem names, imports, audit commands, manifests,
  L3 prerequisites and fixtures. Resolve duplicates or omissions without
  deleting intended targets.
- When local checking is requested, isolate the first failing module/lemma,
  compile dependencies, check the unchanged mathematical statement, then
  repair the proof and run relevant checks. Report exact diagnostics.
- The full consolidated audit remains deferred until the candidate
  campaign is approved. No snapshot or proof-level promotion here.

## Shared mathematical work packages

### GEO-01 — Units, geometry, survey and clocks

Parents: `foundations.rational-units`, `foundations.dim-calculus`,
`foundations.crs`, `foundations.terrain`, `foundations.data`,
`foundations.survey-ops`, `foundations.time`.

Prior contracts: Quantity, AffineQuantities, Geometry, Survey,
RationalDimensions, UnitDifferentiation, OrthogonalFrames, ClockNetworks,
ObservationComposition, BoreholeSegments, GeodeticBaseline.

First slices: typed absolute versus difference quantities and rational
powers with actual real-power domain; dimension-aware chain rule and
integrals; proper rotations versus reflections and frame composition;
piecewise trajectory and uncertain geometry derivatives; observation
selection/mask composition, time-dependent clock maps.

Acceptance: domain-preserving conversion roundtrip, frame/measurement
invariance, dimension semantics, Jacobian/uncertainty propagation and
explicit singular transforms, invalid logarithm, missing-data and
clock-origin ambiguity cases. General geodetic projections need an
identified CRS/domain, not an arbitrary orthogonal matrix.

### GEO-02 — Instrument response and calibration

Parents: `calibration.nonlinear`, `calibration.drift`,
`calibration.transfer`, `calibration.timing`,
`calibration.orientation`, `calibration.joint`.

Needs GEO-01 and relevant signal/probability contracts. Build from
Calibration, CalibrationBounds, CalibrationModels, ClockNetworks and
DetectorResponse.

First slices: monotone nonlinear response inverse and its Lipschitz
bound, drift with reference times/temperature, transfer/sampling
operator, time-zero and orientation Jacobians, joint calibration/earth
parameter likelihood and observational equivalence.

Acceptance: calibrated forward observation agrees with correction on
its domain; distinguish saturation, zero gain, clipping, offset and
timing confounding from invertible cases. Include uncertainty and
joint/unknown calibration rather than assuming true calibration known.

### GEO-03 — Probability, proper likelihoods and uncertainty

Parents: `probability.gauss`, `probability.poisson`,
`probability.cov`, `probability.robust`, `probability.complex`,
`probability.uncertain`, `probability.diagnostics`.

Prior contracts: FiniteProbability, GaussianDensity, CovariancePropagation,
ConditionalMoments, ComplexLikelihood, CensoredRobust and ModelEvidence.

First slices: multivariate Gaussian with SPD covariance (normalization,
whitening and quadratic/log-density equivalence); singular covariance as
a distinct measure/support model; independent Poisson products and
counting/superposition; explicitly normalized censored/missing/robust
laws; complex Gaussian with declared real representation; total
expectation/covariance and calibrated predictive observables.

Acceptance: prove normalization, positivity, moment or likelihood
identities under explicit domains, failure cases (zero evidence,
nonpositive variance, singular support, censoring/missingness), and
permutation/units consistency. Diagnostic calibration and empirical
coverage also need statistical simulation evidence; do not infer them
from normalization alone.

### GEO-04 — General inverse mathematics and optimization

Parents: `inverse.rank`, `inverse.constraints`, `inverse.regularize`,
`inverse.nonlinear`, `inverse.opt`, `inverse.partial`.

Needs GEO-03, GEO-09 and GEO-11 as applicable. Read LinearIdentifiability,
FiniteQuadratic, GeneralRegularization, VariationalInverse,
NonlinearModelBounds, SparseProximal, GraphTV and QuadraticLineSearch.

First slices: null-space and recoverable linear features, stability using
a lower singular/energy bound; convex feasible-set optimality
necessity/sufficiency and nonnegative least squares KKT with constraint
qualification; coupled regularized inverse and proximal optimality;
differentiable nonlinear remainder/trust-region descent; iteration
bounds or convergence under explicit convexity, smoothness and step
conditions.

Acceptance: prove solution or stationary-point correctness and clarify
existence, uniqueness, conditional rates, stopping/residual criteria and
failure. Include rank-deficient, ill-conditioned, nonconvex and active
boundary cases. Exact line minimization is not CG or general nonlinear
optimizer convergence; avoid promising a global optimum without its
hypotheses.

### GEO-05 — Model search, fingerprints and joint design

Parents: `inverse.initial`, `inverse.objects`, `inverse.fingerprints`,
`inverse.design`, `inverse.joint-inverse`, `inverse.time-lapse`.

Needs GEO-01, GEO-03, GEO-04 and relevant method contracts. Reuse
MatchedTemplates, JointResolution, ModelEvidence and FiniteStateFilter.

First slices: admissible initialization and coarse-to-fine model
mapping; template detection with nuisance amplitude/background
and ambiguity; finite model/shape/layer families with explicit
dimension and equivalence; combined observation null-space/Fisher
information and survey-design criteria; shared/time-varying parameter
coupling and change observables.

Acceptance: distinguish optional starting model from certified convergence;
prove where combining data improves identifiability and when it does not.
Show cases with indistinguishable distinct shapes/layers, false
fingerprints and different calibration versus actual change. Statistical
detection thresholds and model selection require defined noise/prior laws.

### GEO-06 — Continuum operators, PDEs and source laws

Parents: `fields.vector`, `fields.pde`, `fields.green`,
`fields.conserve`.

Needs GEO-01; read Potential, VectorPotential, PolynomialField and
ContinuumFlux. This supplies central mathematical physics dependencies.

First slices: actual coordinate partial derivatives, gradient,
divergence and curl on finite-dimensional real spaces, product/chain
rules and continuous mixed-derivative identities with smoothness;
integration by parts and divergence/flux identities on explicit domains;
weak/distributional derivative and source equations for inverse-distance
potential with normalized singular flux; Laplace/Poisson uniqueness
under suitable boundary/gauge/coercivity conditions.

Acceptance: independent of discretization, state function spaces,
regularity, domains, test functions, boundary condition and source
normalization. Do not generalize radial/smooth-away-from-source formulas
to distributional equality without proving it. Add analytic limiting,
sign, boundary and singular-source cases. If Mathlib lacks a necessary
general theorem, develop the restricted useful lemma and document the
precise dependency, not an axiom.

### GEO-07 — Constitutive laws and interfaces

Parents: `fields.layered`, `fields.elastic`, `fields.porous`,
`fields.archie`, `fields.em-mix`, `fields.moduli`,
`fields.anisotropy`.

Needs GEO-01, GEO-06. Read LayeredFlux, ElasticEnergy, ElasticPlaneWaves,
AnisotropicFlux, Petrophysics, DebyeResponse and ComplexLayerPort.

First slices: interface transmission from field and flux continuity,
anisotropic positive constitutive tensors and coordinate transforms,
vector stress/strain and traction/energy identities, bounds for positive
mixtures and effective moduli, Archie/Waxman-Smits and fluid substitution
conditional on empirical/model assumptions.

Acceptance: preserve units, passivity/positivity and interface balance,
homogeneous and limiting material cases, anisotropic orientation,
parameter-tradeoff and out-of-domain examples. State empirical validity
ranges; mathematical consequences do not validate the empirical law.

### GEO-08 — Enclosures, quadrature and special functions

Parents: `numerical.interval`, `numerical.quad`, `numerical.special`.

Prior contracts: IntervalEnclosures, ReciprocalEnclosures, MidpointBound,
CompositeMidpoint and existing L3 quadrature reference (retain L3).
First slices: interval division/domain exclusion and monotone
transcendental enclosures; real integral approximations with proved
regularity/remainder estimates; Bessel/Hankel/Legendre identities and
bounds for the actual kernel definitions where needed by layered physics.

Acceptance: show inclusion of the mathematical true value, including
zero-width intervals, negative arguments, near poles/singularities and
valid truncation domains; explicitly bound tails/error rather than
assuming a floating-point library is exact. General executable interval
evaluation and IEEE certificates belong later.

### GEO-09 — Linear algebra, residuals and Krylov mathematics

Parents: `numerical.linear`, `numerical.residual`, `numerical.krylov`.

Prior contracts: Linear2, FiniteOperators, FiniteResidualBounds,
FiniteQuadratic, QuadraticLineSearch. First slices: general matrix
inverse/solve under nonsingularity, lower bound and conditioning
certificates; pivot/factor identities with specified admissible pivots;
CG residual orthogonality, conjugacy, descent and termination in exact
arithmetic under SPD; GMRES/MINRES residual minimization conditions and
preconditioner admissibility.

Acceptance: exact real correctness with actual iterates, applicable
iteration/error bounds, zero/singular pivots and inconsistent/rank
deficient systems, SPD vs indefinite cases; distinguish residual norm
from solution error. Do not claim a native sparse solver from abstract
matrix identities.

### GEO-10 — Meshes, discrete operators and convergence

Parents: `numerical.grid`, `numerical.diff`, `numerical.fd`,
`numerical.fv`, `numerical.fem`, `numerical.bem`,
`numerical.ode`, `numerical.pde`, `numerical.adaptive`.

Needs GEO-06, GEO-07, GEO-08, GEO-09 as applicable. Existing scopes:
ConservativeGraph, GraphDirichlet, TimeStepping, FiniteMixing,
LinearElements, DiscreteVectorCalculus, ElementAssembly, FiniteVolumeFlux.

First slices: finite-domain summation by parts and boundary closures,
general mesh orientation/geometry and discrete conservation; local
truncation error for finite differences; energy/CFL stability for actual
discrete schemes; multidimensional element basis and weak assembly;
boundary integral consistency, ODE local/global error; convergence
from stability plus consistency on a defined refinement family;
a posteriori indicators and multigrid transfer relations.

Acceptance: actual discrete scheme, correct boundary/source data and
indexing, stability in a stated norm, explicit h/dt dependence and
convergence assumptions tied to an identified continuum solution.
Test manufactured solutions, refinement rate, zero source and oversized
steps. A finite graph identity does not prove continuum convergence.

### GEO-11 — Adjoint, derivatives and error composition

Parents: `numerical.adjoint`, `numerical.errors`.

Needs GEO-01, GEO-03, GEO-06, GEO-09 and GEO-10 as relevant. Reuse
DirectionalCalculus, FiniteOperators, ObservationComposition,
CovariancePropagation, FiniteResidualBounds and NonlinearModelBounds.

First slices: prove directional derivative of a composition and actual
objective; adjoint sensitivity of a uniquely solvable parameterized
system, with correct inner products and explicit differentiability;
transpose/complex adjoint consistency and linearized observation map;
compose model, input, quadrature, discretization and solver errors.

Acceptance: prove correspondence to defined actual derivative, not just
a transpose identity; check dot-product and perturbation fixtures,
ill-conditioned inverse and invalid domain. Native floating-point error
terms require later evidence; propagate stated bounds conditionally now.

### GEO-12 — Signals, filtering and deconvolution

Parents: `signals.conv`, `signals.dft`, `signals.nonuniform`,
`signals.tf`, `signals.filter`, `signals.corr`, `signals.resample`,
`signals.deconv`, `signals.svd`, `signals.picking`, `signals.fk`,
`signals.provenance`.

Needs GEO-01, GEO-03, GEO-04, GEO-09 where relevant. Reuse Convolution,
CyclicDFT, SignalStability, StableFilter, SpectralInverse, MatchedTemplates
and CorrelationWindow.

First slices: cyclic vs finite zero-pad convolution theorem and Parseval,
normalization/adjoint and FFT decomposition; nonuniform transform
operators and sampling/aliasing limits; STFT/wavelet reconstruction
conditions; filter stability, noise propagation and time/frequency
conventions; regularized/masked deconvolution and identifiability
(including unknown/blind kernel); low-rank projection and waveform
picking/shift stability; processing graph composition and provenance.

Acceptance: exact reconstruction only where hypotheses justify it,
window/boundary/index conventions, complex phase and signed correlation,
constant/impulse/sinusoid/gapped inputs, null directions/noise
amplification. Reproducible processing graph and raw-data lineage need
engineering tests as well as operator semantics.

## Method-specific work packages

For each method, use the same subtask pattern: governing laws and
geometry -> observable and instrument correction -> derivative/adjoint
-> admissible inverse objective, recoverable quantities and ambiguity
-> appropriate discrete operator and convergence -> independent
analytical/synthetic/invalid/noisy cases. A restricted conditional L2
group may be useful at any step, but does not finish the whole family.

### GEO-13 — DC resistivity, layered and multidimensional ERT

Parents: `electrical.dc-layers`, `electrical.ert2`,
`electrical.ert3`, `electrical.dc-anis`.

Needs GEO-01, GEO-06, GEO-07, GEO-08, GEO-10, GEO-11 and GEO-04 as relevant.
Read DC/Survey, Layered, LayeredDCTransfer, AnisotropicFlux and GraphDirichlet.

First slices: derive spectral transfer from matching potential and
normal current (actual thickness/wavenumber dependence), Hankel/surface
kernel from its transform and source conditions, recover homogeneous
Wenner/general four-electrode limits. Formulate 2D/2.5D/3D irregular/
borehole/topographic boundary-value and observation operators, with
anisotropic admissibility and gauge. Prove reciprocity, flux and
sensitivities; inverse uniqueness or layered equivalence/witnesses.

Acceptance: correctly signed geometric conventions, coincident or
invalid electrode geometry, positive finite resistivity/conductivity,
zero current/signal and normalization, nonidentifiable layered and
irregular synthetic surveys. Finite network uniqueness is not a full
continuum ERT guarantee.

### GEO-14 — IP, self-potential and electrical monitoring

Parents: `electrical.ip-time`, `electrical.ip-spec`, `electrical.sp`,
`electrical.dc-special`, `electrical.dc-tl`.

Needs GEO-13, GEO-07, GEO-12, GEO-04. Read DebyeResponse, SpectralIPMixture
and LayeredDCTransfer. First slices: time-domain decay/step response and
spectral Debye correspondence; Cole-Cole complex powers and branch/
passivity constraints; electrokinetic source coupling and SP boundary
conditions; capacitive/mise-a-la-masse observation maps and time-lapse
calibration/model-change ambiguity.

Acceptance: DC/high-frequency/zero-chargeability limits, causality and
units, relaxation tradeoffs, time-zero/contact/source uncertainty,
known-source and deliberately nonidentifiable configurations.

### GEO-15 — Gravity and gradiometry

Parents: `gravity.analytic`, `gravity.density`, `gravity.gradient`,
`gravity.correct`, `gravity.continue`, `gravity.invert`.

Needs GEO-01, GEO-06, GEO-08 and GEO-04. Read Potential, VectorPotential,
PlanarGravity and Gravity. First slices: body integrals and exterior
sphere/slab correspondence, vector and tensor derivatives outside
sources, arbitrary density superposition and appropriate regularity,
correction operators and coordinate signs, continuation transfer with
stability/instability, density/shape/depth/cavity inverse null directions.

Acceptance: analytical geometry and point limits, physical excess mass
sign, gradient symmetry/trace under qualified source conditions,
singular geometry, and distinct distributions with equivalent data.
Separate measurement/terrain/drift corrections from actual field law.

### GEO-16 — Magnetics

Parents: `magnetics.vector`, `magnetics.bodies`,
`magnetics.induced`, `magnetics.hyst`, `magnetics.correct`,
`magnetics.invert`.

Needs GEO-01, GEO-06, GEO-07 and GEO-04. Read Magnetics,
VectorPotential, DipoleCoupling, Demagnetization. First slices: full
vector dipole from potential derivatives, distributed magnetization
(body/geometry integration), vector susceptibility and remanence
constitutive solutions, frequency/history dependence with explicit
assumptions, platform/diurnal/orientation corrections and TMI versus
vector observation map.

Acceptance: axial/equatorial and distant limits, vector orientation and
units, positive material energy where appropriate, saturation/history
domain, depth/moment and susceptibility/remanence equivalence.

### GEO-17 — Seismic rays, tomography and picking

Parents: `seismic.multi`, `seismic.pick`, `seismic.tomography`,
`seismic.borehole`.

Needs GEO-01, GEO-03, GEO-04, GEO-06, GEO-10. Read SeismicRays,
MultilayerRays, RayTomography and BoreholeSegments. First slices: layered/
dipping/anisotropic ray admissibility and minimum, branch envelopes and
first-arrival crossover; connection with eikonal under explicit
conditions; line/grid/irregular/crosshole/downhole geometry; likelihood
for pick uncertainty and masked observations; ray length sensitivity
and slowness inverse null directions.

Acceptance: earliest admissible arrival vs a single chosen path,
critical-angle and no-head-wave cases, finite offset, calibration and
velocity/depth ambiguity, exact synthetic picks and noise/phase errors.

### GEO-18 — Seismic elastic wave, imaging and FWI

Parents: `seismic.reflection`, `seismic.imaging`, `seismic.wave`,
`seismic.fwi`, `seismic.surface`, `seismic.ambient`,
`seismic.coupled`.

Needs GEO-06, GEO-07, GEO-10, GEO-11, GEO-12, GEO-17. Read
AcousticInterface, ElasticEnergy, ElasticPlaneWaves, RayleighSecular.
First slices: vector Navier/acoustic equations and interface traction,
normal/oblique reflection and mode conversion; traction-free Rayleigh
secular derivation and layered Love/Rayleigh dispersion; finite
source/receiver wave propagation with attenuation; waveform objective,
adjoint and source/velocity ambiguity; NMO/stacking/migration geometry,
SPAC/HVSR assumptions and coupled seismoelectric terms.

Acceptance: conservation/passivity in appropriate media, homogeneous
and zero-contrast limits, admissible nonzero surface-wave branches,
boundary/source conventions, time/depth imaging consistency and
nonconvex waveform ambiguity. A scalar wave equation is not elastic FWI.

### GEO-19 — Maxwell and GPR

Parents: `em.maxwell`, `em.lossy`, `em.gpr-offset`,
`em.gpr-antenna`, `em.gpr-image`.

Needs GEO-01, GEO-06, GEO-07, GEO-10, GEO-11, GEO-12. Read EMWaves,
BackwardEM, ConductingDispersion, ComplexLayerPort, LayerReflection,
GPROffset. First slices: vector Maxwell with sources and boundary jump
conditions, material dispersion and energy; finite-offset layered ray/
wave and CMP relations; antenna source/receiver coupling plus air/direct
wave, time-zero and source uncertainty; deconvolution and migration with
explicit forward operator and sensitivities.

Acceptance: distinguish E, H and B, phasor signs, conductive/passive
limits, normal-incidence/zero-offset and homogeneous layer reduction,
unknown antenna/timing/permittivity/depth tradeoffs. Reduced plane
waves do not close arbitrary Maxwell PDE.

### GEO-20 — FDEM/Slingram, TEM, MT and other EM

Parents: `em.fdem`, `em.fdem-geometry`, `em.tem`, `em.em3`,
`em.mt`, `em.vlf`, `em.em-joint`.

Needs GEO-07, GEO-08, GEO-10, GEO-11, GEO-19 and GEO-05. Read
InductionWeights, DipoleCoupling, MTImpedance, ConductingDispersion
and ComplexLayerPort. First slices: derive low-induction weights
from specified coil/field model; height, tilt, coil orientation and
complex measurement phase; step/impulse transient and arbitrary
waveform superposition for TEM; passive layered MT recursion and
apparent resistivity/phase; controlled-source and multidimensional
airborne/borehole operators; shared conductivity/susceptibility/
permittivity ambiguity and joint sensitivity.

Acceptance: units, induction-number/geometry validity, zero-frequency/
homogeneous/zero-thickness limits, receiver coil nulls, finite time,
complex sign and passivity, inverse tradeoffs. Require a correspondence
for approximations to full EM; not just a fitted depth response.

### GEO-21 — Radiation, particles and spectra

Parents: `radiometry.chains`, `radiometry.transport`,
`radiometry.detector`, `radiometry.spectra`, `radiometry.airborne`,
`radiometry.spectral-inverse`, `radiometry.nuclear`,
`radiometry.muon`.

Needs GEO-01, GEO-02, GEO-03, GEO-04, GEO-10. Read DecayProbability,
DecayChain, EqualRateDecay, DetectorResponse, SpectralCounts,
PathAttenuation, PhotonResponseMatrix. First slices: general finite
decay chain and equilibrium conditions, positivity/population balance;
transport with scattering/source/attenuation and detection/count law;
energy calibration, efficiency, dead time and resolution; spectral
unmixing and identifiability; airborne geometry/attenuation/radon;
explicit neutron/gamma-gamma/activation/muon energy-loss and response
models under documented physical domains.

Acceptance: counts versus expectation, independent counting/thinning
where applicable, zero efficiency/live time, saturation, equal rates,
abundance/activity/equilibrium conditions and nonunique spectrum/density.
Do not equate ideal attenuation or an instrument matrix with complete
particle transport.

### GEO-22 — NMR, hydrology, tracer, thermal and geomechanics

Parents: `other.nmr`, `other.nmr-inv`, `other.hydro`,
`other.tracer`, `other.thermal`, `other.freeze`,
`other.geotech`, `other.slope`.

Needs GEO-06, GEO-07, GEO-10, GEO-11, GEO-03, GEO-04. Read Relaxation,
BlochRotation, RelaxationSpectrum, RadialDarcy, FiniteMixing,
ThermalHarmonic and ElasticEnergy. First slices: full vector Bloch with
T1/T2 and excitation, response/coil sensitivity and relaxation inverse;
flow/transient Richards under stated constitutive law, tracer advection/
diffusion/reaction; heat equation and freeze/phase change laws; stress/
strain, poroelastic coupling, consolidation and slope/fracture
admissibility and stability.

Acceptance: conservation/energy/positivity, constitutive domains,
boundary and initial data, rate-identifiability and amplitude/calibration
tradeoff, homogeneous and stationary limits, valid/invalid time steps,
coupled-state observation ambiguity.

### GEO-23 — Borehole, geodesy, acoustics and remote sensing

Parents: `other.borehole`, `other.geodesy`, `other.acoustic`,
`other.remote`.

Needs GEO-01, GEO-02, GEO-03, GEO-06, GEO-07 and relevant wave methods.
Read BoreholeSegments, GeodeticBaseline, AcousticInterface and
ObservationComposition. First slices: logging response along real
trajectories and fluid/formation unknowns; coordinate/geodetic/line-of-sight
and phase-wrap geometry; acoustics/sonar source, travel and attenuation;
optical/hyperspectral/microwave observation/reflectance model with sensor
response and physically meaningful mixtures.

Acceptance: correct frame, baseline, units, viewing geometry, sample/
mask linkage, common-translation/time/phase ambiguity, calibration,
limited footprint and inverse recoverability, with explicit environmental
assumptions.

## Axiom-family integration, validation and delivery

### GEO-24 — Mathematical contracts for spatial and Bayesian inference

Parents: `bayes.ad`, `bayes.infer`, `bayes.posterior`, `bayes.gp`,
`bayes.random`, `bayes.filter`, `bayes.transdim`, `bayes.hier`,
`bayes.uq`, `bayes.surrogate`.

Needs GEO-03, GEO-04, GEO-05, GEO-09, GEO-11, relevant forward models.
Read SpatialPrediction, ConditionalMoments, FiniteStateFilter,
ModelEvidence and DirectionalCalculus. First slices: derivative and
adjoint interface at the actual objective; prior/likelihood/posterior
normalization and constrained transform/Jacobian; conditional Gaussian
and PSD kernels/kriging, stochastic field/filtering/transition contracts;
finite or variable-dimensional model weights; hierarchical calibration
and model discrepancy, predictive uncertainty and surrogate error
composition.

Acceptance: explicitly pinned actual provider capabilities and parameter
order, transform/Jacobian, noise model and domain; local mathematical
specification separate from provider implementation and sampling
correctness. Do not assert AxiomAD/AxiomInfer/AxiomGP interoperability
until checked against actual APIs/proofs. Unidentifiable and improper
posterior cases, prior sensitivity and predictive calibration are required.

### GEO-25 — GeoInverseDB and scientific validation (cross-cutting)

Parents: `validation.analytic`, `validation.textbook`,
`validation.nonid`, `validation.noise`, `validation.field`,
`validation.cross`, `validation.sbc`, `validation.perf`,
`validation.audit`.

Start independent cases and gate integrity now; mature field/cross-solver/
performance/coverage validation as corresponding references and native
implementations exist. Use `docs/research/problem_sources.md` and
the existing fixture schema. For each applicable method include at least
an ideal known solution, a distinct-model ambiguity witness, a domain/
boundary case and noise/missing/calibration cases as appropriate.
Document original independent derivation, versioned data/units, exact
parameters, tolerances, licenses, seeds/environment and ground truth
quality. No copied textbook collections or unlicensed field datasets.

Acceptance: independent verification and reproducible benchmark reports,
actual trusted audit receipts and source provenance; simulation-based
calibration and performance measures when the algorithms exist. Test
empirical claims separately; don't mark validation tasks L2 merely
because the associated mathematical proof passed.

### GEO-26 — Native and public APIs (after L2, then applicable L3)

Parents: `native.rust`, `native.refinement`, `native.float`,
`native.parallel`, `native.sparse`, `native.gpu`, `native.io`,
`native.python`, `native.interop`, `native.packaging`.

Needs reviewed applicable L2 and executable L3 references before native
refinement claims. Establish one narrow reference/native pair first:
typed geometry, admissibility/error results, audited numerical
correspondence and independent data/fixture tests. Extend with explicit
IEEE/error guarantees, sparse/matrix-free operations, reproducible
parallel arithmetic, streaming, then GPU where benchmarks justify it.
Add versioned provider/IO interfaces and thin Python bindings, packaging,
platform tests and examples. See [product definition](../PRODUCT.md).

Acceptance: reference/native numerical semantics, tested APIs and
failure handling, independent performance evidence and appropriately
scoped L4 gates. No L4 promotion through old L2/L3 automation. Do not
start this package merely because a pilot exact reference exists.

### GEO-27 — AxiomGeo Studio (after stable computational APIs)

Parents: `studio.signals`, `studio.maps`, `studio.sections`,
`studio.uncert`, `studio.live`, `studio.design`,
`studio.webgpu`, `studio.export`.

Needs GEO-26 public interface contracts and relevant method evidence.
Build incrementally: linked survey/data/model views; signals and spectra,
maps/profiles/topography, 2D/3D/borehole sections; uncertainty, residuals,
resolution and sensitivity; live inversion/model editing and survey
design; offline or GPU exploration where feasible; reproducible reports.

Acceptance: validate real data/axis/unit linkage, selections, masks,
model-to-observation correspondence, interaction and numerical backend
behavior, performance and reproducible exports. UI tests and usability
evidence are not Lean proof levels.

## Queue maintenance

When adding or changing a broad catalogue target, update this mapping
and the actual roadmap rather than inventing a parallel task hierarchy.
Maintain stable GEO package IDs where practical. The current child
groups already provide substantial narrow contracts: inspect the current
ledger and manifest `outside_scope` values before creating a new group.
No packet has been marked complete by this document. Keep task claims and
handoffs local; do not edit the proof snapshot to claim progress.
