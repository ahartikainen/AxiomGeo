import AxiomGeo.Physics.LayeredFlux
import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ContinuumFlux

/-- One-dimensional steady, source-free conduction with a spatially varying
conductivity. R is a supplied differentiable resistance primitive, with
R' = 1/k. The positive gradient flux convention is used; outward physical
heat flux has the opposite sign. No existence of R is assumed implicitly. -/
def potential (R : ℝ → ℝ) (a q : ℝ) (x : ℝ) : ℝ := a+q*R x

def flux (k u : ℝ → ℝ) (x : ℝ) : ℝ := k x*deriv u x

theorem potential_derivative (R : ℝ → ℝ) (a q x d : ℝ) (hR : HasDerivAt R d x) :
    HasDerivAt (potential R a q) (q*d) x := by
  exact (hR.const_mul q).const_add a

theorem constitutive_flux (k R : ℝ → ℝ) (a q x : ℝ)
    (hk : k x ≠ 0) (hR : HasDerivAt R (1/k x) x) : flux k (potential R a q) x=q := by
  unfold flux
  rw [(potential_derivative R a q x _ hR).deriv]
  field_simp [hk] <;> ring

theorem source_free (k R : ℝ → ℝ) (a q : ℝ) (hk : ∀ x, k x ≠ 0)
    (hR : ∀ x, HasDerivAt R (1/k x) x) (x : ℝ) : HasDerivAt (flux k (potential R a q)) 0 x := by
  have he : flux k (potential R a q) = fun _ => q := by
    funext y
    exact constitutive_flux k R a q y (hk y) (hR y)
  rw [he]
  exact hasDerivAt_const x q

/-- Prescribed-flux uniqueness up to an additive constant on the real line. -/
theorem prescribed_flux_unique (k u v : ℝ → ℝ) (hk : ∀ x, k x ≠ 0)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hflux : ∀ x, flux k u x=flux k v x) (a b : ℝ) : u b-v b=u a-v a := by
  let d : ℝ → ℝ := fun x => u x-v x
  have hd (x : ℝ) : HasDerivAt d 0 x := by
    have he : deriv u x=deriv v x := mul_left_cancel₀ (hk x) (hflux x)
    have h := (hu x).hasDerivAt.sub (hv x).hasDerivAt
    rw [he,sub_self] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) b a

def boundaryFlux (R : ℝ → ℝ) (a b ua ub : ℝ) : ℝ := (ub-ua)/(R b-R a)

def boundarySolution (R : ℝ → ℝ) (a b ua ub : ℝ) (x : ℝ) : ℝ :=
  ua+boundaryFlux R a b ua ub*(R x-R a)

theorem left_boundary (R : ℝ → ℝ) (a b ua ub : ℝ) : boundarySolution R a b ua ub a=ua := by
  simp [boundarySolution]

theorem right_boundary (R : ℝ → ℝ) (a b ua ub : ℝ) (h : R b-R a ≠ 0) :
    boundarySolution R a b ua ub b=ub := by
  unfold boundarySolution boundaryFlux
  rw [div_mul_cancel₀ _ h]
  ring

theorem boundary_solution_flux (k R : ℝ → ℝ) (a b ua ub x : ℝ)
    (hk : k x ≠ 0) (hR : HasDerivAt R (1/k x) x) :
    flux k (boundarySolution R a b ua ub) x=boundaryFlux R a b ua ub := by
  let q := boundaryFlux R a b ua ub
  have he : boundarySolution R a b ua ub=potential R (ua-q*R a) q := by
    funext y; change ua+q*(R y-R a)=ua-q*R a+q*R y; ring
  rw [he]
  exact constitutive_flux k R _ _ x hk hR

theorem boundary_flux_unique (R : ℝ → ℝ) (a b ua ub q : ℝ) (h : R b-R a ≠ 0)
    (he : ua+q*(R b-R a)=ub) : q=boundaryFlux R a b ua ub := by
  unfold boundaryFlux
  apply (eq_div_iff h).2
  linarith only [he]

/-- With constant flux, every differentiable solution with the prescribed
left/right values equals the constructed solution. This is a reduced ODE
boundary-value problem, not an unrestricted multidimensional PDE theorem. -/
theorem boundary_value_unique (k R u : ℝ → ℝ) (a b ua ub q : ℝ)
    (hk : ∀ x, k x ≠ 0) (hR : ∀ x, HasDerivAt R (1/k x) x)
    (hu : Differentiable ℝ u) (hf : ∀ x, flux k u x=q)
    (ha : u a=ua) (hb : u b=ub) (hn : R b-R a ≠ 0) :
    u=boundarySolution R a b ua ub := by
  let v := potential R (ua-q*R a) q
  have hv : Differentiable ℝ v := fun x => (potential_derivative R _ _ x _ (hR x)).differentiableAt
  have hflux : ∀ x, flux k u x=flux k v x := by
    intro x; rw [hf x]; exact (constitutive_flux k R _ _ x (hk x) (hR x)).symm
  have hva : v a=ua := by change ua-q*R a+q*R a=ua; ring
  have eqv (x : ℝ) : u x=v x := by
    have he := prescribed_flux_unique k u v hk hu hv hflux a x
    rw [ha,hva,sub_self] at he
    exact sub_eq_zero.mp he
  have hq : q=boundaryFlux R a b ua ub := by
    apply boundary_flux_unique R a b ua ub q hn
    have he := eqv b
    rw [hb] at he
    change ub=ua-q*R a+q*R b at he
    linarith only [he]
  funext x
  rw [eqv x]
  change ua-q*R a+q*R x=ua+boundaryFlux R a b ua ub*(R x-R a)
  rw [← hq]; ring

end AxiomGeo.ContinuumFlux
