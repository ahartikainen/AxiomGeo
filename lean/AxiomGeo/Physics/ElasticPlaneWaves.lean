import AxiomGeo.L2.DirectionalCalculus
import AxiomGeo.Physics.ElasticEnergy

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.ElasticPlaneWaves

/-- Homogeneous one-dimensional isotropic elastic plane waves in the
reduced displacement equation rho*u_tt=M*u_zz. M is the longitudinal
or shear modulus. Full vector stress divergence and traction boundary
conditions are outside this model. -/
def longitudinalModulus (K G : ℝ) : ℝ := K+4*G/3

def shearSpeed (rho G : ℝ) : ℝ := Real.sqrt (G/rho)
def longitudinalSpeed (rho K G : ℝ) : ℝ := Real.sqrt (longitudinalModulus K G/rho)

theorem longitudinal_positive (K G : ℝ) (hK : 0<K) (hG : 0<G) : 0<longitudinalModulus K G := by unfold longitudinalModulus; linarith

theorem shear_speed_square (rho G : ℝ) (hr : 0<rho) (hG : 0<G) : (shearSpeed rho G)^2=G/rho :=
  Real.sq_sqrt (div_nonneg hG.le hr.le)

theorem longitudinal_speed_square (rho K G : ℝ) (hr : 0<rho) (hK : 0<K) (hG : 0<G) :
    (longitudinalSpeed rho K G)^2=longitudinalModulus K G/rho :=
  Real.sq_sqrt (div_nonneg (longitudinal_positive K G hK hG).le hr.le)

theorem recover_moduli (rho K G : ℝ) (hr : 0<rho) (hK : 0<K) (hG : 0<G) :
    rho*(shearSpeed rho G)^2=G ∧ rho*((longitudinalSpeed rho K G)^2-4*(shearSpeed rho G)^2/3)=K := by
  rw [shear_speed_square rho G hr hG,longitudinal_speed_square rho K G hr hK hG]
  have hs : rho*(G/rho)=G := by rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hr)]
  have hp : rho*(longitudinalModulus K G/rho)=longitudinalModulus K G := by rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hr)]
  constructor
  · exact hs
  · unfold longitudinalModulus at hp ⊢
    nlinarith only [hs,hp]

def wave (F : ℝ→ℝ) (v z t : ℝ) : ℝ := F (z-v*t)

theorem space_derivative (F : ℝ→ℝ) (v z t d : ℝ) (h : HasDerivAt F d (z-v*t)) :
    HasDerivAt (fun s : ℝ => wave F v s t) d z := by
  have hlin : HasDerivAt (fun s : ℝ => s-v*t) 1 z := (hasDerivAt_id' z).sub_const (v*t)
  have hh : HasDerivAt (F ∘ fun s : ℝ => s-v*t) (d*1) z := h.comp z hlin
  rw [mul_one] at hh
  exact hh

theorem time_derivative (F : ℝ→ℝ) (v z t d : ℝ) (h : HasDerivAt F d (z-v*t)) :
    HasDerivAt (wave F v z) (-v*d) t := by
  have hlin : HasDerivAt (fun s : ℝ => z-v*s) (-v) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul v).const_sub z
  have hh : HasDerivAt (F ∘ fun s : ℝ => z-v*s) (d*(-v)) t := h.comp t hlin
  have he : -v*d=d*(-v) := by ring
  rw [he]; exact hh

theorem second_time (F G : ℝ→ℝ) (v z t d : ℝ) (h : HasDerivAt G d (z-v*t))
    (hF : ∀ s, HasDerivAt F (G s) s) :
    HasDerivAt (fun s => deriv (wave F v z) s) (v^2*d) t := by
  have hf : (fun s => deriv (wave F v z) s)=(fun s => -v*wave G v z s) := by
    funext s
    exact (time_derivative F v z s (G (z-v*s)) (hF _)).deriv
  rw [hf]
  have hh := (time_derivative G v z t d h).const_mul (-v)
  convert hh using 1 <;> first | rfl | ring

theorem second_space (F G : ℝ→ℝ) (v z t d : ℝ) (h : HasDerivAt G d (z-v*t))
    (hF : ∀ s, HasDerivAt F (G s) s) :
    HasDerivAt (fun s => deriv (fun q => wave F v q t) s) d z := by
  have hf : (fun s => deriv (fun q => wave F v q t) s)=(fun s => wave G v s t) := by
    funext s
    exact (space_derivative F v s t (G (s-v*t)) (hF _)).deriv
  rw [hf]; exact space_derivative G v z t d h

theorem wave_equation (F G : ℝ→ℝ) (rho M v z t d : ℝ) (h : HasDerivAt G d (z-v*t))
    (hF : ∀ s, HasDerivAt F (G s) s) (hM : rho*v^2=M) :
    rho*deriv (fun s => deriv (wave F v z) s) t=M*deriv (fun s => deriv (fun q => wave F v q t) s) z := by
  rw [(second_time F G v z t d h hF).deriv,(second_space F G v z t d h hF).deriv,← mul_assoc,hM]

end AxiomGeo.ElasticPlaneWaves
