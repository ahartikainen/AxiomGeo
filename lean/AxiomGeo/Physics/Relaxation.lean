import AxiomGeo.Physics.DecayProbability

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Relaxation

/-- Longitudinal Bloch relaxation with a constant equilibrium and no applied
RF drive. Rate is inverse T1; the transverse no-precession amplitude uses
Radiometrics.decay with inverse T2. -/
def longitudinal (equilibrium initial rate t : ℝ) : ℝ :=
  equilibrium+Radiometrics.decay (initial-equilibrium) rate t

theorem longitudinal_initial (equilibrium initial rate : ℝ) : longitudinal equilibrium initial rate 0 = initial := by
  unfold longitudinal
  rw [Radiometrics.decay_at_zero]
  ring

theorem longitudinal_derivative (equilibrium initial rate t : ℝ) :
    HasDerivAt (longitudinal equilibrium initial rate)
      (rate*(equilibrium-longitudinal equilibrium initial rate t)) t := by
  have h := (DecayProbability.decay_derivative (initial-equilibrium) rate t).const_add equilibrium
  have he : -rate*Radiometrics.decay (initial-equilibrium) rate t =
      rate*(equilibrium-longitudinal equilibrium initial rate t) := by unfold longitudinal; ring
  rw [← he]
  exact h

theorem longitudinal_unique (f : ℝ → ℝ) (equilibrium initial rate : ℝ)
    (h0 : f 0 = initial) (hf : ∀ t, HasDerivAt f (rate*(equilibrium-f t)) t) :
    f = longitudinal equilibrium initial rate := by
  let g : ℝ → ℝ := fun t => f t-equilibrium
  have hg (t : ℝ) : HasDerivAt g (-rate*g t) t := by
    have h := (hf t).sub_const equilibrium
    have he : rate*(equilibrium-f t) = -rate*g t := by dsimp [g]; ring
    rw [← he]
    exact h
  have hg0 : g 0 = initial-equilibrium := by dsimp [g]; rw [h0]
  have h := DecayProbability.decay_solution_unique g (initial-equilibrium) rate hg0 hg
  funext t
  have ht := congrFun h t
  change f t-equilibrium = Radiometrics.decay (initial-equilibrium) rate t at ht
  unfold longitudinal
  linarith

theorem longitudinal_equilibrium (equilibrium rate t : ℝ) : longitudinal equilibrium equilibrium rate t = equilibrium := by
  simp [longitudinal, Radiometrics.decay]

theorem longitudinal_semigroup (equilibrium initial rate t s : ℝ) :
    longitudinal equilibrium (longitudinal equilibrium initial rate t) rate s =
      longitudinal equilibrium initial rate (t+s) := by
  unfold longitudinal
  have he : equilibrium+Radiometrics.decay (initial-equilibrium) rate t-equilibrium =
      Radiometrics.decay (initial-equilibrium) rate t := by ring
  rw [he,Radiometrics.decay_composition]

/-- Ideal inversion-recovery with exact inversion, positive T1 and no
instrument dead time. The zero crossing occurs at T1 log 2. -/
theorem inversion_recovery_null (equilibrium rate : ℝ) (hr : rate ≠ 0) :
    longitudinal equilibrium (-equilibrium) rate (Real.log 2/rate) = 0 := by
  unfold longitudinal Radiometrics.decay
  have h : rate*(Real.log 2/rate) = Real.log 2 := by field_simp [hr]
  rw [h,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

end AxiomGeo.Relaxation
