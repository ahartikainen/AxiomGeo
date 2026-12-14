import AxiomGeo.L2.Quantities

set_option autoImplicit false
noncomputable section

namespace AxiomGeo.Geometry

/-- Points and vectors are distinct; a frame is a phantom type tag. All
coordinates are canonical SI metres. -/
structure Point (frame : Type) where
  x : ℝ
  y : ℝ
  z : ℝ

structure Vector (frame : Type) where
  x : ℝ
  y : ℝ
  z : ℝ

variable {F G : Type}

def displacement (p q : Point F) : Vector F := ⟨q.x-p.x, q.y-p.y, q.z-p.z⟩
def translate (p : Point F) (v : Vector F) : Point F := ⟨p.x+v.x, p.y+v.y, p.z+v.z⟩
def dot (v w : Vector F) : ℝ := v.x*w.x + v.y*w.y + v.z*w.z
def normSq (v : Vector F) : ℝ := dot v v
def distanceSq (p q : Point F) : ℝ := normSq (displacement p q)
def distance (p q : Point F) : ℝ := Real.sqrt (distanceSq p q)

def neg (v : Vector F) : Vector F := ⟨-v.x, -v.y, -v.z⟩
def vadd (v w : Vector F) : Vector F := ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def scale (s : ℝ) (v : Vector F) : Vector F := ⟨s*v.x,s*v.y,s*v.z⟩

theorem displacement_translate (p : Point F) (v : Vector F) :
    displacement p (translate p v) = v := by
  cases p
  cases v
  simp [displacement, translate]

theorem translate_displacement (p q : Point F) : translate p (displacement p q) = q := by
  cases p
  cases q
  simp [translate, displacement]

theorem displacement_reverse (p q : Point F) :
    displacement q p = neg (displacement p q) := by
  cases p
  cases q
  simp [displacement, neg, neg_sub]

theorem displacement_chain (p q r : Point F) :
    displacement p r = vadd (displacement p q) (displacement q r) := by
  cases p
  cases q
  cases r
  simp only [displacement, vadd]
  congr 1 <;> ring

theorem dot_comm (v w : Vector F) : dot v w = dot w v := by
  unfold dot
  ring

theorem dot_add (v w u : Vector F) : dot (vadd v w) u = dot v u + dot w u := by
  simp only [vadd, dot]
  ring

theorem dot_scale (s : ℝ) (v w : Vector F) : dot (scale s v) w = s * dot v w := by
  simp only [scale, dot]
  ring

theorem normSq_nonnegative (v : Vector F) : 0 ≤ normSq v := by
  unfold normSq dot
  nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

theorem distanceSq_nonnegative (p q : Point F) : 0 ≤ distanceSq p q :=
  normSq_nonnegative (displacement p q)

theorem distanceSq_comm (p q : Point F) : distanceSq p q = distanceSq q p := by
  simp only [distanceSq, normSq, dot, displacement]
  ring

theorem distance_comm (p q : Point F) : distance p q = distance q p := by
  unfold distance
  rw [distanceSq_comm]

theorem distanceSq_self (p : Point F) : distanceSq p p = 0 := by
  simp [distanceSq, normSq, dot, displacement]

theorem distance_self (p : Point F) : distance p p = 0 := by
  simp [distance, distanceSq_self]

theorem distanceSq_eq_zero (p q : Point F) (h : distanceSq p q = 0) : p = q := by
  have hsum : (q.x-p.x)*(q.x-p.x) + (q.y-p.y)*(q.y-p.y) +
      (q.z-p.z)*(q.z-p.z) = 0 := h
  have hx0 : (q.x-p.x)*(q.x-p.x) = 0 := by
    nlinarith [sq_nonneg (q.x-p.x), sq_nonneg (q.y-p.y), sq_nonneg (q.z-p.z)]
  have hy0 : (q.y-p.y)*(q.y-p.y) = 0 := by
    nlinarith [sq_nonneg (q.x-p.x), sq_nonneg (q.y-p.y), sq_nonneg (q.z-p.z)]
  have hz0 : (q.z-p.z)*(q.z-p.z) = 0 := by
    nlinarith [sq_nonneg (q.x-p.x), sq_nonneg (q.y-p.y), sq_nonneg (q.z-p.z)]
  have hx : q.x = p.x := sub_eq_zero.mp ((mul_eq_zero.mp hx0).elim id id)
  have hy : q.y = p.y := sub_eq_zero.mp ((mul_eq_zero.mp hy0).elim id id)
  have hz : q.z = p.z := sub_eq_zero.mp ((mul_eq_zero.mp hz0).elim id id)
  cases p
  cases q
  simp_all

theorem distance_positive (p q : Point F) (h : p ≠ q) : 0 < distance p q := by
  have hn : distanceSq p q ≠ 0 := fun hz => h (distanceSq_eq_zero p q hz)
  exact Real.sqrt_pos.2 (lt_of_le_of_ne (distanceSq_nonnegative p q) (Ne.symm hn))

theorem distanceSq_translate (p q : Point F) (v : Vector F) :
    distanceSq (translate p v) (translate q v) = distanceSq p q := by
  simp only [distanceSq, normSq, dot, displacement, translate]
  ring

/-- A tensor is a matrix of components in a single frame, not a scalar or a
point. The explicit product is useful for later constitutive laws. -/
structure Tensor (frame : Type) where
  entry : Fin 3 → Fin 3 → ℝ

def applyTensor (t : Tensor F) (v : Vector F) : Vector F :=
  ⟨t.entry 0 0*v.x+t.entry 0 1*v.y+t.entry 0 2*v.z,
   t.entry 1 0*v.x+t.entry 1 1*v.y+t.entry 1 2*v.z,
   t.entry 2 0*v.x+t.entry 2 1*v.y+t.entry 2 2*v.z⟩

def transpose (t : Tensor F) : Tensor F := ⟨fun i j => t.entry j i⟩

theorem transpose_transpose (t : Tensor F) : transpose (transpose t) = t := by
  cases t
  rfl

theorem tensor_adjoint (t : Tensor F) (v w : Vector F) :
    dot (applyTensor t v) w = dot v (applyTensor (transpose t) w) := by
  simp only [applyTensor, dot, transpose]
  ring

/-- A certified rigid frame map. The isometry and inverse hypotheses are
explicit obligations of a provider, not assertions about arbitrary matrices. -/
structure FrameMap (source target : Type) where
  forward : Point source → Point target
  backward : Point target → Point source
  leftInv : Function.LeftInverse backward forward
  rightInv : Function.RightInverse backward forward
  preservesSq : ∀ p q, distanceSq (forward p) (forward q) = distanceSq p q

theorem frame_roundtrip (t : FrameMap F G) (p : Point F) : t.backward (t.forward p) = p :=
  t.leftInv p

theorem frame_injective (t : FrameMap F G) : Function.Injective t.forward := t.leftInv.injective

theorem frame_distance (t : FrameMap F G) (p q : Point F) :
    distance (t.forward p) (t.forward q) = distance p q := by
  unfold distance
  rw [t.preservesSq]

def translation (v : Vector F) : FrameMap F F where
  forward := fun p => translate p v
  backward := fun p => translate p (neg v)
  leftInv := by
    intro p
    cases p
    cases v
    simp [translate, neg]
  rightInv := by
    intro p
    cases p
    cases v
    simp [translate, neg]
  preservesSq := fun p q => distanceSq_translate p q v

/-- Compose two checked maps without weakening the inverse or metric obligations. -/
def compose {H : Type} (a : FrameMap F G) (b : FrameMap G H) : FrameMap F H where
  forward := fun p => b.forward (a.forward p)
  backward := fun p => a.backward (b.backward p)
  leftInv := by
    intro p
    change a.backward (b.backward (b.forward (a.forward p))) = p
    rw [b.leftInv, a.leftInv]
  rightInv := by
    intro p
    change b.forward (a.forward (a.backward (b.backward p))) = p
    rw [a.rightInv, b.rightInv]
  preservesSq := by
    intro p q
    change distanceSq (b.forward (a.forward p)) (b.forward (a.forward q)) = distanceSq p q
    rw [b.preservesSq, a.preservesSq]

theorem compose_forward {H : Type} (a : FrameMap F G) (b : FrameMap G H) (p : Point F) :
    (compose a b).forward p = b.forward (a.forward p) := rfl

/-- A concrete checked right-handed quarter turn about the local z axis. -/
def quarterTurn (p : Point F) : Point G := ⟨-p.y,p.x,p.z⟩
def inverseQuarterTurn (p : Point G) : Point F := ⟨p.y,-p.x,p.z⟩

theorem quarter_turn_inverse (p : Point F) :
    inverseQuarterTurn (G := G) (quarterTurn p) = p := by
  cases p
  simp [quarterTurn, inverseQuarterTurn]

theorem quarter_turn_right_inverse (p : Point G) :
    quarterTurn (F := F) (inverseQuarterTurn p) = p := by
  cases p
  simp [quarterTurn, inverseQuarterTurn]

theorem quarter_turn_distanceSq (p q : Point F) :
    distanceSq (quarterTurn (G := G) p) (quarterTurn q) = distanceSq p q := by
  simp only [distanceSq, normSq, dot, displacement, quarterTurn]
  ring

def quarterTurnFrame (F G : Type) : FrameMap F G where
  forward := quarterTurn
  backward := inverseQuarterTurn
  leftInv := quarter_turn_inverse
  rightInv := quarter_turn_right_inverse
  preservesSq := quarter_turn_distanceSq

end AxiomGeo.Geometry
