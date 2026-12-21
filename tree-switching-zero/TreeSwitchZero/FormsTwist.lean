module

public import TreeSwitchZero.Twisted
public import TreeSwitchZero.PrimitiveSquare
public import TreeSwitchZero.PrimitiveDenominator

@[expose] public section


/-! Wu–Yang §3, in the logarithmic coordinates of the projective chart.
The index map e omits the reference coordinate. In the top three degrees
we need only scalars, vectors and antisymmetrized tables. -/

namespace TreeSwitchZero.Residue.Forms
open Finset Primitive Primitive.Poly
noncomputable section
variable {V J ι : Type} [DecidableEq V] [Fintype J]

abbrev Vec (J V : Type) := J → RatFun V
abbrev Table (J V : Type) := J → Vec J V

def dot (w : Vec J V) : Vec J V →+ RatFun V where
  toFun u := ∑ i, w i * u i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, sum_add_distrib]

def div (e : J → V) : Vec J V →+ RatFun V where
  toFun u := ∑ i, logDeriv (e i) (u i)
  map_zero' := by simp
  map_add' := by intros; simp [log_add, sum_add_distrib]

def boundary (d : Vec J V →+ RatFun V) : Table J V →+ Vec J V where
  toFun B i := d (fun j => B i j - B j i)
  map_zero' := by ext; simp; exact map_zero d
  map_add' := by
    intro A B
    funext i
    change d (fun j => A i j + B i j - (A j i + B j i)) =
      d (fun j => A i j - A j i) + d (fun j => B i j - B j i)
    rw [← map_add]
    congr 1
    funext j
    simp only [Pi.add_apply]
    abel

omit [DecidableEq V] in
lemma square (f : J → RatFun V →+ RatFun V) (d : Vec J V →+ RatFun V)
    (hd : ∀ u, d u = ∑ i, f i (u i))
    (comm : ∀ i j z, f i (f j z) = f j (f i z)) (B : Table J V) :
    d (boundary d B) = 0 := by
  change d (fun i => d (fun j => B i j - B j i)) = 0
  simp only [hd, map_sum]
  apply alternating_sum
  · intro i
    simp
  · intro i j
    rw [comm, ← map_add, ← map_add, sub_add_sub_cancel, sub_self, map_zero, map_zero]

lemma dd (e : J → V) (B : Table J V) : div e (boundary (div e) B) = 0 :=
  square (fun i => deriv (e i)) _ (fun _ => rfl) (fun _ _ _ => log_comm _ _ _) B

omit [DecidableEq V] in
lemma ww (w : Vec J V) (B : Table J V) : dot w (boundary (dot w) B) = 0 :=
  square (fun i => AddMonoidHom.mulLeft (w i)) _ (fun _ => rfl)
    (fun _ _ _ => mul_left_comm _ _ _) B

omit [DecidableEq V] [Fintype J] in
lemma expand_square (d t : Vec J V →+ RatFun V) (B : Table J V)
    (hd : d (boundary d B) = 0) (ht : t (boundary t B) = 0)
    (h : (d+t) (boundary (d+t) B) = 0) :
    d (boundary t B) + t (boundary d B) = 0 := by
  have he : boundary (d+t) B = boundary d B + boundary t B := rfl
  rw [he, AddMonoidHom.add_apply, map_add, map_add, hd, ht, zero_add, add_zero] at h
  exact h

lemma dw (e : J → V) (w : Vector V) (hw : Closed w) (B : Table J V) :
    div e (boundary (dot (w ∘ e)) B) + dot (w ∘ e) (boundary (div e) B) = 0 := by
  apply expand_square _ _ _ (dd _ B) (ww _ B)
  apply square (fun i => op w (e i)) _ _ (fun i j z => op_comm hw _ _ z) B
  intro u
  change (∑ i, logDeriv (e i) (u i)) + (∑ i, w (e i) * u i) =
    ∑ i, (logDeriv (e i) (u i) + w (e i) * u i)
  rw [sum_add_distrib]

omit [DecidableEq V] in
lemma anti (w u : Vec J V) (B : Table J V) :
    dot w (boundary (dot u) B) + dot u (boundary (dot w) B) = 0 := by
  apply expand_square _ _ _ (ww _ B) (ww _ B)
  have he : dot w + dot u = dot (w+u) := by
    ext v
    simp [dot, add_mul, sum_add_distrib]
  rw [he]
  exact ww _ B

variable (e : J → V) (s : Finset ι) (w : ι → Vector V)

def lower := twisted s (boundary (div e)) (fun a => boundary (dot (w a ∘ e)))
def upper := twisted s (div e) (fun a => dot (w a ∘ e))

theorem complex (hw : ∀ a, Closed (w a)) (x : Poly ι (Table J V)) :
    (upper e s w).D ((lower e s w).D x) = 0 :=
  twisted_square s _ _ _ _ (dd e) (fun a => dw e (w a) (hw a))
    (fun _ => ww _) (fun _ _ => anti _ _) x

def scalar (r : ℝ) : RatFun V := inc (MvPolynomial.C r)
lemma log_scalar (i : V) (r : ℝ) : logDeriv i (scalar r) = 0 := by
  rw [scalar, log_inc, MvPolynomial.C_apply, D_mono]
  simp

omit [DecidableEq V] in
lemma real_smul (r : ℝ) (x : RatFun V) : r • x = scalar r * x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ (Pol V) (RatFun V)]
  rfl

lemma div_smul (r : ℝ) (x : Vec J V) :
    div e (r • x) = r • div e x := by
  simp only [div, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, real_smul]
  simp [mul_sum, log_product, log_scalar]

omit [DecidableEq V] in
lemma dot_smul (u : Vec J V) (r : ℝ) (x : Vec J V) :
    dot u (r • x) = r • dot u x := by
  simp only [dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, real_smul]
  simp only [mul_sum, mul_left_comm (scalar r)]

def clear (q : Poly ι ℝ) : Denominator (upper e s w) :=
  denominator q s _ _ (div_smul e) (fun _ => dot_smul _)

theorem specialize (x : Poly ι (Vec J V)) :
    origin ((upper e s w).D x) = div e (origin x) := origin_twisted _ _ _ _

end
end TreeSwitchZero.Residue.Forms
