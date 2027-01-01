module
public import ExtentGap.Dual
public import ExtentGap.Moments
public import ExtentGap.Flat
public import Mathlib.Algebra.Field.ZMod

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n k : ℕ}

abbrev BinarySpace (n : ℕ) := Fin n → ZMod 2

def vec (x : Bits n) : BinarySpace n := fun i => if x i then 1 else 0
def bits (x : BinarySpace n) : Bits n := fun i => decide (x i = 1)

theorem two_values : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

@[simp] theorem vec_bits (x : BinarySpace n) : vec (bits x) = x := by
  funext i
  rcases two_values (x i) with h|h <;> simp [bits,vec,h]

@[simp] theorem bits_vec (x : Bits n) : bits (vec x) = x := by
  funext i
  cases h : x i <;> simp [bits,vec,h]

theorem vec_inj : Function.Injective (vec (n := n)) :=
  Function.LeftInverse.injective bits_vec

@[simp] theorem vec_add (x y : Bits n) : vec (add x y) = vec x + vec y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [add,vec,hx,hy,show (1:ZMod 2)+1=0 by decide]

@[simp] theorem bits_add (x y : BinarySpace n) : bits (x+y) = add (bits x) (bits y) := by
  apply vec_inj
  simp

theorem cancel_two (x : BinarySpace n) : x+x = 0 := by
  funext i
  rcases two_values (x i) with h|h <;> simp [h,show (1:ZMod 2)+1=0 by decide]

def AffineMap (L : Bits k → Bits n) :=
  ∀ x y z, L (add (add x y) z) = add (add (L x) (L y)) (L z)

def linearPart {L : Bits k → Bits n} (h : AffineMap L) :
    BinarySpace k →ₗ[ZMod 2] BinarySpace n where
  toFun x := vec (L (bits x)) + vec (L (bits 0))
  map_add' x y := by
    have he : add (add (bits x) (bits 0)) (bits y) = bits (x+y) := by
      rw [← bits_add, ← bits_add, add_zero]
    rw [← he, h, vec_add, vec_add, add_assoc]
  map_smul' a x := by
    rcases two_values a with rfl|rfl
    · simp [cancel_two]
    · simp

theorem affine_inverse {L : Bits k → Bits n} (h : Affine add L) :
    ∃ R : Bits n → Bits k, AffineMap R ∧ Function.LeftInverse R L := by
  let F := linearPart (L := L) h.2
  have hi : Function.Injective F := by
    intro x y he
    change vec (L (bits x)) + vec (L (bits 0)) = vec (L (bits y)) + vec (L (bits 0)) at he
    simpa using congrArg vec (h.1 _ _ (vec_inj (add_right_cancel he)))
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let c := vec (L (bits 0))
  refine ⟨fun y => bits (G (vec y + c)), ?_, ?_⟩
  · intro x y z
    apply vec_inj
    simp only [vec_bits, vec_add, map_add]
    have hc := cancel_two (G c)
    rw [show G (vec x) + G c + (G (vec y) + G c) =
        G (vec x) + G (vec y) + (G c + G c) by ac_rfl, hc, add_zero, add_assoc]
  · intro x
    have hx : G (F (vec x)) = vec x := DFunLike.congr_fun hG (vec x)
    change G (vec (L (bits (vec x))) + c) = vec x at hx
    simp only [bits_vec] at hx
    simp [hx]

theorem diff_comp_affine {L : Bits k → Bits n} (h : AffineMap L)
    (a : Bits k) (f : Bits n → Bool) :
    diff a (f ∘ L) = diff (add (L (bits 0)) (L a)) f ∘ L := by
  funext x
  have he : add (add x (bits 0)) a = add x a := by
    apply vec_inj
    simp
  have hh := h x (bits 0) a
  rw [he, xor_assoc] at hh
  simp [diff,hh]

theorem cubic_comp {L : Bits k → Bits n} (h : AffineMap L)
    {f : Bits n → Bool} (hf : Cubic f) : Cubic (f ∘ L) := by
  intro a b c d x
  rw [diff_comp_affine h, diff_comp_affine h, diff_comp_affine h, diff_comp_affine h]
  exact hf _ _ _ _ _

theorem restrict_surj {L : Bits k → Bits n} (h : Affine add L) (g : PolynomialSample k) :
    ∃ f : PolynomialSample n, f.1 ∘ L = g.1 := by
  obtain ⟨R,hR,hi⟩ := affine_inverse h
  exact ⟨⟨g.1 ∘ R,cubic_comp hR g.2⟩,funext fun x => congrArg g.1 (hi x)⟩

theorem tuples_restrict (ι : Type) [Fintype ι] {L : Bits k → Bits n} (h : Affine add L) :
    tuples ι L = tuples ι (id : Bits k → Bits k) := by
  ext X
  simp only [tuples, mem_filter, mem_univ, true_and, Function.id_comp]
  constructor
  · intro hb g
    obtain ⟨f,hf⟩ := restrict_surj h g
    unfold character
    rw [← hf]
    exact hb f
  · intro hb f
    exact hb ⟨f.1 ∘ L, cubic_comp h.2 f.2⟩

def momentCount (k m : ℕ) := (tuples (Fin m ⊕ Fin m) (id : Bits k → Bits k)).card

theorem weighted_restriction (m : ℕ) {L : Bits k → Bits n} (h : Affine add L)
    (w : Bits k → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ∑ f : PolynomialSample n, ‖∑ x, w x * phase (f.1 (L x))‖ ^ (2*m) ≤
      (Fintype.card (PolynomialSample n) : ℝ) * momentCount k m := by
  have hh := weighted_moment m L w hw
  rw [tuples_restrict _ h] at hh
  exact hh

end ExtentGap
