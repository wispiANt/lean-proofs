module
public import ExtentGap.Overlap
public import Mathlib.Tactic.Linarith

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n : ℕ}

abbrev PolynomialSample (n : ℕ) := {f : Bits n → Bool // Cubic f}

instance sample_inhabited : Inhabited (PolynomialSample n) :=
  ⟨⟨fun _ => false, fun _ _ _ _ _ => rfl⟩⟩

def xorF (f g : Bits n → Bool) (x : Bits n) := f x ^^ g x

theorem diff_xor (a : Bits n) (f g : Bits n → Bool) :
    diff a (xorF f g) = xorF (diff a f) (diff a g) := by
  funext x
  simp [diff, xorF, Bool.xor_comm, Bool.xor_left_comm]

theorem cubic_xor {f g : Bits n → Bool} (hf : Cubic f) (hg : Cubic g) :
    Cubic (xorF f g) := by
  intro a b c d x
  rw [diff_xor, diff_xor, diff_xor, diff_xor]
  simp [xorF, hf a b c d x, hg a b c d x]

def toggle (g : PolynomialSample n) (f : PolynomialSample n) : PolynomialSample n :=
  ⟨xorF f.1 g.1, cubic_xor f.2 g.2⟩

theorem toggle_twice (g : PolynomialSample n) : Function.Involutive (toggle g) := by
  intro f
  apply Subtype.ext
  funext x
  simp [toggle,xorF]

theorem phase_xor (x y : Bool) : phase (x ^^ y) = phase x * phase y := by
  cases x <;> cases y <;> simp [phase,sign]

variable {ι : Type} [Fintype ι]

def character (X : ι → Bits n) (f : PolynomialSample n) : ℂ := ∏ i, phase (f.1 (X i))
def balanced (X : ι → Bits n) := ∀ f, character X f = 1

theorem orthogonality (X : ι → Bits n) :
    ∑ f, character X f = if balanced X then (Fintype.card (PolynomialSample n) : ℂ) else 0 := by
  split
  · next h => simp [show ∀ f, character X f = 1 from h]
  · next h =>
    obtain ⟨g,hg⟩ := not_forall.mp h
    let E : Equiv.Perm (PolynomialSample n) := ⟨toggle g, toggle g, toggle_twice g, toggle_twice g⟩
    have he := Equiv.sum_comp E (character X)
    have ht (f) : character X (E f) =
        character X f * character X g := by
      change character X (toggle g f) = _
      simp [character,toggle,xorF,phase_xor,prod_mul_distrib]
    simp_rw [ht, ← sum_mul] at he
    exact (mul_eq_zero.mp (show (∑ f, character X f) * (character X g - 1) = 0 by
      rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hg)

variable {κ : Type} [Fintype κ]

def tuples (ι : Type) [Fintype ι] (L : κ → Bits n) :=
  univ.filter fun X : ι → κ => balanced (L ∘ X)

theorem multilinear_moment (L : κ → Bits n) (w : ι → κ → ℂ) :
    ∑ f : PolynomialSample n, ∏ i, ∑ x, w i x * phase (f.1 (L x)) =
      (Fintype.card (PolynomialSample n) : ℂ) *
        ∑ X ∈ tuples ι L, ∏ i, w i (X i) := by
  simp_rw [Fintype.prod_sum (κ := fun _ => κ), prod_mul_distrib]
  rw [sum_comm]
  unfold tuples
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro X _
  rw [← mul_sum]
  change (∏ i, w i (X i)) * (∑ f, character (L ∘ X) f) = _
  rw [orthogonality]
  split <;> simp [mul_comm]

theorem exact_moment (n t : ℕ) :
    ∑ f : PolynomialSample n, (∑ x, phase (f.1 x)) ^ t =
      (Fintype.card (PolynomialSample n) : ℂ) * (tuples (Fin t) (id : Bits n → Bits n)).card := by
  simpa using multilinear_moment (id : Bits n → Bits n) (fun (_ : Fin t) _ => (1:ℂ))

def polarized (m : ℕ) (w : κ → ℂ) : Fin m ⊕ Fin m → κ → ℂ :=
  Sum.elim (fun _ => w) (fun _ x => star (w x))

theorem even_moment (m : ℕ) (L : κ → Bits n) (w : κ → ℂ) :
    (↑(∑ f : PolynomialSample n, ‖∑ x, w x * phase (f.1 (L x))‖ ^ (2*m) : ℝ) : ℂ) =
      (Fintype.card (PolynomialSample n) : ℂ) *
        ∑ X ∈ tuples (Fin m ⊕ Fin m) L, ∏ i, polarized m w i (X i) := by
  rw [← multilinear_moment, Complex.ofReal_sum]
  refine sum_congr rfl fun f _ => ?_
  have h (b : Bool) : star (phase b) = phase b := by cases b <;> simp [phase,sign]
  rw [Fintype.prod_sum_type, pow_mul, ← Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, ← Complex.mul_conj, mul_pow]
  simp only [polarized, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ,
    Fintype.card_fin, map_sum, map_mul, show ∀ b, (starRingEnd ℂ) (phase b) = phase b from h]
  rfl

theorem weighted_moment (m : ℕ) (L : κ → Bits n) (w : κ → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    ∑ f : PolynomialSample n, ‖∑ x, w x * phase (f.1 (L x))‖ ^ (2*m) ≤
      (Fintype.card (PolynomialSample n) : ℝ) * (tuples (Fin m ⊕ Fin m) L).card := by
  have hh := congrArg norm (even_moment m L w)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => by positivity), norm_mul,
    Complex.norm_natCast] at hh
  rw [hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro X _
  rw [norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  cases i <;> simp [polarized,hw]

end ExtentGap
