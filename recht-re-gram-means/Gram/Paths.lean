module

public import Gram.Bounds

@[expose] public section

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
variable {n d m : ℕ}

/-- The energy in a vector under the sum over distinct suffixes. -/
def energy (A : Fin n → Mat d) (l : ℕ) (s : Finset (Fin n)) (x : Fin d → ℝ) :=
  star x ⬝ᵥ gramSum A false l s *ᵥ x

lemma energy_nonneg (A : Fin n → Mat d) (l : ℕ) (s : Finset (Fin n)) (x : Fin d → ℝ) :
    0 ≤ energy A l s x :=
  (nonneg_iff_posSemidef.mp (sum_nonneg _ _ _ _)).dotProduct_mulVec_nonneg x

lemma energy_succ (A : Fin n → Mat d) (l : ℕ) (s : Finset (Fin n)) (x : Fin d → ℝ) :
    energy A (l+1) s x = ∑ i ∈ s, energy A l (s.erase i) (A i *ᵥ x) := by
  simp only [energy, gramSum, Bool.false_eq_true, ite_false, sum_mulVec, dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- Data local to individual entries of a levelled matrix family.
Only the selected transition must have a unique parent on prior levels. -/
structure Tree (A : Fin n → Mat d) (m : ℕ) where
  level : Fin d → ℕ
  root : Fin d
  start : level root = 0
  fresh : Fin d → Finset (Fin n)
  child : Fin d → Fin n → Fin d
  rises : ∀ w i, level w < m → i ∈ fresh w → level (child w i) = level w + 1
  removes : ∀ w i, level w < m → i ∈ fresh w → fresh (child w i) ⊆ (fresh w).erase i
  band : ∀ i a b, level b + 1 < level a → A i a b = 0
  unique : ∀ w i b, level w < m → i ∈ fresh w → level b ≤ level w → b ≠ w →
    A i (child w i) b = 0

namespace Tree
variable {A : Fin n → Mat d} (p : Tree A m)

def step (w : Fin d) := ∑ i ∈ p.fresh w, (A i (p.child w i) w)^2

theorem suffix (g : ℕ → ℝ) (hg : ∀ w, p.level w < m → p.step w = g (p.level w))
    (l : ℕ) (w : Fin d) (s : Finset (Fin n)) (x : Fin d → ℝ)
    (hl : p.level w + l = m) (hs : p.fresh w ⊆ s)
    (hx : ∀ b, p.level w < p.level b → x b = 0) :
    (∏ k ∈ range l, g (p.level w + k)) * (x w)^2 ≤ energy A l s x := by
  induction l generalizing w s x with
  | zero =>
    simp only [energy, gramSum, one_mulVec, prod_range_zero, one_mul, dotProduct]
    simpa [sq] using single_le_sum (f := fun i => x i * x i)
      (fun i _ => mul_self_nonneg _) (mem_univ w)
  | succ l ih =>
    have hw : p.level w < m := by omega
    rw [prod_range_succ', add_zero, ← hg w hw, step, Finset.mul_sum, Finset.sum_mul, energy_succ]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => energy_nonneg A l _ (A i *ᵥ x)))
    apply sum_le_sum
    intro i hi
    have he := p.rises w i hw hi
    have e : (A i *ᵥ x) (p.child w i) = A i (p.child w i) w * x w := by
      rw [mulVec_apply, dotProduct, sum_eq_single w]
      · rfl
      · intro b _ hb
        change A i _ b * x b = _
        rcases le_or_gt (p.level b) (p.level w) with h|h
        · rw [p.unique w i b hw hi h hb, zero_mul]
        · rw [hx b h, mul_zero]
      · simp
    have hy (b : Fin d) (hb : p.level (p.child w i) < p.level b) : (A i *ᵥ x) b = 0 := by
      rw [mulVec_apply, dotProduct]
      apply sum_eq_zero
      intro j _
      change A i b j * x j = _
      rcases le_or_gt (p.level j) (p.level w) with h|h
      · rw [p.band i b j (by omega), zero_mul]
      · rw [hx j h, mul_zero]
    have sub : p.fresh (p.child w i) ⊆ s.erase i :=
      (p.removes w i hw hi).trans (erase_subset_erase _ hs)
    have r := ih (p.child w i) (s.erase i) (A i *ᵥ x) (by omega) sub hy
    rw [e, he, mul_pow, ← mul_assoc] at r
    simpa only [add_assoc, add_comm 1] using r

theorem lower (g : ℕ → ℝ) (hg : ∀ w, p.level w < m → p.step w = g (p.level w))
    (hn : m ≤ n) :
    (∏ k ∈ range m, g k) / (n : ℝ)^m ≤ q m n * ‖distinct A m‖ := by
  have e := p.suffix g hg m p.root univ (Pi.single p.root 1) (by simp [p.start])
    (subset_univ _) (fun b hb => Pi.single_eq_of_ne (by rintro rfl; exact lt_irrefl _ hb) _)
  let X := gramSum A false m univ
  have px : 0 ≤ X := sum_nonneg _ _ _ _
  have h := (norm_iff px (norm_nonneg X)).mp le_rfl
  rw [Algebra.algebraMap_eq_smul_one, ← sub_nonneg, nonneg_iff_posSemidef] at h
  have he := h.diag_nonneg (i := p.root)
  simp [Matrix.sub_apply, sub_nonneg] at he
  have eb : (∏ k ∈ range m, g k) ≤ X p.root p.root := by
    simpa [energy, p.start, single_dotProduct, mulVec_single, X] using e
  have hp : (0 : ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  rw [q, distinct, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul,
    div_eq_inv_mul, ← mul_assoc, mul_assoc _ _ (_⁻¹), mul_inv_cancel₀ hp.ne', mul_one]
  exact mul_le_mul_of_nonneg_left (eb.trans he) (by positivity)
end Tree
end Gram
