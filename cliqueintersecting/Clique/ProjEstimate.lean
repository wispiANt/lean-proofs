module
public import Clique.ProjKernel
@[expose] public section
noncomputable section
open Finset
namespace Clique.Proj
variable {E I : Type} [DecidableEq E] [Fintype E] [Fintype I] (C : I → Finset E)

omit [Fintype I] in
lemma unionBound {α : Type} [DecidableEq α] (X : I → Finset α) (a : ℝ)
    (s : Finset I) (ha : ∀ i ∈ s, ((X i).card : ℝ) ≤ a) :
    ((s.biUnion X).card : ℝ) ≤ s.card * a := by
  calc
    _ ≤ ∑ i ∈ s, ((X i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by simpa using sum_le_card_nsmul s (fun i => ((X i).card : ℝ)) a ha

lemma dup {α : Type} [DecidableEq α] (X : I → Finset α) (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ i j, i ≠ j → ((X i ∩ X j).card : ℝ) ≤ a)
    (f : α → ℝ) (hf : ∀ x, |f x| ≤ 1) (s : Finset I) :
    |(∑ x ∈ s.biUnion X, f x) - ∑ i ∈ s, ∑ x ∈ X i, f x| ≤
      (s.card : ℝ) * (Fintype.card I * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    have he : X i ∩ s.biUnion X = s.biUnion (fun j => X i ∩ X j) := by
      ext; simp; grind
    have hc : ((X i ∩ s.biUnion X).card : ℝ) ≤ Fintype.card I * a := by
      rw [he]
      exact (unionBound _ a s (fun j hj => hb i j (by grind))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s) ha)
    have h : (∑ x ∈ X i ∪ s.biUnion X, f x) + (∑ x ∈ X i ∩ s.biUnion X, f x) = (∑ x ∈ X i, f x) + ∑ x ∈ s.biUnion X, f x := sum_union_inter
    rw [show (∑ x ∈ X i ∪ s.biUnion X, f x) - ((∑ x ∈ X i, f x) +
      ∑ j ∈ s, ∑ x ∈ X j, f x) =
      ((∑ x ∈ s.biUnion X, f x) - ∑ j ∈ s, ∑ x ∈ X j, f x) -
      ∑ x ∈ X i ∩ s.biUnion X, f x by linarith]
    refine (abs_sub _ _).trans (add_le_add ih ((abs_sum_le_sum_abs _ _).trans ?_))
    exact le_trans (sum_le_card_nsmul _ _ 1 (fun x _ => hf x)) (by simpa using hc)

variable {m d : ℕ}
def L (m : ℕ) (i : I) (S R : Finset E) :=
  if S \ C i = R \ C i then (1 : ℝ) / 2^m else 0

lemma discrepancy (hc : ∀ i, (C i).card = m)
    (hd : ∀ i j, i ≠ j → m + d ≤ (C i ∪ C j).card) (S R : Finset E) :
    |K C S R - ∑ i, L C m i S R| ≤ (Fintype.card I : ℝ)^2 / (2^m * 2^d) := by
  let X := fun i => (univ \ C i).powerset
  have hb (i j : I) (hij : i ≠ j) :
      ((X i ∩ X j).card : ℝ) ≤ D E / (2^m * 2^d) := by
    rw [show X i ∩ X j = (univ \ (C i ∪ C j)).powerset by
          ext; simp [X, Finset.subset_iff]; grind,
        card_powerset, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity),
        ← pow_add, ← fac (C i ∪ C j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hd i j hij)) (by positivity)
  have h := dup X _ (div_nonneg pos.le (by positivity)) hb
    (fun T => chi S T * chi R T) (by simp [abs_mul, absChi]) univ
  rw [card_univ] at h
  have hl (i : I) : L C m i S R = (∑ T ∈ X i, chi S T * chi R T) / D E := by
    unfold L X
    rw [fiber, ← fac (C i), hc]
    split <;> field_simp; ring
  simp_rw [hl]
  rw [← sum_div, K, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  exact h.trans_eq (by ring)
end Clique.Proj
