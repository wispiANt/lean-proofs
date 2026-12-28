module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Conservation of the sum in one repartition experiment forces one
large final rejection or at least two smaller final rejections. -/
theorem repartition_tail_witness {b : ℕ} (hb : 0 < b) (first : Fin b)
    (X Y : Fin b → ℤ) (k : ℕ) (hsum : ∑ i, X i = ∑ i, Y i)
    (hfirst : X first < -(k : ℤ))
    (hothers : ∀ i ≠ first, X i ≤ (k/(8*b) : ℕ)) :
    (∃ i, Y i < -((k/2 : ℕ) : ℤ)) ∨
      ∃ i j, i ≠ j ∧ Y i < -((k/(8*b) : ℕ) : ℤ) ∧ Y j < -((k/(8*b) : ℕ) : ℤ) := by
  by_contra! hn
  obtain ⟨hhalf, hpair⟩ := hn
  let a : ℕ := k/(8*b)
  have hbudget : 8*b*a ≤ k := by simpa [a, Nat.mul_comm] using Nat.div_mul_le_self k (8*b)
  have hb' : (0 : ℤ) ≤ b := by positivity
  have ha' : (0 : ℤ) ≤ a := by positivity
  have hbudget' : (8 : ℤ)*b*a ≤ k := by exact_mod_cast hbudget
  have hdiv : (2 : ℤ)*((k/2 : ℕ) : ℤ) ≤ k := by
    exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have hupper : (∑ i, X i) < -(k : ℤ) + (b : ℤ)*a := by
    rw [← sum_erase_add _ _ (mem_univ first)]
    have h := sum_le_sum (s := univ.erase first)
      (f := X) (g := fun _ => (a : ℤ)) (fun i hi => hothers i (mem_erase.mp hi).1)
    simp only [sum_const, nsmul_eq_mul] at h
    have hcards : ((univ.erase first).card : ℤ) ≤ (b : ℤ) := by
      exact_mod_cast (show (univ.erase first).card ≤ b by
        simpa only [card_univ, Fintype.card_fin] using card_le_card (erase_subset first univ))
    have h' := h.trans (mul_le_mul_of_nonneg_right hcards ha')
    linarith
  have hlower : -((k/2 : ℕ) : ℤ)-(b : ℤ)*a ≤ (∑ i, Y i) := by
    by_cases hbad : ∃ i, Y i < -(a : ℤ)
    · obtain ⟨i,hi⟩ := hbad
      have h := sum_le_sum (s := univ.erase i)
        (f := fun _ => -(a : ℤ)) (g := Y)
        (fun j hj => hpair i j (mem_erase.mp hj).1.symm hi)
      simp only [sum_const, nsmul_eq_mul] at h
      have hcards : ((univ.erase i).card : ℤ) ≤ (b : ℤ) := by
        exact_mod_cast (show (univ.erase i).card ≤ b by
          simpa only [card_univ, Fintype.card_fin] using card_le_card (erase_subset i univ))
      have he := mul_le_mul_of_nonpos_right hcards (neg_nonpos.mpr ha')
      rw [← sum_erase_add _ _ (mem_univ i)]
      linarith [hhalf i]
    · push Not at hbad
      have h := sum_le_sum (s := (univ : Finset (Fin b))) (f := fun _ => -(a : ℤ)) (g := Y)
        (fun i _ => hbad i)
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h
      have hd : (0 : ℤ) ≤ ((k/2 : ℕ) : ℤ) := by positivity
      linarith
  rw [hsum] at hupper
  have hprod : (0 : ℤ) ≤ (b : ℤ)*a := mul_nonneg hb' ha'
  nlinarith only [hupper,hlower,hbudget',hdiv,hprod]


/-- Charge a large initial rejection to the coupling failures,
other large positive cutoffs, one large final rejection paired with
the initial rejection, or two small final rejections. -/
theorem repartition_tail_probability {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    {b : ℕ} (hb : 0 < b) (first : Fin b) (X Y : Ω → Fin b → ℤ) (k : ℕ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    let q := k/(8*b)
    let start := fun x => X x first < -(k : ℤ)
    let fail := fun x => (∑ i, X x i) ≠ ∑ i, Y x i
    let big := fun x => ∃ i ≠ first, (q : ℤ) < X x i
    let single := fun x i => Y x i < -((k/2 : ℕ) : ℤ)
    let double := fun x (ij : Fin b × Fin b) =>
      ij.1 ≠ ij.2 ∧ Y x ij.1 < -(q : ℤ) ∧ Y x ij.2 < -(q : ℤ)
    (∑ x ∈ S, w x * (if start x then 1 else 0)) ≤
      (∑ x ∈ S, w x * (if fail x then 1 else 0)) +
      (∑ x ∈ S, w x * (if big x then 1 else 0)) +
      (∑ i, ∑ x ∈ S, w x * (if start x ∧ single x i then 1 else 0)) +
      (∑ ij : Fin b × Fin b, ∑ x ∈ S, w x * (if double x ij then 1 else 0)) := by
  classical
  intro q start fail big single double
  have hpoint (x : Ω) :
      (if start x then (1 : ℝ) else 0) ≤
        (if fail x then 1 else 0) + (if big x then 1 else 0) +
        (∑ i, if start x ∧ single x i then 1 else 0) +
        (∑ ij : Fin b × Fin b, if double x ij then 1 else 0) := by
    have hn₁ (i : Fin b) : 0 ≤ (if start x ∧ single x i then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hn₂ (ij : Fin b × Fin b) : 0 ≤ (if double x ij then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hL := sum_nonneg (s := (univ : Finset (Fin b))) fun i _ => hn₁ i
    have hR := sum_nonneg (s := (univ : Finset (Fin b × Fin b))) fun i _ => hn₂ i
    by_cases hs : start x
    · rw [ite_eq_left hs]
      by_cases hf : fail x
      · simp only [hf,ite_true]
        split_ifs <;> linarith
      by_cases hg : big x
      · simp only [hf,hg,ite_true,ite_false,zero_add]
        linarith
      have hsum : ∑ i, X x i = ∑ i, Y x i := not_not.mp hf
      have hother (i : Fin b) (hi : i ≠ first) : X x i ≤ (q : ℤ) :=
        le_of_not_gt (fun h => hg ⟨i,hi,h⟩)
      rcases repartition_tail_witness hb first (X x) (Y x) k hsum hs hother with ⟨i,hi⟩ | ⟨i,j,hij,hi,hj⟩
      · have ht := single_le_sum (s := (univ : Finset (Fin b))) (f := fun i => if start x ∧ single x i then (1 : ℝ) else 0)
          (fun v _ => hn₁ v) (mem_univ i)
        change single x i at hi
        rw [ite_eq_left (show start x ∧ single x i from ⟨hs,hi⟩)] at ht
        simp only [hf,hg,ite_false,add_zero,zero_add]
        linarith
      · have ht := single_le_sum (s := (univ : Finset (Fin b × Fin b))) (f := fun ij => if double x ij then (1 : ℝ) else 0)
          (fun v _ => hn₂ v) (mem_univ (i,j))
        have hh : double x (i,j) := ⟨hij,hi,hj⟩
        simp only [hh, ite_true] at ht
        simp only [hf,hg,ite_false,add_zero,zero_add]
        linarith
    · rw [ite_eq_right hs]
      split_ifs <;> linarith
  have hh := sum_le_sum (s := S) (fun x hx => mul_le_mul_of_nonneg_left (hpoint x) (hw x hx))
  simpa only [mul_add, mul_sum, sum_add_distrib, sum_comm (s := S) (t := (univ : Finset (Fin b))),
    sum_comm (s := S) (t := (univ : Finset (Fin b × Fin b)))] using hh

end WindowTree
