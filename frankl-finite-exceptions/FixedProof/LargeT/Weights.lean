module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace LargeT

/-- the weight of `A` when every label `x ∈ I` is taken independently with probability `p x` -/
noncomputable def pw (I : Finset ℕ) (p : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∏ x ∈ I, if x ∈ A then p x else 1 - p x

variable {I H R A : Finset ℕ} {p u : ℕ → ℝ}

theorem pw_nonneg (h : ∀ x ∈ I, 0 ≤ p x ∧ p x ≤ 1) (A : Finset ℕ) : 0 ≤ pw I p A := by
  refine prod_nonneg fun x hx => ?_
  have := h x hx
  split <;> linarith

theorem sum_pw_mul (I : Finset ℕ) (p u : ℕ → ℝ) :
    ∑ A ∈ I.powerset, pw I p A * ∏ x ∈ A, u x = ∏ x ∈ I, (1 - p x + p x * u x) := by
  have h := prod_add (fun x => p x * u x) (fun x => 1 - p x) I
  simp only [add_comm (1 - p _)]
  rw [h]
  refine sum_congr rfl fun A hA => ?_
  have hA := mem_powerset.mp hA
  unfold pw
  rw [prod_ite, prod_mul_distrib, filter_mem_eq_inter, inter_eq_right.mpr hA,
    filter_notMem_eq_sdiff]
  ring

theorem pw_union (hd : Disjoint H R) (A : Finset ℕ) :
    pw (H ∪ R) p A = pw H p (A ∩ H) * pw R p (A ∩ R) := by
  unfold pw
  rw [prod_union hd]
  congr 1 <;> refine prod_congr rfl fun x hx => ?_ <;> simp [hx]

/-- probability that exactly `j` labels of `R` are taken -/
noncomputable def atom (R : Finset ℕ) (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑ B ∈ R.powersetCard j, pw R p B

/-- splitting the sets of a given size, with a function of each part -/
theorem sum_split (hd : Disjoint H R) (d : ℕ) (F : Finset ℕ → Finset ℕ → ℝ) :
    ∑ A ∈ (H ∪ R).powersetCard d, F (A ∩ H) (A ∩ R) =
      ∑ J ∈ H.powerset, ∑ B ∈ R.powerset, if J.card + B.card = d then F J B else 0 := by
  rw [← sum_product', ← sum_filter]
  refine sum_nbij' (fun A => (A ∩ H, A ∩ R)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hA
    simp only [mem_filter, mem_product, mem_powerset]
    refine ⟨⟨inter_subset_right, inter_subset_right⟩, ?_⟩
    rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.mpr h1, h2]
  · rintro ⟨J, B⟩ h
    simp only [mem_filter, mem_product, mem_powerset] at h
    rw [mem_powersetCard, card_union_of_disjoint (hd.mono h.1.1 h.1.2)]
    exact ⟨union_subset_union h.1.1 h.1.2, h.2⟩
  · intro A hA
    simp only
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powersetCard.mp hA).1]
  · rintro ⟨J, B⟩ h
    simp only [mem_filter, mem_product, mem_powerset] at h
    have e1 : B ∩ H = ∅ := disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h.1.2)
    have e2 : J ∩ R = ∅ := disjoint_iff_inter_eq_empty.mp (hd.mono_left h.1.1)
    simp only [union_inter_distrib_right, e1, e2, union_empty, empty_union,
      inter_eq_left.mpr h.1.1, inter_eq_left.mpr h.1.2]
  · intro A _; rfl

theorem inner_atom (M : ℝ) (hM : ∀ j, atom R p j ≤ M) (hM0 : 0 ≤ M) (c d : ℕ) :
    ∑ B ∈ R.powerset, (if c + B.card = d then pw R p B else 0) ≤ M := by
  by_cases h : c ≤ d
  · refine le_trans (le_of_eq ?_) (hM (d - c))
    unfold atom
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext B; simp only [mem_filter, mem_powerset, mem_powersetCard]
    exact and_congr_right fun _ => by omega
  · rw [sum_eq_zero fun B _ => ite_eq_right (by omega)]; exact hM0

/-- fixing the total size costs at most the largest atom of the untouched labels -/
theorem cond (hd : Disjoint H R) (hp : ∀ x ∈ H, 0 ≤ p x ∧ p x ≤ 1) {M : ℝ}
    (hM : ∀ j, atom R p j ≤ M) (hM0 : 0 ≤ M) (d : ℕ) (f : Finset ℕ → ℝ) (hf : ∀ J, 0 ≤ f J) :
    ∑ A ∈ (H ∪ R).powersetCard d, pw (H ∪ R) p A * f (A ∩ H) ≤ M * ∑ J ∈ H.powerset, pw H p J * f J := by
  have h := sum_split hd d (fun J B => pw H p J * pw R p B * f J)
  simp only [pw_union hd]
  rw [h, mul_sum]
  refine sum_le_sum fun J _ => ?_
  have : ∀ B, (if J.card + B.card = d then pw H p J * pw R p B * f J else 0) =
      (pw H p J * f J) * (if J.card + B.card = d then pw R p B else 0) := by
    intro B; split <;> ring
  simp only [this]
  rw [← mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (inner_atom M hM hM0 _ _) (mul_nonneg (pw_nonneg hp J) (hf J))

/-- the binomial atom -/
noncomputable def bin (N : ℕ) (p : ℝ) (j : ℕ) : ℝ := N.choose j * p ^ j * (1 - p) ^ (N - j)

theorem pw_const {q : ℝ} (hp : ∀ x ∈ R, p x = q) {B : Finset ℕ} (hB : B ⊆ R) :
    pw R p B = q ^ B.card * (1 - q) ^ (R.card - B.card) := by
  unfold pw
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hB, filter_notMem_eq_sdiff,
    prod_congr (s₁ := B) rfl (fun x hx => hp x (hB hx)),
    prod_congr (s₁ := R \ B) (g := fun _ => 1 - q) rfl (fun x hx => by rw [hp x (mem_sdiff.mp hx).1]),
    prod_const, prod_const, card_sdiff_of_subset hB]

theorem atom_const {q : ℝ} (hp : ∀ x ∈ R, p x = q) (j : ℕ) : atom R p j = bin R.card q j := by
  unfold atom bin
  rw [sum_congr rfl (g := fun _ => q ^ j * (1 - q) ^ (R.card - j)) fun B hB => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
    rw [pw_const hp h1, h2]]
  rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_assoc]

theorem bin_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (N j : ℕ) : 0 ≤ bin N q j := by
  unfold bin; have : 0 ≤ 1 - q := by linarith
  positivity

/-- exponential Markov for one atom -/
theorem bin_mul_pow {q v : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hv : 0 ≤ v) (N j : ℕ) :
    bin N q j * v ^ j ≤ (1 - q + q * v) ^ N := by
  have h2 : 0 ≤ 1 - q := by linarith
  by_cases hj : j ≤ N
  · have := add_pow (q * v) (1 - q) N
    rw [add_comm, this]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => (q*v)^m * (1-q)^(N-m) * (N.choose m : ℝ))
      (fun m _ => by positivity) (mem_range.mpr (by omega : j < N + 1)))
    unfold bin; rw [mul_pow]; ring
  · unfold bin
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    have : 0 ≤ 1 - q + q * v := by positivity
    simp only [Nat.cast_zero, zero_mul]; positivity

theorem bin_le_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (N j : ℕ) : bin N q j ≤ 1 := by
  have := bin_mul_pow h0 h1 zero_le_one N j
  simpa using this

end LargeT
