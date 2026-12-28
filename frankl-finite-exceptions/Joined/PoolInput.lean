module

public import Joined.PoolCountProjection
public import Joined.TracePrefixLaw

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def selectedMembership (j : PoolLevel) : Bool := decide (j = 0)

theorem membershipCount_comp_snoc {α : Type*} (f : α → Bool) {i : ℕ}
    (h : Fin i → α) (x : α) :
    membershipCount (f ∘ Fin.snoc h x) =
      membershipCount (f ∘ h) + if f x then 1 else 0 := by
  have he : f ∘ Fin.snoc h x = Fin.snoc (f ∘ h) (f x) := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  rw [he, membershipCount_snoc]

theorem pool_history_original (initial : PoolCounts) (R : ℝ) (i : ℕ) (h : Fin i → PoolStepOutcome) :
    (poolHistoryState initial R i h).original = initial.original - membershipCount (Prod.fst ∘ h) := by
  induction i with
  | zero => simp [poolHistoryState, membershipCount]
  | succ i ih =>
    rw [← Fin.snoc_init_self h]
    simp only [poolHistoryState, Fin.init_snoc, Fin.snoc_last, PoolCounts.advance, ih,
      membershipCount_comp_snoc, Nat.sub_sub]

theorem pool_history_selected (initial : PoolCounts) (R : ℝ) (i : ℕ) (h : Fin i → PoolStepOutcome) :
    (poolHistoryState initial R i h).selected =
      initial.selected - membershipCount (selectedMembership ∘ Prod.snd ∘ h) := by
  induction i with
  | zero => simp [poolHistoryState, membershipCount]
  | succ i ih =>
    rw [← Fin.snoc_init_self h]
    simp only [← Function.comp_assoc, poolHistoryState, Fin.init_snoc, Fin.snoc_last,
      PoolCounts.advance, ih, membershipCount_comp_snoc, Nat.sub_sub, Function.comp_apply,
      selectedMembership, decide_eq_true_eq]

theorem prefix_count_tail {M i : ℕ} (hi : i ≤ M) (x : Fin M → Bool) :
    membershipCount (paddedMembershipPrefix x i) ≤ membershipCount x ∧
      membershipCount x ≤ membershipCount (paddedMembershipPrefix x i) + (M-i) := by
  let e : Fin i ⊕ Fin (M-i) ≃ Fin M :=
    finSumFinEquiv.trans (finCongr (by omega))
  have he (j : Fin i) : x (e (Sum.inl j)) = paddedMembershipPrefix x i j := by
    have hj : j.val < M := j.isLt.trans_le hi
    simp [e, paddedMembershipPrefix, hj, finSumFinEquiv, Fin.castAdd]
    rfl
  have hsum : membershipCount x =
      membershipCount (paddedMembershipPrefix x i) +
        membershipCount (fun j : Fin (M-i) => x (e (Sum.inr j))) := by
    unfold membershipCount
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [he]
  rw [hsum]
  have := membershipCount_le (fun j : Fin (M-i) => x (e (Sum.inr j)))
  omega

theorem positive_prefix_count {M k i : ℕ} (hi : i ≤ M) (p : (Fin M → Bool) → ℝ)
    (hRank : ∀ x, p x ≠ 0 → membershipCount x = k)
    (g : Fin i → Bool) (hg : 0 < prefixLawMass p i g) :
    membershipCount g ≤ k ∧ k ≤ membershipCount g + (M-i) := by
  classical
  by_contra! hn
  have hz : prefixLawMass p i g = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases he : paddedMembershipPrefix x i = g
    · rw [ite_eq_left he]
      by_contra hp
      have hx := prefix_count_tail hi x
      rw [he, hRank x hp] at hx
      omega
    · exact ite_eq_right he
  linarith

theorem pool_input_endpoints {M k i : ℕ} (hi : i < M) (p : (Fin M → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hRank : ∀ x, p x ≠ 0 → membershipCount x = k)
    (fallback : ∀ n, (Fin n → Bool) → ℝ) (g : Fin i → Bool)
    (hg : 0 < prefixLawMass p i g) :
    let c := traceConditionalProbability (prefixLawMass p) fallback i g
    (k-membershipCount g = 0 → c = 0) ∧ (k-membershipCount g = M-i → c = 1) := by
  have hc := positive_prefix_count hi.le p hRank g hg
  have h₁ := prefix_law_nonnegative p hp (i+1) (Fin.snoc g true)
  have h₀ := prefix_law_nonnegative p hp (i+1) (Fin.snoc g false)
  have hs := prefix_law_split p i g
  have ht : prefixLawMass p (i+1) (Fin.snoc g true) > 0 →
      membershipCount g+1 ≤ k := by
    intro h
    simpa using (positive_prefix_count hi p hRank _ h).1
  have hf : prefixLawMass p (i+1) (Fin.snoc g false) > 0 →
      k ≤ membershipCount g + (M-(i+1)) := by
    intro h
    simpa using (positive_prefix_count hi p hRank _ h).2
  simp only [traceConditionalProbability, ite_eq_right hg.ne']
  constructor
  · intro h
    have he : prefixLawMass p (i+1) (Fin.snoc g true) = 0 :=
      le_antisymm (le_of_not_gt fun hh => by have := ht hh; omega) h₁
    rw [he, zero_div]
  · intro h
    have he : prefixLawMass p (i+1) (Fin.snoc g false) = 0 :=
      le_antisymm (le_of_not_gt fun hh => by have := hf hh; omega) h₀
    rw [he, add_zero] at hs
    rw [hs, div_self hg.ne']

end WindowCompare
