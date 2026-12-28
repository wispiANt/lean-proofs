module

public import Joined.Short.LowerSizes

@[expose] public section

/-! Second moments of an additive score at a rank, and of its change between ranks. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a}

theorem expectation_fst (F : Equiv.Perm (Fin b.m) → ℝ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => F o.1) = 𝔼 e, F e := by
  have h := chain_expectation_mul (b := b) F (fun _ => 1)
  simpa using h

theorem expectation_snd (F : Equiv.Perm (Fin b.N) → ℝ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => F o.2) = 𝔼 e, F e := by
  have h := chain_expectation_mul (b := b) (fun _ => 1) F
  simpa using h

theorem expectation_add' {Ω : Type*} (A : Finset Ω) (f g : Ω → ℝ) :
    expectation A (fun x => f x + g x) = expectation A f + expectation A g := by
  unfold expectation
  rw [sum_add_distrib, add_div]

theorem expectation_mul' {Ω : Type*} (A : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    expectation A (fun x => c * f x) = c * expectation A f := by
  unfold expectation
  rw [← mul_sum, mul_div_assoc]

theorem expectation_mono' {Ω : Type*} {A : Finset Ω} {f g : Ω → ℝ} (h : ∀ x ∈ A, f x ≤ g x) :
    expectation A f ≤ expectation A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem density_eq_expectation {Ω : Type*} (A : Finset Ω) (F : Ω → Prop) [DecidablePred F] :
    density A F = expectation A (fun x => if F x then (1 : ℝ) else 0) := by
  unfold density expectation; simp

theorem sum_sq_parts (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) :
    ∑ x, (c x)^2 = ∑ x, (insideCoeff hm c x)^2 + ∑ x, (outsideCoeff hm c x)^2 := by
  have e₁ := sum_insideCoeff hm (fun x => (c x)^2)
  have e₂ := sum_outsideCoeff hm (fun x => (c x)^2)
  simp only [insideCoeff, outsideCoeff] at e₁ e₂ ⊢
  rw [e₁, e₂, add_comm, sum_sdiff (subset_univ _)]

/-- Second moment at the rank `j`. -/
theorem row_square (hm : b.m ≤ a.n) {c : Fin a.n → ℝ} (hc : CenteredOnParts b c) {j : ℤ}
    (hK : 2 ≤ (b.K : ℤ) + j) (hK' : (b.K : ℤ) + j ≤ b.m)
    (hg : 2 ≤ (b.g : ℤ) - j) (hg' : (b.g : ℤ) - j ≤ b.N) {ρ : ℝ}
    (hρ₁ : ((b.K : ℝ) + j) / b.m ≤ ρ) (hρ₂ : ((b.g : ℝ) - j) / b.N ≤ ρ) :
    expectation (univ : Finset (ChainOrders b)) (fun o => (score c ((chainOfOrders o).row j))^2) ≤
      2 * ρ * ∑ x, (c x)^2 := by
  obtain ⟨hI, hO⟩ := hc
  rw [← sum_insideCoeff hm] at hI
  rw [compl_eq_univ_sdiff, ← sum_outsideCoeff hm] at hO
  let k := ((b.K : ℤ) + j).toNat
  let l := ((b.g : ℤ) - j).toNat
  have hk : (k : ℤ) = b.K + j := Int.toNat_of_nonneg (by omega)
  have hl : (l : ℤ) = b.g - j := Int.toNat_of_nonneg (by omega)
  have hkR : (k : ℝ) = b.K + j := by exact_mod_cast hk
  have hlR : (l : ℝ) = b.g - j := by exact_mod_cast hl
  let U (e : Equiv.Perm (Fin b.m)) := score (insideCoeff hm c) (orderedPrefix e k)
  let V (e : Equiv.Perm (Fin b.N)) := score (outsideCoeff hm c) (orderedPrefix e l)
  have hU : (𝔼 e, (U e)^2) ≤ _ := prefix_square (by omega) (by omega) hI
  have hV : (𝔼 e, (V e)^2) ≤ _ := prefix_square (by omega) (by omega) hO
  rw [hkR] at hU
  rw [hlR] at hV
  have hsum := sum_sq_parts hm c
  have p₁ : 0 ≤ ∑ x, (insideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have p₂ : 0 ≤ ∑ x, (outsideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ expectation (univ : Finset (ChainOrders b)) (fun o =>
        2 * (U o.1)^2 + 2 * (V o.2)^2) := by
      refine expectation_mono' fun o _ => ?_
      rw [chain_score hm]
      change (U o.1 + V o.2)^2 ≤ _
      nlinarith [sq_nonneg (U o.1 - V o.2)]
    _ = 2 * (𝔼 e, (U e)^2) + 2 * 𝔼 e, (V e)^2 := by
      rw [expectation_add', expectation_mul', expectation_mul',
        expectation_fst (fun e => (U e)^2), expectation_snd (fun e => (V e)^2)]
    _ ≤ _ := by
      rw [hsum]
      have := mul_le_mul_of_nonneg_right hρ₁ p₁
      have := mul_le_mul_of_nonneg_right hρ₂ p₂
      linarith

/-- Second moment of a prefix, one label included. -/
theorem prefix_square' {n k : ℕ} (hkn : k ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) :
    (𝔼 e : Equiv.Perm (Fin n), (score c (orderedPrefix e k))^2) ≤
      (k : ℝ) / n * ∑ x, (c x)^2 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h₂ := LastTools.smean_linear (M := (univ : Finset (Fin n))) (k := k)
      (by simpa using hkn) (fun x => (c x)^2)
    rw [uniform_order_prefix hkn (fun X => (score c X)^2)]
    refine le_of_eq (Eq.trans ?_ (Eq.trans h₂ (by simp)))
    unfold LastTools.smean slice
    refine expect_congr rfl fun X hX => ?_
    have hc := (mem_powersetCard.mp hX).2
    rcases Nat.lt_or_ge k 1 with h | h
    · have : X = ∅ := card_eq_zero.mp (by omega)
      subst this; simp [score]
    · obtain ⟨x, rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
      simp [score]
  · exact prefix_square hk hkn hc

/-- Second moment of the change of a prefix sum. -/
theorem segment_square {n k l : ℕ} (h : k + l ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) :
    (𝔼 e : Equiv.Perm (Fin n),
      (score c (orderedPrefix e (k + l)) - score c (orderedPrefix e k))^2) ≤
      (l : ℝ) / n * ∑ x, (c x)^2 := by
  rw [segment_law h c (fun x => x^2)]
  exact prefix_square' (by omega) hc

theorem prefix_change_square {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) {c : Fin n → ℝ}
    (hc : ∑ x, c x = 0) :
    (𝔼 e : Equiv.Perm (Fin n),
      (score c (orderedPrefix e k) - score c (orderedPrefix e l))^2) ≤
      |(k : ℝ) - l| / n * ∑ x, (c x)^2 := by
  rcases le_total l k with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (segment_square hk hc).trans (le_of_eq ?_)
    rw [show ((l + i : ℕ) : ℝ) - l = i by push_cast; ring, abs_of_nonneg (Nat.cast_nonneg _)]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    have := segment_square hl hc
    simp only [sub_sq_comm (score c (orderedPrefix _ k))]
    refine this.trans (le_of_eq ?_)
    rw [show (k : ℝ) - ((k + i : ℕ) : ℝ) = -i by push_cast; ring, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]

/-- Second moment of the change of the score between the ranks `0` and `j`. -/
theorem row_change_square (hm : b.m ≤ a.n) {c : Fin a.n → ℝ} (hc : CenteredOnParts b c) {j : ℤ}
    (hK : 0 ≤ (b.K : ℤ) + j) (hK' : (b.K : ℤ) + j ≤ b.m) (hK₀ : b.K ≤ b.m)
    (hg : 0 ≤ (b.g : ℤ) - j) (hg' : (b.g : ℤ) - j ≤ b.N) (hg₀ : b.g ≤ b.N) {ρ : ℝ}
    (hρ₁ : |(j : ℝ)| / b.m ≤ ρ) (hρ₂ : |(j : ℝ)| / b.N ≤ ρ) :
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      (score c ((chainOfOrders o).row j) - score c ((chainOfOrders o).row 0))^2) ≤
      2 * ρ * ∑ x, (c x)^2 := by
  obtain ⟨hI, hO⟩ := hc
  rw [← sum_insideCoeff hm] at hI
  rw [compl_eq_univ_sdiff, ← sum_outsideCoeff hm] at hO
  let k := ((b.K : ℤ) + j).toNat
  let l := ((b.g : ℤ) - j).toNat
  have hk : (k : ℤ) = b.K + j := Int.toNat_of_nonneg hK
  have hl : (l : ℤ) = b.g - j := Int.toNat_of_nonneg hg
  have hkR : (k : ℝ) - b.K = j := by
    have : (k : ℝ) = b.K + j := by exact_mod_cast hk
    linarith
  have hlR : (l : ℝ) - b.g = -j := by
    have : (l : ℝ) = b.g - j := by exact_mod_cast hl
    linarith
  have e₃ : ((b.K : ℤ) + 0).toNat = b.K := by omega
  have e₄ : ((b.g : ℤ) - 0).toNat = b.g := by omega
  let U (e : Equiv.Perm (Fin b.m)) := score (insideCoeff hm c) (orderedPrefix e k) -
    score (insideCoeff hm c) (orderedPrefix e b.K)
  let V (e : Equiv.Perm (Fin b.N)) := score (outsideCoeff hm c) (orderedPrefix e l) -
    score (outsideCoeff hm c) (orderedPrefix e b.g)
  have hU : (𝔼 e, (U e)^2) ≤ _ := prefix_change_square (by omega) hK₀ hI
  have hV : (𝔼 e, (V e)^2) ≤ _ := prefix_change_square (by omega) hg₀ hO
  rw [hkR] at hU
  rw [hlR, abs_neg] at hV
  have hsum := sum_sq_parts hm c
  have p₁ : 0 ≤ ∑ x, (insideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have p₂ : 0 ≤ ∑ x, (outsideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ expectation (univ : Finset (ChainOrders b)) (fun o =>
        2 * (U o.1)^2 + 2 * (V o.2)^2) := by
      refine expectation_mono' fun o _ => ?_
      rw [chain_score hm, chain_score hm, e₃, e₄]
      refine le_trans (le_of_eq (?_ : _ = (U o.1 + V o.2)^2)) ?_
      · simp only [U, V, score, insideCoeff, outsideCoeff, k, l]; ring
      · nlinarith [sq_nonneg (U o.1 - V o.2)]
    _ = 2 * (𝔼 e, (U e)^2) + 2 * 𝔼 e, (V e)^2 := by
      rw [expectation_add', expectation_mul', expectation_mul',
        expectation_fst (fun e => (U e)^2), expectation_snd (fun e => (V e)^2)]
    _ ≤ _ := by
      rw [hsum]
      have := mul_le_mul_of_nonneg_right hρ₁ p₁
      have := mul_le_mul_of_nonneg_right hρ₂ p₂
      linarith

end WindowShort
