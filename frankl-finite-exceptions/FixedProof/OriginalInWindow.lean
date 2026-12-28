module

public import FixedProof.InWindowProjection
public import FixedProof.ChainScoreVariance
public import FixedProof.ChainScoreVariation
public import FixedProof.CutoffPairing

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

private theorem rank_sign (K : ℕ) (j : ℤ) :
    (0 ≤ j → rank K j = K + j.natAbs) ∧ (j ≤ 0 → rank K j = K - j.natAbs) := by
  constructor
  · intro hj
    rw [← rank_nat, Int.natAbs_of_nonneg hj]
  · intro hj
    rw [← rank_neg, Int.ofNat_natAbs_of_nonpos hj, neg_neg]

theorem rank_defect_sq {n m d K : ℕ} (F : Finset (Finset (Fin n))) (j : ℤ) :
    avg n m (fun σ => (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) ^ 2) =
      if j ≤ 0 then 1 - acc m d F (rank K j) else acc m d F (rank K j) := by
  rw [acc_avg]
  split_ifs with hj
  · rw [← avg_const (n := n) (m := m) 1, ← avg_sub]
    exact avg_congr fun σ _ => by simp only [ind]; split_ifs <;> norm_num
  · exact avg_congr fun σ _ => by simp only [ind, sub_zero]; split_ifs <;> norm_num

private theorem shifted_defect_decay {n m d K : ℕ} (F : Finset (Finset (Fin n))) {S C : ℝ}
    (hS : 1 ≤ S) (hC : 0 ≤ C) (j : ℤ)
    (tails : ∀ y ≤ j.natAbs,
      (acc m d F (K + (y + 1)) + (1 - acc m d F (K - y))) * (1 + (y : ℝ) / S) ^ 6 ≤ C) :
    avg n m (fun σ => (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) ^ 2) ≤
      64 * C / (1 + (j.natAbs : ℝ) / S) ^ 6 := by
  have S0 : 0 < S := by linarith
  rw [rank_defect_sq]
  apply (le_div_iff₀ (by positivity)).mpr
  split_ifs with hj
  · rw [(rank_sign K j).2 hj]
    have h := tails j.natAbs le_rfl
    have h₀ := acc_nonneg (m := m) (d := d) F (K + (j.natAbs + 1))
    have le := mul_le_mul_of_nonneg_right
      (show 1 - acc m d F (K - j.natAbs) ≤
          acc m d F (K + (j.natAbs + 1)) + (1 - acc m d F (K - j.natAbs)) by linarith)
      (show 0 ≤ (1 + (j.natAbs : ℝ) / S) ^ 6 by positivity)
    linarith
  · let y := j.natAbs - 1
    have j0 : 0 < j := lt_of_not_ge hj
    have hy : j.natAbs = y + 1 := by
      have e := Int.natAbs_of_nonneg j0.le
      dsimp [y]
      omega
    rw [(rank_sign K j).1 j0.le, hy]
    have h := tails y (by omega)
    have h₀ := acc_le_one (m := m) (d := d) F (K - y)
    have h₁ := acc_nonneg (m := m) (d := d) F (K + (y + 1))
    have shrink : 1 + (↑(y + 1) : ℝ) / S ≤ 2 * (1 + (y : ℝ) / S) := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
      have inv : 1 / S ≤ 1 := (div_le_one S0).mpr hS
      linarith [div_nonneg (Nat.cast_nonneg y) S0.le]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (↑(y + 1) : ℝ) / S) shrink 6
    rw [mul_pow] at hp
    norm_num [Nat.cast_add] at hp ⊢
    calc
      _ ≤ acc m d F (K + (y + 1)) * (64 * (1 + (y : ℝ) / S) ^ 6) :=
        mul_le_mul_of_nonneg_left hp h₁
      _ ≤ 64 * C := by
        have le := mul_le_mul_of_nonneg_right
          (show acc m d F (K + (y + 1)) ≤
            acc m d F (K + (y + 1)) + (1 - acc m d F (K - y)) by linarith)
          (show 0 ≤ (1 + (y : ℝ) / S) ^ 6 by positivity)
        nlinarith only [le, h]

private theorem centred_score_increment {n m d K : ℕ} {c : Fin n → ℝ}
    (hc : Centred m c) (hdm : d + m ≤ n) (hm : 1 < m) (hN : 1 < n - m) (j : ℤ)
    (ki : K + j.natAbs ≤ m) (kd : K + j.natAbs ≤ d) (kj : j.natAbs ≤ K) :
    avg n m (fun σ => (lin c (chain m d σ (rank K j)) - lin c (chain m d σ K)) ^ 2) ≤
      normSq c * ((1 / (m : ℝ) + 1 / (n - m : ℕ)) * j.natAbs) := by
  let k : ℝ := j.natAbs
  let U := ∑ x ∈ inside n m, c x ^ 2
  let V := ∑ x ∈ (inside n m)ᶜ, c x ^ 2
  have hU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : normSq c = U + V := by
    unfold normSq
    exact split_sides _
  have comparison : k / m * U + k / (n - m : ℕ) * V ≤
      normSq c * ((1 / (m : ℝ) + 1 / (n - m : ℕ)) * k) := by
    rw [hnorm]
    have e₁ : 0 ≤ k / m * V := by dsimp [k]; positivity
    have e₂ : 0 ≤ k / (n - m : ℕ) * U := by dsimp [k]; positivity
    simp only [div_eq_mul_inv, one_mul] at e₁ e₂ ⊢
    linarith only [e₁, e₂]
  refine le_trans ?_ comparison
  by_cases hj : 0 ≤ j
  · rw [(rank_sign K j).1 hj]
    have H := chain_score_second_moment (by omega : m ≤ n) (Nat.le_add_right K j.natAbs) ki kd
      (by omega : d - K ≤ n - m) hm hN hc
    simpa [k, U, V] using H
  · rw [(rank_sign K j).2 (by omega)]
    have H := chain_score_second_moment (by omega : m ≤ n) (Nat.sub_le K j.natAbs)
      (by omega : K ≤ m) (by omega : K ≤ d) (by omega : d - (K - j.natAbs) ≤ n - m)
      hm hN hc
    rw [show K - (K - j.natAbs) = j.natAbs by omega] at H
    refine (avg_congr fun σ _ => ?_).le.trans H
    ring

set_option maxHeartbeats 1500000 in
/-- Replacing the weights and the centred direction scores on the actual
clipped chain in Lemma 61 costs at most a constant times
`S * (S * HH h m + √(S * (1/m + 1/(n-m))))` per unit direction norm. -/
theorem original_in_window {r : ℕ} (hr : 3 ≤ r) {A : ℝ} (hA : 1 ≤ A) :
    ∃ δ₁ C₁ C₂ : ℝ, 0 < δ₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∃ η₀ > 0,
      ∀ {n m d K t u L : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ →
      1 < m → 1 < n - m → ((r - 1) * L : ℕ) * HH h m ≤ A →
      ∀ {c : Fin n → ℝ}, Centred m c →
      let J := Ioc (-((r - 1) * L : ℕ) : ℤ) (L : ℤ)
      let S : ℝ := transition r m d K F δ₀
      |(∑ j ∈ J, (weight n d m (rank K j) / weight n d m K) *
          avg n m (fun σ =>
            (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) *
              lin c (chain m d σ (rank K j)))) -
        avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * lin c (chain m d σ K))| ≤
      C₁ * S * (C₂ * (S * HH h m) + √((1 / (m : ℝ) + 1 / (n - m : ℕ)) * S)) *
        √(normSq c) := by
  obtain ⟨δ₁, δ1, H⟩ := Cut.tails_poly hr
  obtain ⟨C, C0, tails⟩ := H A hA 6
  let D := 2000 * (r : ℝ) ^ 2 * A * Real.exp (2000 * r ^ 2 * A ^ 2)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have A0 : 0 < A := by linarith
  have D0 : 0 < D := by dsimp [D]; positivity
  refine ⟨δ₁, 4 * √(64 * C), D, δ1, by positivity, D0, ?_⟩
  intro δ₀ δ0 hδ
  obtain ⟨η₁, η1, ht⟩ := tails δ₀ 1 δ0 hδ one_pos le_rfl
  let η₀ := min η₁ (1 / (32 * r * A))
  refine ⟨η₀, lt_min η1 (by positivity), ?_⟩
  intro n m d K t u L h η F cut hη hm hN hL c hc
  let B : ℕ := (r - 1) * L
  let J := Ioc (-(B : ℤ)) (L : ℤ)
  let S : ℝ := transition r m d K F δ₀
  obtain ⟨_, hS, _, _, _, bound⟩ := ht cut (hη.trans (min_le_left _ _))
  have hS' : 1 ≤ S := by dsimp [S]; exact_mod_cast hS
  have ηA : 32 * (r : ℝ) * A * η ≤ 1 := by
    have h' := hη.trans (min_le_right η₁ (1 / (32 * r * A)))
    simpa only [mul_comm η] using (le_div_iff₀ (by positivity : 0 < 32 * (r : ℝ) * A)).mp h'
  have LJ : L ≤ B := by
    simpa [B] using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
  have absJ (j : ℤ) (hj : j ∈ J) : j.natAbs ≤ B := by
    have ⟨lo, hi⟩ := mem_Ioc.mp hj
    by_cases hh : 0 ≤ j
    · have e := Int.natAbs_of_nonneg hh
      omega
    · have e := Int.ofNat_natAbs_of_nonpos (show j ≤ 0 by omega)
      omega
  have localRank (j : ℤ) (hj : j ∈ J) : (j.natAbs : ℝ) * HH h m ≤ A :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast absJ j hj) cut.HH0.le) hL
  let W (j : ℤ) := weight n d m (rank K j) / weight n d m K
  let p (j : ℤ) (σ : Equiv.Perm (Fin n)) :=
    ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0
  let z (j : ℤ) (σ : Equiv.Perm (Fin n)) := lin c (chain m d σ (rank K j))
  let z₀ (σ : Equiv.Perm (Fin n)) := lin c (chain m d σ K)
  have hn : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _
  have sqEq := Real.sq_sqrt hn
  have H := in_window_pairing (m := m) J (B + 1) (fun j hj => Nat.lt_succ_of_le (absJ j hj)) W p z z₀
    hS' (mul_nonneg D0.le cut.HH0.le)
    (show 0 ≤ 1 / (m : ℝ) + 1 / (n - m : ℕ) by positivity)
    (by positivity : 0 ≤ 64 * C) (Real.sqrt_nonneg (normSq c))
  have hW (j : ℤ) (hj : j ∈ J) : |W j - 1| ≤ (D * HH h m) * j.natAbs := by
    have ha : rank K j = K + j.natAbs ∨ rank K j = K - j.natAbs := by
      rcases le_total 0 j with h0 | h0
      · exact .inl ((rank_sign K j).1 h0)
      · exact .inr ((rank_sign K j).2 h0)
    have w := (cut.weight_near hA ηA (localRank j hj) ha).2.2
    have eq : |W j - 1| = |weight n d m (rank K j) - weight n d m K| / weight n d m K := by
      dsimp [W]
      rw [div_sub_one cut.W0.ne', abs_div, abs_of_pos cut.W0]
    rw [eq, div_le_iff₀ cut.W0]
    simpa [D, mul_assoc] using w
  have hP (j : ℤ) (hj : j ∈ J) : avg n m (fun σ => (p j σ) ^ 2) ≤
      64 * C / (1 + (j.natAbs : ℝ) / S) ^ 6 := by
    apply shifted_defect_decay F hS' C0.le j
    intro y hy
    exact (bound y ((mul_le_mul_of_nonneg_right (by exact_mod_cast hy) cut.HH0.le).trans
      (localRank j hj))).1
  have hZ (j : ℤ) (_ : j ∈ J) : avg n m (fun σ => (z j σ) ^ 2) ≤ √(normSq c) ^ 2 := by
    rw [sqEq]
    exact chain_score_variance hm hN hc (rank K j)
  have hinc (j : ℤ) (hj : j ∈ J) :
      avg n m (fun σ => (z j σ - z₀ σ) ^ 2) ≤
        √(normSq c) ^ 2 * ((1 / (m : ℝ) + 1 / (n - m : ℕ)) * j.natAbs) := by
    rw [sqEq]
    obtain ⟨ki, kd, kj, _⟩ := cut.log_near hA ηA (localRank j hj)
    exact centred_score_increment hc cut.hdm hm hN j ki kd kj
  have rep := H hW hP hZ hinc
  have pair : (∑ j ∈ J, avg n m (fun σ => p j σ * z₀ σ)) =
      avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * z₀ σ) :=
    cutoff_pairing F z₀
  rw [pair] at rep
  change |(∑ j ∈ J, W j * avg n m (fun σ => p j σ * z j σ)) -
    avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * z₀ σ)| ≤ _
  refine rep.trans_eq ?_
  ring

end Last
