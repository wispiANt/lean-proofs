module

public import FixedProof.ModifiedCutoffComparison
public import FixedProof.Last.PredictB

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 1200000 in
/-- On the two actual clips, the fourth-moment bound and the normalized
score norm imply an arbitrarily small squared change in transition
units. The error threshold may depend on the fixed clipping parameter. -/
theorem score_clip_l2_small {r : ℕ} (hr : 3 ≤ r) {δ₀ δ C M ε : ℝ}
    (δ0 : 0 < δ₀) (hδ : 0 < δ) (δ1 : δ ≤ 1) (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ {n m t u d K L : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      (cut : Cut r n t u d m K h η F) → η ≤ η₀ →
      Frame r n t u d m K L → ⌊√(m : ℝ)⌋₊ ≤ L →
      ∀ {c : Fin n → ℝ}, Centred m c →
      (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1) →
      let T := (Test.scoreClip r m d K L (δ * √(m : ℝ)) c F cut.shifted cross).cut
      let U := cutoff r m d K ⌊√(m : ℝ)⌋₊ F
      let S : ℝ := transition r m d K F δ₀
      √(normSq c) ≤ C * S →
      avg n m (fun σ => (T σ : ℝ) ^ 4) ≤ M * S ^ 4 →
      avg n m (fun σ => (U σ : ℝ) ^ 4) ≤ M * S ^ 4 →
      avg n m (fun σ => ((T σ : ℝ) - U σ) ^ 2) ≤ ε * S ^ 2 := by
  let B := ⌈√(16 * M / ε)⌉₊ + 1
  have B1 : 1 ≤ B := by dsimp [B]; omega
  have B0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have big : 16 * M / ε ≤ (B : ℝ) ^ 2 := by
    apply (Real.sqrt_le_left B0.le).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈√(16 * M / ε)⌉₊ ≤ B by dsimp [B]; omega))
  let κ := min 1 (min (δ / (2 * B)) (δ * √(ε / 2) / (4 * B * (C + 1))))
  have κ0 : 0 < κ := lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨η₀, η0, trans⟩ := Cut.trans_spec hr δ0 κ0 (min_le_left _ _)
  refine ⟨η₀, η0, ?_⟩
  intro n m t u d K L h η F cut hη frame Llong c hc cross T U S hNorm momT momU
  let P := √(m : ℝ)
  let L₀ := ⌊P⌋₊
  let J := B * transition r m d K F δ₀
  obtain ⟨hS, _, scale, _⟩ := trans cut hη
  have S0 : 0 < S := by dsimp [S]; exact_mod_cast (by omega : 0 < transition r m d K F δ₀)
  have P0 : 0 < P := cut.P0
  have hJ : 0 < J := Nat.mul_pos (by omega) (by omega)
  have jEq : (J : ℝ) = (B : ℝ) * S := by dsimp [J, S]; push_cast; rfl
  have width : S / P ≤ κ := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left cut.P_le_HH S0.le).trans scale
  have central : (J : ℝ) ≤ δ * P / 2 := by
    have cap : κ ≤ δ / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have h := (div_le_div_iff₀ P0 (by positivity : 0 < 2 * (B : ℝ))).mp (width.trans cap)
    rw [jEq]
    nlinarith only [h]
  have small : (J : ℝ) ≤ P := central.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right δ1 P0.le, P0.le])
  have hJL₀ : J ≤ L₀ := (Nat.le_floor_iff P0.le).mpr small
  obtain ⟨hm, hN, _, _, _, _, _, _⟩ := cut.shares (by linarith only [cut.η1])
  have norm0 : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _
  have norm : normSq c ≤ (C * S) ^ 2 := (Real.sqrt_le_left (mul_nonneg hC S0.le)).mp hNorm
  have bound := score_clip_l2_comparison cut frame hm hN hc (show 0 < δ * P by positivity)
    cross hJ (hJL₀.trans Llong) hJL₀ central momT momU
  refine bound.trans ?_
  have main : 4 * (J : ℝ) ^ 2 * (normSq c / (δ * P / 2) ^ 2) ≤ (ε / 2) * S ^ 2 := by
    have Cκ : 4 * (B : ℝ) * C * κ ≤ δ * √(ε / 2) := by
      have cap : κ ≤ δ * √(ε / 2) / (4 * B * (C + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have v := (le_div_iff₀ (by positivity : 0 < 4 * (B : ℝ) * (C + 1))).mp cap
      nlinarith only [v, mul_nonneg B0.le κ0.le]
    have z := (mul_le_mul_of_nonneg_left width (show 0 ≤ 4 * (B : ℝ) * C by positivity)).trans Cκ
    have zz := pow_le_pow_left₀ (show 0 ≤ 4 * (B : ℝ) * C * (S / P) by positivity) z 2
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ε / 2)] at zz
    calc
      _ ≤ 4 * (J : ℝ) ^ 2 * ((C * S) ^ 2 / (δ * P / 2) ^ 2) := by gcongr
      _ = ((4 * (B : ℝ) * C * (S / P)) ^ 2 / δ ^ 2) * S ^ 2 := by
        rw [jEq]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [div_le_iff₀ (sq_pos_of_pos hδ)]
        linarith only [zz]
  have exterior : 8 * (M * S ^ 4) / (J : ℝ) ^ 2 ≤ (ε / 2) * S ^ 2 := by
    have budget := (div_le_iff₀ hε).mp big
    rw [div_le_iff₀ (by positivity : 0 < (J : ℝ) ^ 2), jEq, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right budget (show 0 ≤ S ^ 4 / 2 by positivity)]
  linarith only [main, exterior]

end Last
