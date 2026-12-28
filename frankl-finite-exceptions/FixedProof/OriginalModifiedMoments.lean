module

public import FixedProof.ClippedBoundary
public import FixedProof.ModifiedCutoffTails
public import FixedProof.ModifiedTest
public import FixedProof.Greedy.Point

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1400000 in
/-- Uniform-chain moments of the modified cutoff from Lemma 62(b).
The constants are independent of the clipping threshold throughout
the range allowed by that lemma. -/
theorem score_clip_uniform_moments {r : ℕ} (hr : 3 ≤ r) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ δ₁ M : ℝ, 0 < δ₁ ∧ 0 < M ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∃ η₀ > 0,
      ∀ {n m t u d K L : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      (cut : Cut r n t u d m K h η F) → η ≤ η₀ → h * √(m : ℝ) ≤ 1 →
      Frame r n t u d m K L →
      ∀ {c : Fin n → ℝ} {D : ℝ},
        Centred m c → 0 ≤ D → 4 * ((r : ℝ) - 1) * D ≤ √(m : ℝ) →
        (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1) →
        let S : ℝ := transition r m d K F δ₀
        √(normSq c) ≤ C * S →
        avg n m (fun σ => |((Test.scoreClip r m d K L D c F cut.shifted cross).cut σ : ℝ)| ^
          (k + 1)) ≤ M * S ^ (k + 1) := by
  obtain ⟨δ₁, δ1, H⟩ := Cut.tails_poly hr
  let q := k + 2
  have q2 : 2 ≤ q := by omega
  obtain ⟨G, G0, tails⟩ := H 2 (by norm_num) q
  let Q := (2 : ℝ) ^ q + (2 : ℝ) ^ (3 * q) * (4 * momC q) * C ^ q
  have Q0 : 0 < Q := by dsimp [Q]; have := momC_pos (q : ℝ); positivity
  have B0 : 0 < 2 * (G + Q) := by positivity
  refine ⟨δ₁, 2 * (k + 1) * (2 * (G + Q)), δ1, by positivity, ?_⟩
  intro δ₀ δ0 hδ
  obtain ⟨η₀, η0, tail⟩ := tails δ₀ 1 δ0 hδ one_pos le_rfl
  refine ⟨η₀, η0, ?_⟩
  intro n m t u d K L h η F cut hη hh frame c D hc hD hband cross S hnorm
  let P := √(m : ℝ)
  let b := (r : ℝ) - 1
  let B := (r - 1) * L
  let f := Test.scoreClip r m d K L D c F cut.shifted cross
  let Z (j : ℤ) (σ : Equiv.Perm (Fin n)) := lin c (chain m d σ (rank K j))
  let good (σ : Equiv.Perm (Fin n)) (j : ℤ) := f.acc j (chain m d σ (rank K j))
  have b1 : 1 ≤ b := by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [b]
    linarith
  obtain ⟨_, S1, _, _, _, pTail⟩ := tail cut hη
  have hS : 1 ≤ S := by dsimp [S]; exact_mod_cast S1
  have S0 : 0 < S := by linarith
  have bound (y : ℕ) (j : ℤ) (hjy : (y : ℝ) ≤ |(j : ℝ)|)
      (orig : y * HH h m ≤ 2 →
        (if j ≤ 0 then 1 - acc m d F (rank K j) else acc m d F (rank K j)) *
          (1 + y / S) ^ q ≤ G) :
      avg n m (fun σ => if ¬ (good σ j ↔ j ≤ 0) then 1 else 0) *
        (1 + y / S) ^ q ≤ G + Q := by
    let e := fun σ => (ind F (chain m d σ (rank K j)) - if j ≤ 0 then (1 : ℝ) else 0) ^ 2
    let p := fun σ => if (y : ℝ) / 2 ≤ |Z j σ| then (1 : ℝ) else 0
    let w := (1 + (y : ℝ) / S) ^ q
    have w0 : 0 ≤ w := by positivity
    have score := score_tail_normalized (d := d) hc (rank K j) q q2 S0 hC (Nat.cast_nonneg y) hnorm
    change avg n m p * w ≤ Q at score
    have layer : avg n m (fun σ => if ¬ (good σ j ↔ j ≤ 0) then 1 else 0) ≤
        (if |(j : ℝ)| ≤ P then avg n m e else 0) + avg n m p := by
      have eq : avg n m (fun σ => if |(j : ℝ)| ≤ P then e σ else 0) =
          if |(j : ℝ)| ≤ P then avg n m e else 0 := by
        split_ifs <;> simp
      rw [← eq, ← avg_add]
      apply avg_mono
      intro σ _
      by_cases bad : ¬ (good σ j ↔ j ≤ 0)
      · rw [ite_eq_left bad]
        have hbad : ¬ (Curved.accept b D ((j : ℝ) - Z j σ) (chain m d σ (rank K j) ∈ F) ↔
            (j : ℝ) ≤ 0) := by
          simpa only [good, f, Test.scoreClip, b, Z, Int.cast_nonpos] using bad
        rcases clipped_discrepancy b1 hD hband hbad with ⟨central, origbad⟩ | hs
        · rw [ite_eq_left central]
          have e1 : e σ = 1 := by
            dsimp [e, ind]
            have e' : ¬ (chain m d σ (rank K j) ∈ F ↔ j ≤ 0) := by
              simpa only [Int.cast_nonpos] using origbad
            by_cases hF : chain m d σ (rank K j) ∈ F <;> by_cases hj : j ≤ 0
            · exact (e' ⟨fun _ => hj, fun _ => hF⟩).elim
            · simp [hF, hj]
            · simp [hF, hj]
            · exact (e' ⟨fun h => (hF h).elim, fun h => (hj h).elim⟩).elim
          rw [e1]
          have p0 : 0 ≤ p σ := by dsimp [p]; split_ifs <;> norm_num
          exact le_add_of_nonneg_right p0
        · have sel : (y : ℝ) / 2 ≤ |Z j σ| := by linarith only [hjy, hs]
          have p1 : p σ = 1 := ite_eq_left sel
          rw [p1]
          exact le_add_of_nonneg_left (by split_ifs <;> positivity)
      · rw [ite_eq_right bad]
        have p0 : 0 ≤ p σ := by dsimp [p]; split_ifs <;> norm_num
        exact add_nonneg (by split_ifs <;> positivity) p0
    have origin : (if |(j : ℝ)| ≤ P then avg n m e else 0) * w ≤ G := by
      split_ifs with central
      · have yp : (y : ℝ) ≤ P := hjy.trans central
        have ph : P * HH h m ≤ 2 := by
          change P * (h + 1 / P) ≤ 2
          rw [mul_add, mul_one_div, div_self cut.P0.ne', mul_comm P h]
          linarith only [hh]
        have localBound := (mul_le_mul_of_nonneg_right yp cut.HH0.le).trans ph
        simpa only [w, e, rank_defect_sq] using orig localBound
      · simp only [zero_mul]
        exact G0.le
    exact (mul_le_mul_of_nonneg_right layer w0).trans (by rw [add_mul]; exact add_le_add origin score)
  have nest (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m)
      (j : ℤ) (hj₁ : -(B : ℤ) < j - 1) (hj₂ : j ≤ L) (hj : good σ j) :
      good σ (j - 1) := f.acc_pred frame hσ (by omega) hj₂ hj
  have res := modified_moment_of_boundary good nest (M := max B L) le_rfl hS B0.le k
  apply res
  intro y _
  have pos := bound y ((y : ℤ) + 1) (by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg (by positivity)]
    linarith) (by
      intro hy
      rw [ite_eq_right (show ¬ (y : ℤ) + 1 ≤ 0 by omega),
        show (y : ℤ) + 1 = ((y + 1 : ℕ) : ℤ) by push_cast; ring,
        rank_nat]
      exact (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (sub_nonneg.mpr (acc_le_one F (K - y)))) (by positivity)).trans
          (pTail y hy).1)
  have neg := bound y (-(y : ℤ)) (by simp) (by
    intro hy
    rw [ite_eq_left (show -(y : ℤ) ≤ 0 by omega), rank_neg]
    exact (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (acc_nonneg F (K + (y + 1)))) (by positivity)).trans
        (pTail y hy).1)
  rw [add_mul]
  refine (add_le_add ?_ ?_).trans (show (G + Q) + (G + Q) ≤ 2 * (G + Q) by ring_nf; rfl)
  · refine (mul_le_mul_of_nonneg_right (avg_mono fun σ _ => ?_) (by positivity)).trans pos
    by_cases h : good σ ((y : ℤ) + 1)
    · rw [ite_eq_left (show ¬ (good σ ((y : ℤ) + 1) ↔ (y : ℤ) + 1 ≤ 0) from
        fun e => by have := e.mp h; omega)]
      split_ifs <;> norm_num
    · simp [h]
  · refine (mul_le_mul_of_nonneg_right (avg_mono fun σ _ => ?_) (by positivity)).trans neg
    by_cases h : good σ (-(y : ℤ))
    · simp [h]
    · rw [ite_eq_left (show ¬ (good σ (-(y : ℤ)) ↔ -(y : ℤ) ≤ 0) from
        fun e => h (e.mpr (by omega)))]
      split_ifs <;> norm_num

end Last
