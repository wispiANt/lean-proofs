module

public import FixedProof.CutLongWindow
public import FixedProof.Scores.Step
public import FixedProof.Scores.Bridge
public import FixedProof.Last.PredictB

@[expose] public section

open Finset

namespace Last

set_option maxHeartbeats 1100000 in
/-- The numerical assumptions of Proposition 60 hold at the long
clip. Both label populations use the same fixed density floor. -/
theorem Cut.composition_numbers {r n m t u d K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (rs : (r : ℝ) ^ 2 * η ≤ 1 / 16)
    (hL : 1 ≤ L) (room : 12 * r ^ 3 * L ≤ m) :
    let B := (r - 1) * L
    let R : ℤ := 2 * r * B + r + 3
    NumO r (IU n m).card (OV n m).card B L K ((d : ℤ) - K) (1 / (4 * r)) R := by
  intro B R
  let M : ℝ := m
  let N : ℝ := ↑(n - m)
  let E : ℝ := (d : ℝ) - K
  have r3 := cut.r3
  have r0 : (0 : ℝ) < r := by linarith
  have m0 := cut.m0'
  have n0 : 0 < N := by dsimp [N]; exact_mod_cast cut.N0
  have r1 : 1 ≤ r := by have := cut.hr; omega
  have LB : (r - 1) * L ≤ B := le_rfl
  have rK : r * K + 1 ≤ m := by have := cut.hm; have := cut.ht; omega
  have rE : ((n - m : ℕ) : ℤ) + 1 ≤ (r : ℤ) * ((d : ℤ) - K) := by
    have h : (m : ℤ) = t + r * K := by exact_mod_cast cut.hm
    have hu : (u : ℤ) + n = r * d := by exact_mod_cast cut.hu
    rw [Nat.cast_sub cut.mn]
    have t1 : (1 : ℤ) ≤ t := by exact_mod_cast cut.ht
    nlinarith only [h, hu, t1, (Nat.cast_nonneg u : (0 : ℤ) ≤ u)]
  obtain ⟨_, _, _, _, ki, ko, _, _⟩ := cut.shares (by linarith only [cut.η1])
  rw [Nat.cast_sub cut.hKd] at ko
  change |(K : ℝ) / M - 1 / r| ≤ 2 * η at ki
  change |E / N - 1 / r| ≤ 2 * η at ko
  have re : 2 * η ≤ 1 / (8 * (r : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have e := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ r by linarith) cut.η0.le
    have e' := mul_le_mul_of_nonneg_right e r0.le
    nlinarith only [rs, e']
  have loK : 7 * M / (8 * (r : ℝ)) ≤ K := by
    calc
      _ = (1 / (r : ℝ) - 1 / (8 * (r : ℝ))) * M := by field_simp; ring
      _ ≤ _ := by
        apply (le_div_iff₀ m0).mp
        linarith only [(abs_le.mp ki).1, re]
  have loE : 7 * N / (8 * (r : ℝ)) ≤ E := by
    calc
      _ = (1 / (r : ℝ) - 1 / (8 * (r : ℝ))) * N := by field_simp; ring
      _ ≤ _ := by
        apply (le_div_iff₀ n0).mp
        linarith only [(abs_le.mp ko).1, re]
  have Ehigh : ((r : ℝ) - 1) * E ≤ N - 7 * N / (8 * r) := by
    have b : ((r : ℝ) - 1) * 2 * η ≤ 1 / (8 * r) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have w := mul_nonneg cut.η0.le r0.le
      nlinarith only [w, rs]
    have d := (div_le_iff₀ n0).mp (show E / N ≤ (1 / (r : ℝ) + 2 * η) by
      linarith only [(abs_le.mp ko).2])
    have e := mul_le_mul_of_nonneg_left d (by linarith only [r3] : 0 ≤ (r : ℝ) - 1)
    have f := mul_le_mul_of_nonneg_right b n0.le
    have w : ((r : ℝ) - 1) * (1 / r) = 1 - 1 / r := by field_simp
    calc
      _ ≤ ((r : ℝ) - 1) * ((1 / r + 2 * η) * N) := e
      _ = (((r : ℝ) - 1) * (1 / r)) * N + ((r : ℝ) - 1) * 2 * η * N := by ring
      _ = (1 - 1 / (r : ℝ)) * N + ((r : ℝ) - 1) * 2 * η * N := by rw [w]
      _ ≤ (1 - 1 / (r : ℝ)) * N + (1 / (8 * (r : ℝ))) * N := by linarith only [f]
      _ = _ := by ring
  have MleN : 3 * M / 4 ≤ N := by
    have h := mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ 1 - η by linarith only [cut.η1]) m0.le
    change _ ≤ (1 - η) * m at h
    have h' := cut.hN
    rw [← Nat.cast_sub cut.mn] at h'
    linarith only [h, h']
  have room' : 12 * (r : ℝ) ^ 3 * L ≤ M := by dsimp [M]; exact_mod_cast room
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have castB : (B : ℝ) = ((r : ℝ) - 1) * L := by
    dsimp [B]; rw [Nat.cast_mul, Nat.cast_sub r1, Nat.cast_one]
  have sumR : (R : ℝ) + (B : ℝ) ≤ 3 * (r : ℝ) ^ 2 * L := by
    have z : (R : ℝ) = 2 * (r : ℝ) * B + r + 3 := by dsimp [R]; push_cast; rfl
    rw [z, castB]
    have hLL := mul_le_mul_of_nonneg_left hL' (show 0 ≤ (r : ℝ) + 3 by positivity)
    nlinarith only [hLL, mul_nonneg (show 0 ≤ (r : ℝ) ^ 2 by positivity) (Nat.cast_nonneg L),
      mul_nonneg (show 0 ≤ (r : ℝ) ^ 2 - 2 by nlinarith [r3]) (Nat.cast_nonneg L)]
  have RM : (R : ℝ) + (B : ℝ) ≤ M / (4 * (r : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right sumR (show 0 ≤ 4 * (r : ℝ) by positivity), room']
  have RN : (R : ℝ) + (B : ℝ) ≤ N / (3 * (r : ℝ)) := by
    refine RM.trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right MleN r0.le]
  let mR := M / (r : ℝ)
  let nR := N / (r : ℝ)
  have mR0 : 0 ≤ mR := by dsimp [mR]; positivity
  have nR0 : 0 ≤ nR := by dsimp [nR]; positivity
  have loKm : 7 / 8 * mR ≤ (K : ℝ) := by
    convert loK using 1
    dsimp [mR]; ring
  have loEn : 7 / 8 * nR ≤ E := by
    convert loE using 1
    dsimp [nR]; ring
  have hiEn : ((r : ℝ) - 1) * E ≤ N - 7 / 8 * nR := by
    convert Ehigh using 1
    dsimp [nR]; ring
  have Rm : (R : ℝ) + B ≤ mR / 4 := by
    convert RM using 1
    dsimp [mR]; ring
  have Rn : (R : ℝ) + B ≤ nR / 3 := by
    convert RN using 1
    dsimp [nR]; ring
  have mEquiv : 1 / (4 * (r : ℝ)) * M = mR / 4 := by dsimp [mR]; ring
  have nEquiv : 1 / (4 * (r : ℝ)) * N = nR / 4 := by dsimp [nR]; ring
  rw [card_IU cut.mn, card_OV cut.mn]
  refine ⟨⟨cut.hr, by positivity, by exact_mod_cast LB, le_rfl, by positivity, ?_, by exact_mod_cast rK,
    ?_, ?_, rE⟩, ?_, ?_⟩
  · push_cast
    change (1 / (4 * (r : ℝ))) * M + R + B ≤ K
    rw [mEquiv]
    linarith only [loKm, Rm, mR0]
  · have E₁ : (R : ℝ) + B ≤ (d : ℝ) - K := by change _ ≤ E; linarith only [loEn, Rn, nR0]
    exact_mod_cast E₁
  · have E₂ : ((r - 1 : ℕ) : ℝ) * ((d : ℝ) - K) + (R : ℝ) + (B : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub r1, Nat.cast_one]
      change ((r : ℝ) - 1) * E + R + B ≤ N
      linarith only [hiEn, Rn, nR0]
    exact_mod_cast E₂
  · push_cast
    change (1 / (4 * (r : ℝ))) * N + R + B ≤ E
    rw [nEquiv]
    linarith only [loEn, Rn, nR0]
  · push_cast
    change ((r : ℝ) - 1) * E + (1 / (4 * (r : ℝ))) * N + R + B ≤ N
    rw [nEquiv]
    linarith only [hiEn, Rn, nR0]

end Last
