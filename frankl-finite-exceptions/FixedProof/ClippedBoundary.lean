module

public import FixedProof.OriginalInWindow
public import FixedProof.ModifiedTails
public import FixedProof.ChainScoreMoments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Last

private theorem new_discrepancy {b D j Z : ℝ} {f : Prop}
    (hb : 0 ≤ b) (hD : 0 ≤ D)
    (base : f ↔ j ≤ 0) (bad : ¬ (Curved.accept b D (j - Z) f ↔ j ≤ 0)) :
    |j| ≤ |Z| := by
  have hbd := mul_nonneg hb hD
  by_cases h : j ≤ 0
  · have hn : ¬ Curved.accept b D (j - Z) f := fun a => bad ⟨fun _ => h, fun _ => a⟩
    have cut : D < j - Z := by
      by_contra! h'
      exact hn ⟨h', .inr (base.mpr h)⟩
    rw [abs_of_nonpos h]
    exact (show -j ≤ -Z by linarith).trans (neg_le_abs Z)
  · have yes : Curved.accept b D (j - Z) f := by
      by_contra hn
      exact bad ⟨fun ha => False.elim (hn ha), fun hj => False.elim (h hj)⟩
    have low := yes.2.resolve_right (fun hf => h (base.mp hf))
    rw [abs_of_pos (lt_of_not_ge h)]
    exact (show j ≤ Z by linarith).trans (le_abs_self Z)

/-- Every discrepancy of the clipped decision on a central layer is
charged either to the original family or to a score of at least the
absolute offset. Far out, the score alone pays for the discrepancy. -/
theorem clipped_discrepancy {b D P j Z : ℝ} {f : Prop}
    (hb : 1 ≤ b) (hD : 0 ≤ D) (hband : 4 * b * D ≤ P)
    (bad : ¬ (Curved.accept b D (j - Z) f ↔ j ≤ 0)) :
    (|j| ≤ P ∧ ¬ (f ↔ j ≤ 0)) ∨ |j| / 2 ≤ |Z| := by
  rcases le_or_gt |j| P with hj | hj
  · by_cases orig : f ↔ j ≤ 0
    · exact .inr ((half_le_self (abs_nonneg j)).trans (new_discrepancy (by linarith) hD orig bad))
    · exact .inl ⟨hj, orig⟩
  · exact .inr (Curved.modified_tail_outside_band hb hD (hband.trans hj.le) bad)

set_option maxHeartbeats 1000000 in
/-- Fixed-rank Markov bound in the normalized tail units used for
the modified cutoff. It includes the central rank, where the
unweighted probability estimate is used. -/
theorem score_tail_normalized {n m d : ℕ} {c : Fin n → ℝ}
    (hc : Centred m c) (k q : ℕ) (hq : 2 ≤ q)
    {S C y : ℝ} (hS : 0 < S) (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hnorm : √(normSq c) ≤ C * S) :
    avg n m (fun σ => if y / 2 ≤ |lin c (chain m d σ k)| then 1 else 0) *
      (1 + y / S) ^ q ≤
      2 ^ q + (2 : ℝ) ^ (3 * q) * (4 * momC q) * C ^ q := by
  let p := fun (σ : Equiv.Perm (Fin n)) =>
    if y / 2 ≤ |lin c (chain m d σ k)| then (1 : ℝ) else 0
  have shape : 0 ≤ 1 + y / S := by positivity
  have Cq : 0 ≤ (2 : ℝ) ^ (3 * q) * (4 * momC q) * C ^ q := by
    have := momC_pos (q : ℝ)
    positivity
  by_cases hs : y ≤ S
  · have havg : avg n m p ≤ 1 := by
      rw [← avg_const (n := n) (m := m) 1]
      apply avg_mono
      intro σ _
      dsimp [p]
      split_ifs <;> norm_num
    have hx : 1 + y / S ≤ 2 := by linarith only [(div_le_one hS).mpr hs]
    calc
      _ ≤ 1 * 2 ^ q :=
        mul_le_mul havg (pow_le_pow_left₀ shape hx q) (pow_nonneg shape _) zero_le_one
      _ ≤ _ := by linarith
  · have hs' : S ≤ y := le_of_lt (lt_of_not_ge hs)
    have hh : 1 + y / S ≤ 2 * (y / S) := by linarith only [(show 1 ≤ y / S from (le_div_iff₀ hS).mpr (by simpa using hs'))]
    have pBound : avg n m p * (y / 2) ^ q ≤
        avg n m (fun σ => |lin c (chain m d σ k)| ^ q) := by
      rw [mul_comm, ← avg_mul]
      apply avg_mono
      intro σ _
      dsimp [p]
      split_ifs with h
      · simpa only [mul_one] using pow_le_pow_left₀ (by positivity) h q
      · rw [mul_zero]
        positivity
    have normBound := chain_score_moment hc (d := d) k q hq
    have upper := normBound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm q)
      (by have := momC_pos (q : ℝ); positivity))
    have eq : (2 * (y / S)) ^ q = (y / 2) ^ q * (4 / S) ^ q := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      _ ≤ avg n m p * (2 * (y / S)) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ shape hh q)
          (avg_nonneg fun σ _ => by dsimp [p]; split_ifs <;> norm_num)
      _ = (avg n m p * (y / 2) ^ q) * (4 / S) ^ q := by rw [eq, mul_assoc]
      _ ≤ ((2 : ℝ) ^ q * (4 * momC q) * (C * S) ^ q) * (4 / S) ^ q :=
        mul_le_mul_of_nonneg_right (pBound.trans upper) (by positivity)
      _ = (2 : ℝ) ^ (3 * q) * (4 * momC q) * C ^ q := by
        rw [pow_mul, mul_assoc, ← mul_pow]
        rw [show C * S * (4 / S) = 4 * C by field_simp]
        rw [mul_pow, show (2 : ℝ) ^ 3 = 2 * 4 by norm_num, mul_pow]
        ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Last
