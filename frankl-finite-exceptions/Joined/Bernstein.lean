module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Joined.LastTools.Moments

@[expose] public section

universe u v w

open Finset
open LastTools

namespace WindowSlices

private theorem exp_le_one_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hz : ‖(x : ℂ)‖ ≤ 1 := by simpa using hx
  have h := Complex.norm_exp_sub_one_sub_id_le hz
  have hreal : |Real.exp x - 1 - x| ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact_mod_cast h
  linarith [le_abs_self (Real.exp x - 1 - x)]

/-- Exact exponential moment in paper 2.2. The bound is uniform in the sampling fraction. -/
theorem score_bernstein_mgf {α : Type u} [decAlpha : DecidableEq α] {M : Finset α} {k : ℕ}
    (hk : k ≤ M.card) {b : α → ℝ} (hb : ∑ i ∈ M, b i = 0)
    {B s : ℝ} (hB : ∀ i ∈ M, |b i| ≤ B) (hs : |s| * B ≤ 1) :
    smean M k (fun X => Real.exp (s * ∑ i ∈ X, b i)) ≤
      Real.exp (s ^ 2 * ((k : ℝ) / M.card * ∑ i ∈ M, b i ^ 2)) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · have hk0 : k = 0 := by simpa using hk
    subst k
    simp [smean]
  have hN : (0 : ℝ) < M.card := by exact_mod_cast card_pos.2 hM
  have hC : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk
  let v : ℝ := s ^ 2 * ∑ i ∈ M, b i ^ 2
  have hsum : ∑ i ∈ M, Real.exp (s * b i) ≤ (M.card : ℝ) + v := by
    calc
      _ ≤ ∑ i ∈ M, (1 + s * b i + s ^ 2 * b i ^ 2) := by
        refine sum_le_sum fun i hi => ?_
        have habs : |s * b i| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hB i hi) (abs_nonneg s)).trans hs
        simpa only [mul_pow] using exp_le_one_add_sq habs
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hb, ← mul_sum]
        simp [v]
  have hmean : (∑ i ∈ M, Real.exp (s * b i)) / M.card ≤ Real.exp (v / M.card) := by
    rw [div_le_iff₀ hN]
    calc
      _ ≤ (M.card : ℝ) + v := hsum
      _ = (v / M.card + 1) * M.card := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hN.le
  have he : smean M k (fun X => Real.exp (s * ∑ i ∈ X, b i)) =
      es M (fun i => Real.exp (s * b i)) k / M.card.choose k := by
    rw [smean_eq, es]
    congr 1
    exact sum_congr rfl fun X _ => by rw [mul_sum, Real.exp_sum]
  rw [he]
  calc
    _ ≤ ((∑ i ∈ M, Real.exp (s * b i)) / M.card) ^ k := by
      rw [div_le_iff₀ hC, mul_comm]
      exact es_le_choose (fun _ _ => (Real.exp_pos _).le) k
    _ ≤ Real.exp (v / M.card) ^ k :=
      pow_le_pow_left₀ (by positivity) hmean k
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      unfold v
      ring

/-- Two-sided Bernstein bound in paper 2.2, with the absolute constant 1/4. -/
theorem score_bernstein_tail {α : Type u} [decAlpha : DecidableEq α] {M : Finset α} {k : ℕ}
    (hk : k ≤ M.card) {b : α → ℝ} (hb : ∑ i ∈ M, b i = 0)
    {B y : ℝ} (hB : ∀ i ∈ M, |b i| ≤ B) (hy : 0 ≤ y) :
    let V := (k : ℝ) / M.card * ∑ i ∈ M, b i ^ 2
    sprob M k (fun X => y ≤ |∑ i ∈ X, b i|) ≤
      2 * Real.exp (-(1 / 4 : ℝ) * min (y ^ 2 / V) (y / B)) := by
  dsimp
  let V : ℝ := (k : ℝ) / M.card * ∑ i ∈ M, b i ^ 2
  change _ ≤ 2 * Real.exp (-(1 / 4 : ℝ) * min (y ^ 2 / V) (y / B))
  by_cases hy0 : y = 0
  · subst y
    simpa using (sprob_le_one hk (fun X => 0 ≤ |∑ i ∈ X, b i|)).trans (by norm_num)
  have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hV0 : 0 ≤ V := by unfold V; positivity
  by_cases hV : V = 0
  · have hbound : -(1 / 4 : ℝ) * min (y ^ 2 / V) (y / B) ≥ 0 := by
      rw [hV, div_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (min_le_left _ _)
    have h := Real.one_le_exp hbound
    linarith [sprob_le_one hk (fun X => y ≤ |∑ i ∈ X, b i|)]
  have hV' : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
  have hB' : 0 < B := by
    by_contra! h
    have hzero : ∑ i ∈ M, b i ^ 2 = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have : |b i| = 0 := le_antisymm ((hB i hi).trans h) (abs_nonneg _)
      simp [abs_eq_zero.mp this]
    exact hV (by simp [V, hzero])
  let s := min (y / (2 * V)) (1 / B)
  have hs : 0 ≤ s := le_min (by positivity) (by positivity)
  have hsB : |s| * B ≤ 1 := by
    rw [abs_of_nonneg hs, ← le_div_iff₀ hB']
    exact min_le_right _ _
  have hsV : s * V ≤ y / 2 := by
    have h := min_le_left (y / (2 * V)) (1 / B)
    dsimp [s]
    rw [show y / 2 = y / (2 * V) * V by field_simp]
    exact mul_le_mul_of_nonneg_right h hV0
  have hrate : s ^ 2 * V - s * y ≤ -(1 / 4 : ℝ) * min (y ^ 2 / V) (y / B) := by
    have hquad : s ^ 2 * V - s * y ≤ -(s * y / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hsV hs]
    apply hquad.trans
    rcases min_cases (y / (2 * V)) (1 / B) with ⟨hl, _⟩ | ⟨hr, _⟩
    · dsimp [s]
      rw [hl, show y / (2 * V) * y / 2 = (1 / 4 : ℝ) * (y ^ 2 / V) by ring]
      linarith [min_le_left (y ^ 2 / V) (y / B)]
    · dsimp [s]
      rw [hr, show 1 / B * y / 2 = (1 / 2 : ℝ) * (y / B) by ring]
      linarith [min_le_right (y ^ 2 / V) (y / B), show 0 ≤ y / B by positivity]
  have hside (t : ℝ) (ht : t ^ 2 = s ^ 2) (htB : |t| * B ≤ 1) :
      sprob M k (fun X => s * y ≤ t * ∑ i ∈ X, b i) ≤
        Real.exp (s ^ 2 * V - s * y) := by
    apply (sprob_le_of_le (f := fun X => Real.exp (t * ∑ i ∈ X, b i))
      (Real.exp_pos (s * y)) (fun _ _ _ => (Real.exp_pos _).le)
      (fun _ _ _ h => Real.exp_le_exp.mpr h)).trans
    rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have hm := score_bernstein_mgf hk hb hB htB
    change _ ≤ Real.exp (t ^ 2 * V) at hm
    convert hm using 2
    rw [ht]
    ring
  apply (sprob_mono (Q := fun X =>
      s * y ≤ s * ∑ i ∈ X, b i ∨ s * y ≤ (-s) * ∑ i ∈ X, b i) ?_).trans
  · apply (sprob_or_le _ _ _).trans
    have hpos := (hside s rfl hsB).trans (Real.exp_le_exp.mpr hrate)
    have hneg := (hside (-s) (by ring) (by simpa using hsB)).trans (Real.exp_le_exp.mpr hrate)
    linarith
  · intro X _ _ h
    rcases le_abs.mp h with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h hs)
    · exact Or.inr (by simpa [neg_mul, mul_neg] using mul_le_mul_of_nonneg_left h hs)

/-- The exact variance identity in paper 2.2 for a centred score. -/
theorem score_bernstein_variance {α : Type u} [decAlpha : DecidableEq α] {M : Finset α} {k : ℕ}
    (hk : k ≤ M.card) {b : α → ℝ} (hb : ∑ i ∈ M, b i = 0) :
    smean M k (fun X => (∑ i ∈ X, b i) ^ 2) =
      (k : ℝ) * (M.card - k) / (M.card * (M.card - 1)) * ∑ i ∈ M, b i ^ 2 := by
  simpa only [sq] using smean_mul hk hb b

end WindowSlices
