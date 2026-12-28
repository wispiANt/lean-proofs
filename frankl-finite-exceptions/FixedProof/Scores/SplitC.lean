module

public import FixedProof.Scores.SplitB

@[expose] public section

/-! **Lemma 42** (split scores) on two label sets, with explicit errors in mean square over the first group. -/
open Finset MeasureTheory LastTools

namespace Last.Sc
variable {α : Type*} [DecidableEq α] {g g1 g2 : ℝ → ℝ} {B₁ B₂ B₃ : ℝ}

theorem smean_four {U : Finset α} {k : ℕ} (hk : k ≤ U.card) {c : α → ℝ} (hc : ∑ x ∈ U, c x = 0) :
    smean U k (fun X => (∑ x ∈ X, c x) ^ 4) ≤ 3 * (∑ x ∈ U, c x ^ 2) ^ 2 := by
  have triv : (∀ X ⊆ U, X.card = k → ∑ x ∈ X, c x = 0) → smean U k (fun X => (∑ x ∈ X, c x) ^ 4) ≤ 3 * (∑ x ∈ U, c x ^ 2) ^ 2 := fun h => by
    rw [smean_congr (g := fun _ => 0) fun X h1 h2 => by rw [h X h1 h2, zero_pow four_ne_zero], smean_const hk]; positivity
  rcases Nat.eq_zero_or_pos k with rfl | h1
  · exact triv fun X _ hX => by rw [card_eq_zero.mp hX, sum_empty]
  rcases hk.eq_or_lt with h2 | h2
  · exact triv fun X hX hX' => by rw [eq_of_subset_of_card_le hX (by omega), hc]
  refine (smean_pow_four h1 h2 hc).trans ?_
  have := vfac_le h1 h2
  calc _ ≤ 6 * (1 / 2) * (∑ x ∈ U, c x ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- the numbers of one side: `M` free labels, `p` of them in the second group -/
structure Share (u k p : ℕ) (θ ω ϱ R : ℝ) : Prop where
  ku : k < u
  pk : p ≤ u - k
  mean : |(p : ℝ) / (u - k : ℕ) - θ| ≤ ϱ
  var : |(p : ℝ) * ((u - k : ℕ) - p) / ((u - k : ℕ) * ((u - k : ℕ) - 1)) * ((u - k : ℕ) / u) - ω| ≤ ϱ
  size : (u : ℝ) ≤ R * (u - k : ℕ)

/-- conditional mean and variance of one side, given the first group `X` -/
theorem side_cond {U X : Finset α} {k p : ℕ} {θ ω ϱ R : ℝ} (s : Share U.card k p θ ω ϱ R) (hX : X ⊆ U) (hk : X.card = k) {c : α → ℝ} (hc : ∑ x ∈ U, c x = 0) :
    |p * mu (U \ X) c + θ * ∑ x ∈ X, c x| ≤ ϱ * |∑ x ∈ X, c x| ∧
    |vfac (U \ X) p * ss (U \ X) c - ω * ∑ x ∈ U, c x ^ 2| ≤
      |∑ x ∈ X, (c x ^ 2 - (∑ x ∈ U, c x ^ 2) / U.card)| + ϱ * ∑ x ∈ U, c x ^ 2 + (∑ x ∈ X, c x) ^ 2 / (U.card - k : ℕ) := by
  have cM : (U \ X).card = U.card - k := by rw [card_sdiff_of_subset hX, hk]
  have hM : (0 : ℝ) < (U.card - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt s.ku
  have hU : (0 : ℝ) < U.card := by exact_mod_cast (Nat.zero_le _).trans_lt s.ku
  have kU : ((U.card - k : ℕ) : ℝ) = U.card - k := Nat.cast_sub s.ku.le
  set y := ∑ x ∈ X, c x
  set Q := ∑ x ∈ U, c x ^ 2
  have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hy : ∑ x ∈ U \ X, c x = -y := by have := sum_sdiff hX (f := c); rw [hc] at this; linarith
  have hq : ∑ x ∈ U \ X, c x ^ 2 = Q - ∑ x ∈ X, c x ^ 2 := by have := sum_sdiff hX (f := fun x => c x ^ 2); linarith
  constructor
  · have e : (p : ℝ) * mu (U \ X) c + θ * y = -((p : ℝ) / (U.card - k : ℕ) - θ) * y := by unfold mu; rw [hy, cM]; ring
    rw [e, abs_mul, abs_neg]; gcongr; exact s.mean
  · obtain ⟨v0, v1⟩ := vfac_01 (M := U \ X) (k := p) (by rw [cM]; exact s.pk)
    have hv : vfac (U \ X) p = (p : ℝ) * ((U.card - k : ℕ) - p) / ((U.card - k : ℕ) * ((U.card - k : ℕ) - 1)) := by unfold vfac; rw [cM]
    have hvar := s.var
    rw [← hv] at hvar
    set w := vfac (U \ X) p
    have hf : ∑ x ∈ X, (c x ^ 2 - Q / U.card) = ∑ x ∈ X, c x ^ 2 - k * (Q / U.card) := by rw [sum_sub_distrib, sum_const, hk, nsmul_eq_mul]
    have hs : ss (U \ X) c = (U.card - k : ℕ) / U.card * Q - ∑ x ∈ X, (c x ^ 2 - Q / U.card) - y ^ 2 / (U.card - k : ℕ) := by
      rw [ss_eq, hq, hf, mu, hy, cM, kU]
      rw [kU] at hM
      field_simp; ring
    set f := ∑ x ∈ X, (c x ^ 2 - Q / U.card)
    have z0 : 0 ≤ y ^ 2 / (U.card - k : ℕ) := by positivity
    have e : w * ss (U \ X) c - ω * Q = (w * ((U.card - k : ℕ) / U.card) - ω) * Q - w * f - w * (y ^ 2 / (U.card - k : ℕ)) := by rw [hs]; ring
    rw [e]
    have a1 : |(w * ((U.card - k : ℕ) / U.card) - ω) * Q| ≤ ϱ * Q := by rw [abs_mul, abs_of_nonneg Q0]; gcongr
    have a2 : |w * f| ≤ |f| := by rw [abs_mul, abs_of_nonneg v0]; exact mul_le_of_le_one_left (abs_nonneg _) v1
    have a3 : |w * (y ^ 2 / (U.card - k : ℕ))| ≤ y ^ 2 / (U.card - k : ℕ) := by
      rw [abs_mul, abs_of_nonneg v0, abs_of_nonneg z0]; exact mul_le_of_le_one_left z0 v1
    have b1 := abs_sub ((w * ((U.card - k : ℕ) / U.card) - ω) * Q - w * f) (w * (y ^ 2 / (U.card - k : ℕ)))
    have b2 := abs_sub ((w * ((U.card - k : ℕ) / U.card) - ω) * Q) (w * f)
    linarith

/-- the mean squares of the three errors of one side -/
theorem side_moments {U : Finset α} {k p : ℕ} {θ ω ϱ R : ℝ} (s : Share U.card k p θ ω ϱ R) (hR : 0 ≤ R) {c : α → ℝ} (hc : ∑ x ∈ U, c x = 0) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ x ∈ U, |c x| ≤ a) :
    smean U k (fun X => (∑ x ∈ X, c x) ^ 2) ≤ ∑ x ∈ U, c x ^ 2 ∧
    smean U k (fun X => (∑ x ∈ X, (c x ^ 2 - (∑ x ∈ U, c x ^ 2) / U.card)) ^ 2) ≤ a ^ 2 * ∑ x ∈ U, c x ^ 2 ∧
    smean U k (fun X => ((∑ x ∈ X, c x) ^ 2 / (U.card - k : ℕ)) ^ 2) ≤ 3 * R * a ^ 2 * ∑ x ∈ U, c x ^ 2 := by
  have hk := s.ku.le
  have hM : (1 : ℝ) ≤ (U.card - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt s.ku
  have hU : (0 : ℝ) < U.card := by exact_mod_cast (Nat.zero_le _).trans_lt s.ku
  obtain ⟨v0, v1⟩ := vfac_01 hk
  set Q := ∑ x ∈ U, c x ^ 2 with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have sq_a : ∀ x ∈ U, c x ^ 2 ≤ a ^ 2 := fun x hx => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
  have Qa : Q ≤ U.card * a ^ 2 := (sum_le_sum sq_a).trans_eq (by rw [sum_const, nsmul_eq_mul])
  refine ⟨by rw [smean_sq' hk hc]; exact mul_le_of_le_one_left Q0 v1, ?_, ?_⟩
  · have h0 : ∑ x ∈ U, (c x ^ 2 - Q / U.card) = 0 := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hQ]; field_simp; ring
    rw [smean_sq' hk h0]
    refine (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) v1).trans ?_
    have h1 : ∑ x ∈ U, (c x ^ 2 - Q / U.card) ^ 2 = ∑ x ∈ U, (c x ^ 2) ^ 2 - U.card * (Q / U.card) ^ 2 := by
      have := ss_eq U fun x => c x ^ 2
      unfold ss mu at this; exact this
    rw [h1]
    have h2 : ∑ x ∈ U, (c x ^ 2) ^ 2 ≤ a ^ 2 * Q := by
      rw [hQ, mul_sum]; exact sum_le_sum fun x hx => by rw [sq (c x ^ 2)]; exact mul_le_mul_of_nonneg_right (sq_a x hx) (sq_nonneg _)
    have : 0 ≤ (U.card : ℝ) * (Q / U.card) ^ 2 := by positivity
    linarith
  · have e : (fun X : Finset α => ((∑ x ∈ X, c x) ^ 2 / ((U.card - k : ℕ) : ℝ)) ^ 2) = fun X => 1 / ((U.card - k : ℕ) : ℝ) ^ 2 * (∑ x ∈ X, c x) ^ 4 := by
      ext X; ring
    rw [e, smean_mul_left]
    set M : ℝ := ((U.card - k : ℕ) : ℝ)
    have M0 : 0 < M := by linarith
    have h1 : Q ≤ R * M * a ^ 2 := Qa.trans (by gcongr; exact s.size)
    calc _ ≤ 1 / M ^ 2 * (3 * Q ^ 2) := by gcongr; exact smean_four hk hc
      _ = 1 / M ^ 2 * (3 * Q * Q) := by ring
      _ ≤ 1 / M ^ 2 * (3 * (R * M * a ^ 2) * Q) := by gcongr
      _ = 1 / M * (3 * R * a ^ 2 * Q) := by field_simp
      _ ≤ 1 * (3 * R * a ^ 2 * Q) := by gcongr; rw [div_le_one M0]; exact hM
      _ = _ := one_mul _

theorem sq_sum8 (x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) ^ 2 ≤
    8 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2 + x8 ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 8))) (f := ![x1, x2, x3, x4, x5, x6, x7, x8])
  simpa [Fin.sum_univ_eight] using h

end Last.Sc
