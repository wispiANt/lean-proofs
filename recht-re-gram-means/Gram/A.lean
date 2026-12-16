module

public import Gram.Middle
public import Gram.Short
public import Gram.Ranges

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
variable {n N m d : ℕ}

lemma sums_le (hm : 2 ≤ m) (hn : m ≤ n) (X : Fin n → Mat d)
    (ha : ∀ i, (X i).PosSemidef) :
    ‖gramSum X false m univ‖ ≤ (q m n * C m n) * ‖gramSum X true m univ‖ := by
  have h := family_le hm hn X ha
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (0:ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  rw [distinct,iid,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  conv_lhs at h => rw [q,div_eq_inv_mul,← mul_assoc,mul_assoc _ _ (_⁻¹),mul_inv_cancel₀ hd.ne',
    mul_one]
  rw [mul_left_comm (q m n*C m n)] at h
  exact le_of_mul_le_mul_left h (by positivity)

namespace Rare
open Strings.Pair

lemma normalized (s : Size N m) (hn : m ≤ n) (hl : 2*N ≤ n) :
    (1-q m n*C m n) * √N ≤ 25600000 * ((m:ℝ)^2/N) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin N × Bool) (β := Fin n) (by simpa [mul_comm] using hl)
  have hp : 0 < N := by exact_mod_cast s.pos
  have hc := range_C s.two hn
  have hq := mul_nonneg (q_range s.two hn).1.le (zero_le_one.trans hc.1)
  have h := (norm_lower s.params e hp m).trans
    ((sums_le s.two hn (A s.params m e) (psd s.params e)).trans
      (mul_le_mul_of_nonneg_left (norm_upper s.params e hp s.all_rows) hq))
  rw [mul_left_comm (q m n*C m n)] at h
  have he := le_of_mul_le_mul_left h (by positivity)
  have hd := mul_le_mul_of_nonneg_left s.bigD (sub_nonneg.mpr hc.2)
  unfold H at hd
  have ht := mul_le_of_le_one_left (show 0 ≤ (m:ℝ)^2/N by positivity) hc.2
  linarith

lemma pair_lower (hm : 2 ≤ m) (hn : m ≤ n) :
    (m:ℝ)^2/(4*n) ≤ pairs m n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold pairs
  field_simp
  nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm]

lemma small_collision (s : Size N m) (hl : 2*N ≤ n) (hu : n ≤ 3*N) :
    (m:ℝ)^2 / N ≤ 24*(1-q m n) := by
  have hn : m ≤ n := by have := s.mn; omega
  have hp := s.pos
  have hl' : (2:ℝ)*N ≤ n := by exact_mod_cast hl
  have hu' : (n:ℝ) ≤ 3*N := by exact_mod_cast hu
  have hn' : (0:ℝ) < n := by linarith
  have he : pairs m n ≤ 1 := by
    unfold pairs
    rw [div_le_one (by positivity)]
    nlinarith [s.small',s.mp]
  have h1 := (collisions hn).1
  rw [div_le_iff₀ (by have := pair_pos m n; positivity)] at h1
  have h2 : (m:ℝ)^2/N ≤ 12*((m:ℝ)^2/(4*n)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu' (sq_nonneg (m:ℝ))]
  have h3 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (q_range s.two hn).2.le)
  linarith [pair_lower s.two hn]

theorem short_A (s : Size N m) (hl : 2*N ≤ n) (hu : n ≤ 3*N) :
    delta m n ≤ 1300000000 * error m n := by
  have hn : m ≤ n := by have := s.mn; omega
  have hp := s.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := s.two; omega)
  have he : √n ≤ 2*√N := by
    have hu' : (n:ℝ) ≤ 3*N := by exact_mod_cast hu
    nlinarith [sq_sqrt hp.le,sq_sqrt hn'.le,sqrt_nonneg (N:ℝ)]
  have h := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (range_C s.two hn).2)
  have h1 := normalized s hn hl
  have h2 := small_collision s hl hu
  have h3 := sub_pos.mpr (q_range s.two hn).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ (m:ℝ)/n)) (by norm_num : (0:ℝ) ≤ 1300000000))
  rw [delta, ← div_eq_mul_inv, div_le_div_iff₀ h3 (by positivity)]
  linarith

lemma frequent (hm : 2 ≤ m) (hn : m ≤ n) (hs : n ≤ 786432*m^2) :
    (1:ℝ) ≤ 4000000*(1-q m n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (1:ℝ)/3145728 ≤ (m:ℝ)^2/(4*n) := by
    field_simp
    linarith [show (n:ℝ) ≤ 786432*m^2 by exact_mod_cast hs]
  have e := (collisions hn).1
  rw [div_le_iff₀ (by have := pair_pos m n; positivity)] at e
  have hi := h.trans (pair_lower hm hn)
  have hq := (q_range hm hn).1
  nlinarith [mul_le_mul_of_nonneg_right hi hq.le, (q_range hm hn).2]

end Rare

def K := 1300000000 + 4000000 * midConstant

/-- Uniform (A) over all lengths and label counts. -/
theorem A : ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    0 ≤ delta m n ∧ delta m n ≤ K * ((√n)⁻¹ + (m:ℝ)/n) := by
  have hp : 0 < midConstant := by unfold midConstant; positivity
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro m n hm hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 0 ≤ error m n := by unfold error; positivity
  refine ⟨(baseline hm hn).1.1, ?_⟩
  change delta m n ≤ K * error m n
  by_cases hl : n ≤ 6*m
  · exact (A_large hm hn hl).2.trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith : 6 ≤ K) he)
  by_cases hs : √n < 64*exp 52
  · refine (baseline hm hn).1.2.trans ?_
    have hk : √n ≤ K := by unfold K midConstant; unfold midConstant at hp; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by positivity : 0 ≤ (m:ℝ)/n)) (by unfold K; positivity : 0 ≤ K))
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact hk
  by_cases h : 262144*m^2 ≤ n/2
  · exact (Rare.short_A (N := n/2) ⟨hm,h⟩ (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_right (by unfold K; linarith) he)
  have hf := Rare.frequent hm hn (by omega)
  rw [delta, div_le_iff₀ (sub_pos.mpr (q_range hm hn).2)]
  refine (gap hm (by omega) (le_of_not_gt hs)).trans ?_
  have hi := mul_le_mul_of_nonneg_left hf (mul_nonneg hp.le he)
  unfold K
  linarith [mul_nonneg he (sub_nonneg.mpr (q_range hm hn).2.le)]
end Gram
