module

public import TailUniform

@[expose] public section

/-! Extra early terms from the large-rank argument. A common geometric majorant
works from j = 2 on both sides, since 1.45/(j+1) < 1/2. -/

open Set Real
noncomputable section
namespace TwoColours.Tail
open Entropy

private def extraCost : ℕ → ℝ
  | 0 => 0
  | 1 => 0.714
  | k+2 => 0.0167 * (1/2)^k

private lemma extraSum (n : ℕ) :
    (∑ j ∈ Finset.range n, extraCost j) ≤ 0.7474 := by
  match n with
  | 0 => norm_num
  | 1 => norm_num [extraCost]
  | k+2 =>
    have hs : (∑ j ∈ Finset.range k, (1/2:ℝ)^j) ≤ 2 := by
      have h := geom_sum_mul (1/2:ℝ) k
      linarith [show (0:ℝ) ≤ (1/2:ℝ)^k by positivity]
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [extraCost,← Finset.mul_sum]
    linarith

private lemma extraFact {x B : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 1.45) (hb' : B*x^2 ≤ 0.0334) (k : ℕ) :
    B*(x^(k+2)/(k+2).factorial) ≤ 0.0167 * (1/2)^k := by
  induction k with
  | zero =>
    norm_num [Nat.factorial]
    linarith
  | succ k ih =>
    have ht : x/(↑(k+2+1:ℕ):ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show k+1+2 = k+2+1 by omega,pow_succ,Nat.factorial_succ,Nat.cast_mul,pow_succ (1/2:ℝ),← mul_assoc (0.0167:ℝ)]
    refine le_trans (le_of_eq ?_) (mul_le_mul ih ht (by positivity) (by positivity))
    ring

variable {r : ℕ} {C : Clock r} {L : ℝ} {dh dy m : ℝ → ℝ}
  {v p : ℝ}

private lemma extraHigh (hr : 29929 ≤ r) (hl : 173 ≤ L)
    (s : SmoothClock C dh dy m) (h : Shape C (clockRate C) (cut C)) (u : Uniform C m L)
    {k : ℕ} (hj : k+2 < r-1) (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (hle : v ≤ p) :
    clockRate C p * singleW C (k+2) p * singleT C dh m (k+2) v ≤ extraCost (k+2) := by
  have hl0 : 0 < L := by linarith
  have hr' : (29929:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hb := s.scale_nn 1 hv
  have hc := h.nn p hp
  have hx : 0 ≤ x C p := mul_nonneg (by positivity) (eta_nn C hp)
  refine (h.extra_moment s hj hv hp hle).trans ?_
  rw [mul_min_of_nonneg _ _ (mul_nonneg hb hc)]
  by_cases hleft : v < 1/2
  · have hu := u.left v ⟨hv.1,hleft⟩
    rcases u.cases p hp with ht|⟨ht,hx'⟩
    · apply min_le_of_left_le
      have hd : 8.5/L ≤ 0.04914 := (div_le_iff₀ hl0).mpr (by linarith)
      calc
        _ = scaleB C m 1 v * exp (x C v) * clockRate C p / 2^(k+2) := by unfold x; ring
        _ ≤ 0.04914 * 1.12 / 2^(k+2) := div_le_div_of_nonneg_right
          (mul_le_mul (hu.2.1.trans hd) ht hc (by norm_num)) (by positivity)
        _ ≤ extraCost (k+2) := by
          rw [extraCost,div_pow,one_pow,pow_add]
          field_simp
          norm_num
    · apply min_le_of_right_le
      refine extraFact hx hx' ?_ k
      rw [mul_assoc]
      have hd : 2/(L+1) ≤ 0.0115 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact (mul_le_mul (hu.1.trans hd) ht (by positivity) (by norm_num)).trans (by norm_num)
  · have hv' : 1/2 ≤ v := le_of_not_gt hleft
    have h1 := (u.right v ⟨hv',hv.2⟩).1
    have h2 := (u.right p ⟨hv'.trans hle,hp.2⟩).2.2
    have h3 : x C p ≤ 0.001 := h2.1.trans ((div_le_iff₀ hr0).mpr (by linarith))
    have h4 : scaleB C m 1 v ≤ 1 := by
      have : 9/(r:ℝ) ≤ 1 := (div_le_iff₀ hr0).mpr (by linarith)
      linarith
    apply min_le_of_right_le
    refine extraFact hx (by linarith) ?_ k
    rw [sq, mul_assoc,← mul_assoc (clockRate C p)]
    have h5 := mul_le_mul h2.2 h3 hx (by norm_num)
    exact (mul_le_mul h4 h5 (by positivity) (by norm_num)).trans (by norm_num)

theorem extra (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
    (s : SmoothClock C dh dy m) (h : Shape C (clockRate C) (cut C)) (u : Uniform C m L) :
    ∃ D : ℕ → ℝ, (∀ j < r-1, 0 ≤ D j ∧ ∀ v ∈ Ioo (0:ℝ) 1, ∀ p ∈ Ioo (0:ℝ) 1, v ≤ p →
      cut C j p ^ (r-1-j) < (1-C.h v)^(r-1-j) →
        clockRate C p * singleW C j p * singleT C dh m j v ≤ D j) ∧
      (∑ j ∈ Finset.range (r-1), D j) ≤ 0.7474 := by
  refine ⟨extraCost,?_,extraSum _⟩
  intro j hj
  constructor
  · unfold extraCost
    split <;> positivity
  intro v hv p hp hle hcut
  have hno {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hz : cut C j p = 1-C.h a) : a > v := by
    by_contra! h'
    rw [hz] at hcut
    exact (not_lt_of_ge (pow_le_pow_left₀ (survival_nn C (Ioo_subset_Icc_self hv))
      (sub_le_sub_left (C.hm ha (Ioo_subset_Icc_self hv) h') 1) _)) hcut
  match j with
  | 0 =>
    exact False.elim (not_lt_of_ge hv.1.le (hno (a := 0) (by simp) (by simp [cut])))
  | 1 =>
    have hv' : v < 1/2 := (hno (a := min p (1/2))
      ⟨le_min hp.1.le (by norm_num),(min_le_left _ _).trans hp.2.le⟩
      (by simp [cut])).trans_le (min_le_right _ _)
    have hl0 : 0 < L := by
      have ht : 0 < L^2 := by rw [he]; exact_mod_cast (show 0 < r by omega)
      exact (sq_pos_iff.mp ht).lt_or_gt.resolve_left (by linarith)
    have hb := s.scale_nn 1 hv
    have hc := h.nn p hp
    have hx : 0 ≤ x C p := mul_nonneg (by positivity) (eta_nn C hp)
    refine (h.extra_moment s hj hv hp hle).trans ?_
    rw [mul_min_of_nonneg _ _ (mul_nonneg hb hc)]
    apply min_le_of_right_le
    rw [pow_one,Nat.factorial_one,Nat.cast_one,div_one,mul_assoc]
    exact (mul_le_mul (u.left v ⟨hv.1,hv'⟩).1 (u.rx p hp)
      (mul_nonneg hc hx) (by positivity)).trans_eq (by rw [extraCost]; field_simp; ring)
  | k+2 => exact extraHigh hr hl s h u hj hv hp hle

end TwoColours.Tail
