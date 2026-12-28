module

public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.Recover.Classes
public import Joined.Recover.HitCounts

@[expose] public section

open Finset

namespace Window.Recover

theorem centeredAtWidth_zero (a : Parameters) (X : Row a.n) (j : ℕ)
    (hr : 0 < a.r) (hj : prefixCount (width a j) X = j) :
    centeredAtWidth a X (width a j) = 0 := by
  rw [centeredAtWidth, hj, width]
  have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast
  field_simp
  ring

/-- The two means attached to the one-hit ratio of §10.1. -/
theorem adjacent_hit_means (a : Parameters) (j : ℕ) :
    hitMean (a.n - width a j) (a.d - j) a.r = 1 + (Split.pure a j).β ∧
    hitMean (width a (j + 1)) (j + 1) a.r = 1 - (Split.pure a (j + 1)).α := by
  unfold hitMean Split.α Split.β Split.a Split.e Split.g Split.N Split.pure
  constructor <;> ring

theorem centered_witness (a : Parameters) (D : Family a.n) (hr : 0 < a.r)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (X : Fin a.r → Row a.n) (hX : ∀ i, X i ∈ D) :
    ∃ v ≤ a.n, ∑ i, centeredAtWidth a (X i) v ≤ 0 := by
  obtain ⟨v, hv, hcount⟩ := prefix_witness a D hShift hAdm X hX
  refine ⟨v, hv, ?_⟩
  have hcount' : (a.t : ℝ) + ∑ i, (prefixCount v (X i) : ℝ) ≤ v := by
    exact_mod_cast hcount
  have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [centeredAtWidth, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hr']
  linarith

/-- The finite two-row width bound (10.5). Both lower barriers are required
at every prefix where admissibility can give a witness. -/
theorem width_separation (a : Parameters) (D : Family a.n)
    (hr : 3 ≤ a.r) (hShift : Shifted D) (hAdm : Admissible a D)
    (X Y : Row a.n) (hX : X ∈ D) (hY : Y ∈ D)
    (θ h m m' : ℝ) (hθ : 0 < θ)
    (hbarX : ∀ v : ℕ, v ≤ a.n →
      θ * |(v : ℝ) - m| / (4 * a.r) - h / θ ≤ centeredAtWidth a X v)
    (hbarY : ∀ v : ℕ, v ≤ a.n →
      θ * |(v : ℝ) - m'| / (4 * a.r) - h / θ ≤ centeredAtWidth a Y v) :
    |m - m'| ≤ 12 * a.r * h / θ^2 := by
  let l := a.r / 2
  let k := a.r - l
  have hsum : l + k = a.r := by dsimp [l, k]; omega
  have hl : (a.r : ℝ) ≤ 3 * l := by
    exact_mod_cast (by dsimp [l]; omega : a.r ≤ 3 * l)
  have hk : (a.r : ℝ) ≤ 3 * k := by
    exact_mod_cast (by dsimp [k, l]; omega : a.r ≤ 3 * k)
  have hr' : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  let rows := Fin.append (fun _ : Fin l => X) (fun _ : Fin k => Y)
  let rows' (i : Fin a.r) := rows ((finCongr hsum).symm i)
  have hmem : ∀ i, rows' i ∈ D := by
    intro i
    exact Fin.addCases (motive := fun j => rows j ∈ D)
      (fun j => by simpa [rows] using hX) (fun j => by simpa [rows] using hY) _
  obtain ⟨v, hv, hzero⟩ := centered_witness a D (by omega) hShift hAdm rows' hmem
  have htransport : (∑ i, centeredAtWidth a (rows' i) v) =
      ∑ j, centeredAtWidth a (rows j) v := by
    exact (finCongr hsum).symm.sum_comp (fun j => centeredAtWidth a (rows j) v)
  rw [htransport, Fin.sum_univ_add] at hzero
  simp only [rows, Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hzero
  have hweighted := add_le_add
    (mul_le_mul_of_nonneg_left (hbarX v hv) (Nat.cast_nonneg (α := ℝ) l))
    (mul_le_mul_of_nonneg_left (hbarY v hv) (Nat.cast_nonneg (α := ℝ) k))
  have hx : θ * |(v : ℝ) - m| / 12 ≤
      (l : ℝ) * (θ * |(v : ℝ) - m| / (4 * a.r)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 3 * (l : ℝ) - a.r by linarith)
      (mul_nonneg hθ.le (abs_nonneg ((v : ℝ) - m)))]
  have hy : θ * |(v : ℝ) - m'| / 12 ≤
      (k : ℝ) * (θ * |(v : ℝ) - m'| / (4 * a.r)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 3 * (k : ℝ) - a.r by linarith)
      (mul_nonneg hθ.le (abs_nonneg ((v : ℝ) - m')))]
  have htri : |m - m'| ≤ |(v : ℝ) - m| + |(v : ℝ) - m'| := by
    simpa [abs_sub_comm m (v : ℝ)] using abs_sub_le m (v : ℝ) m'
  have hr_sum : (l : ℝ) + k = a.r := by exact_mod_cast hsum
  have hh : θ * (|(v : ℝ) - m| + |(v : ℝ) - m'|) / 12 ≤ (a.r : ℝ) * (h / θ) := by
    rw [left_distrib, add_div, ← hr_sum, add_mul]
    linarith
  have hmul : θ * |m - m'| / 12 ≤ (a.r : ℝ) * (h / θ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hθ.le) (by norm_num)).trans hh
  rw [le_div_iff₀ (sq_pos_of_pos hθ)]
  have hcross := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 12 * θ by positivity)
  have hcancel : (a.r : ℝ) * (h / θ) * (12 * θ) = 12 * a.r * h := by field_simp
  rw [hcancel] at hcross
  nlinarith

end Window.Recover
