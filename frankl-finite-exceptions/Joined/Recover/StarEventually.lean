module

public import Joined.Recover.StarPreparation

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The size consequences of the base assumptions in case (S). In
particular, the depth is eventually at least three because θ tends to zero
while the ratio t/r stays positive. -/
theorem star_eventually_sizes (s : Sequence) {lam : ℝ} (hbase : s.Base) (hcase : CaseS s lam) :
    ∀ᶠ i in atTop, let a := s.params i
      a.n ≤ a.r*a.d ∧ a.r*a.d ≤ 2*(a.n-a.t) ∧ 3 ≤ a.d ∧
      lam/2 ≤ a.lam ∧ a.lam ≤ lam+1/2 := by
  have hlam : 0 < lam := by linarith only [hcase.1]
  have hlow := hcase.2.eventually_const_lt (show lam/2 < lam by linarith)
  have hhigh := hcase.2.eventually_lt_const (show lam < lam+1/2 by linarith)
  have hθ := hbase.2.2.eventually_lt_const
    (show 0 < min 1 (lam/8) from lt_min (by norm_num) (by positivity))
  filter_upwards [hlow,hhigh,hθ] with i hlo hhi hth
  dsimp only
  let a := s.params i
  obtain ⟨hv,_,hu,_,_,_,_⟩ := hbase.1 i
  change a.Valid at hv
  change 0 ≤ a.u at hu
  have ht : 0 < a.t := by have := hv.2.1; omega
  have htn : a.t ≤ a.n := by have := hv.2.2; omega
  have hn : a.n ≤ a.r*a.d := by
    have hu' : 0 ≤ (a.r : ℤ)*a.d-a.n := hu
    have h : (a.n : ℤ) ≤ (a.r : ℤ)*a.d := by omega
    exact_mod_cast h
  have hd : 0 < a.d := by
    by_contra! h
    have he : a.d=0 := by omega
    simp [he] at hn
    omega
  let P := a.n-a.t
  have hP : 0 < P := by dsimp [P]; have := hv.2.2; omega
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hrR : (0 : ℝ) < a.r := by exact_mod_cast (by have := hv.1; omega : 0 < a.r)
  have hθe : a.θ * P = (a.r : ℝ)*a.d-P := by
    change (((a.t : ℝ) + (a.u : ℝ)) / (P : ℝ)) * P = _
    rw [div_mul_cancel₀ _ hPR.ne']
    unfold Parameters.u
    push_cast
    rw [show (P : ℝ) = (a.n : ℝ)-a.t by dsimp [P]; exact Nat.cast_sub htn]
    ring
  change lam/2 < a.lam at hlo
  change a.lam < lam+1/2 at hhi
  change a.θ < min 1 (lam/8) at hth
  have hθ₁ := hth.trans_le (min_le_left _ _)
  have hNh : (a.r : ℝ)*a.d ≤ 2*P := by
    have h := mul_le_mul_of_nonneg_right hθ₁.le hPR.le
    linarith only [h,hθe]
  have hd' : 3 ≤ a.d := by
    by_contra! h
    have hdR : (a.d : ℝ) ≤ 2 := by exact_mod_cast (show a.d ≤ 2 by omega)
    have hnt : (P : ℝ)+a.t ≤ (a.r : ℝ)*a.d := by
      exact_mod_cast (show P+a.t ≤ a.r*a.d by dsimp [P]; omega)
    have htR := (lt_div_iff₀ hrR).mp (show lam/2 < (a.t : ℝ)/a.r from hlo)
    have hθd := mul_le_mul_of_nonneg_right (hth.trans_le (min_le_right _ _)).le hPR.le
    have hRd := mul_le_mul_of_nonneg_left hdR hrR.le
    have hmax : (P : ℝ) ≤ 2*a.r := by
      linarith only [hnt,hRd,Nat.cast_nonneg (α := ℝ) a.t]
    have hmax' := mul_le_mul_of_nonneg_left hmax (show 0 ≤ lam/8 by positivity)
    nlinarith only [hθe,hθd,hmax',htR,hnt,mul_pos hlam hrR]
  exact ⟨hn,by exact_mod_cast hNh,hd',hlo.le,hhi.le⟩

end Window.Recover
