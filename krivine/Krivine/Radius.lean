module
public import Krivine.Sine
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries

variable {x y : ℝ} {c : PowerSeries ℝ}

theorem term_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ term c r n := by
  unfold term
  positivity

theorem term_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : term c r ≤ term c s :=
  fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (abs_nonneg _)

theorem strict_sum (hc : Inverts x y c) {r s u v : ℝ} (hr : 0 ≤ r)
    (hrs : r < s) (hu : HasSum (term c r) u) (hv : HasSum (term c s) v) : u < v := by
  apply hasSum_lt (i := 0) (term_mono hr hrs.le) _ hu hv
  simpa [term, (low hc).1] using hrs

theorem unique_level (hc : Inverts x y c) {r s : ℝ}
    (hr : Level c r) (hs : Level c s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact (lt_irrefl _ (strict_sum hc hr.1 h hr.2 hs.2)).elim
  · exact h
  · exact (lt_irrefl _ (strict_sum hc hs.1 h hs.2 hr.2)).elim

theorem level_exists (hc : Inverts x y c) (ha : AtOne c) : ∃! r, Level c r := by
  let H := fun r => ∑' n, term c r n
  have hs : ∀ r ∈ Set.Icc (0 : ℝ) 1, Summable (term c r) :=
    fun _ h => Summable.of_nonneg_of_le (term_nonneg h.1) (term_mono h.1 h.2) ha
  have cont : ContinuousOn H (Set.Icc 0 1) := by
    refine continuousOn_tsum (f := fun n r => term c r n)
      (fun n => by unfold term; fun_prop) ha ?_
    intro n r hr
    rw [Real.norm_of_nonneg (term_nonneg hr.1 _)]
    exact term_mono hr.1 hr.2 n
  have hzero : H 0 = 0 := by simp [H, term]
  have hone : 1 ≤ H 1 := by
    have h := (hs 1 ⟨zero_le_one,le_rfl⟩).le_tsum 0 (fun j _ => term_nonneg zero_le_one j)
    calc
      1 = term c 1 0 := by simp [term, (low hc).1]
      _ ≤ H 1 := h
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc zero_le_one cont
    (show (1 : ℝ) ∈ Set.Icc (H 0) (H 1) from ⟨hzero.le.trans zero_le_one, hone⟩)
  have hl : Level c r := ⟨hr.1, (he ▸ (hs r hr).hasSum : HasSum (term c r) 1)⟩
  exact ⟨r, hl, fun _ h => unique_level hc h hl⟩

theorem level_sine (h : SineCoeffs c) : Level c (Real.arsinh 1) := by
  refine ⟨Real.arsinh_nonneg_iff.mpr zero_le_one, ?_⟩
  have he := sine_sum h (Real.arsinh 1)
  rw [Real.sinh_arsinh] at he
  exact he

theorem above (h : Saving x y c) (ht : x*y < 1)
    {r : ℝ} (hr : Level c r) : Real.arsinh 1 < r := by
  obtain ⟨s,hs,hb⟩ := h
  have hlt : s < 1 := by linarith
  by_contra! hle
  exact hlt.not_ge (hasSum_le (term_mono hr.1 hle) hr.2 hs)

end Krivine
