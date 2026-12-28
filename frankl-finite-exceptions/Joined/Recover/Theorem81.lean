module

public import Joined.Recover.StarRecovery
public import Joined.Recover.Statements

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- In case (S), density converging to one inside the benchmark star
forces exact equality eventually. -/
theorem star_recovery : Stmt_8_1 := by
  intro s lam hbase hcase hclose
  let α := Real.exp (-4*(lam+1))
  let K := α/(128*1280)
  let κ := min (1/12) (min (α/1000) (K^4/6))
  let ε := min (κ/4) (min (κ^2/4096) (min (κ^4/64) (α*lam/8)))
  let τ := min (ε/100) (min (1/100) (min κ (κ^2/24)))
  let δ := min (τ/2) (min (lam/16) (min (1/512) (α*τ^2/120000)))
  have hlam : 0 < lam := by linarith only [hcase.1]
  have hα : 0 < α := Real.exp_pos _
  have hK : 0 < K := by dsimp [K]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hτ : 0 < τ := by
    dsimp only [τ]
    exact lt_min (by positivity) (lt_min (by norm_num) (lt_min hκ (by positivity)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hκ₀ : κ ≤ 1/12 := min_le_left _ _
  have hκ₁ : κ ≤ α/1000 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₂ : 1280*Real.sqrt (Real.sqrt (6*κ)) ≤ α/128 := by
    have h : κ ≤ K^4/6 := (min_le_right _ _).trans (min_le_right _ _)
    have hh : Real.sqrt (Real.sqrt (6*κ)) ≤ K := by
      rw [Real.sqrt_le_iff]
      refine ⟨hK.le,?_⟩
      rw [Real.sqrt_le_iff]
      exact ⟨sq_nonneg _,by nlinarith only [h]⟩
    have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 1280)
    dsimp [K] at hh'
    linarith only [hh']
  have hε₀ : ε ≤ κ/4 := min_le_left _ _
  have hε₁ : ε ≤ κ^2/4096 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ κ^4/64 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : ε ≤ α*lam/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ₀ : τ ≤ ε/100 := min_le_left _ _
  have hτ₁ : τ ≤ 1/100 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₂ : τ ≤ κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₃ : τ ≤ κ^2/24 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ₀ : δ ≤ τ/2 := min_le_left _ _
  have hδ₁ : δ ≤ lam/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ 1/512 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃ : 2*δ ≤ α*τ^2/60000 := by
    have h : δ ≤ α*τ^2/120000 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h]
  have hr := hbase.2.1
  have hrN : ∀ᶠ i in atTop, 512 ≤ (s.params i).r := hr.eventually (eventually_ge_atTop 512)
  have hrR : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hR₀ := hrR.eventually (eventually_ge_atTop (16/lam))
  have hR₁ := hrR.eventually (eventually_ge_atTop (5/τ))
  have hR₂ := hrR.eventually (eventually_ge_atTop (288/(α*τ^2)))
  have hR₃ := hrR.eventually (eventually_ge_atTop (819200/α))
  have hclose' := hclose.eventually_lt_const hδ
  filter_upwards [star_eventually_sizes s hbase hcase,hrN,hR₀,hR₁,hR₂,hR₃,hclose']
    with i hsz hri hi₀ hi₁ hi₂ hi₃ hcl
  obtain ⟨hn,hsz,hd,hlo,hhi⟩ := hsz
  obtain ⟨hvalid,_,_,_,hshift,hadm,hdom⟩ := hbase.1 i
  have hi₀' := (div_le_iff₀ hlam).mp hi₀
  have hi₁' := (div_le_iff₀ hτ).mp hi₁
  have hi₂' := (div_le_iff₀ (mul_pos hα (sq_pos_of_pos hτ))).mp hi₂
  have hi₃' := (div_le_iff₀ hα).mp hi₃
  refine star_finite_recovery (s.params i) (s.family i) hvalid hshift hadm hdom hn hsz hd hri
    lam κ ε τ δ hlam hκ hε hτ hδ.le hlo hhi hκ₀ ?_ ?_ hε₀ hε₁ hε₂ ?_
    hτ₀ hτ₁ hτ₂ hτ₃ hδ₀ hδ₁ hδ₂ ?_ ?_ ?_ ?_ ?_ hcl.le
  · simpa only [α] using hκ₁
  · simpa only [α] using hκ₂
  · simpa only [α] using hε₃
  · simpa only [α] using hδ₃
  · linarith only [hi₀']
  · linarith only [hi₁']
  · simpa only [α,mul_comm (((s.params i).r : ℝ))] using hi₂'
  · simpa only [α,mul_comm (((s.params i).r : ℝ))] using hi₃'

end Window.Recover
