module

public import Joined.BoundaryBudgetLimits

@[expose] public section

open Filter Window
open scoped Topology

namespace WindowRanks

noncomputable def markedStepLoss (s Δ : ℝ) : ℝ :=
  ((32 : ℕ) : ℝ)*Real.sqrt (Real.sqrt Δ)/s + ((64 : ℕ) : ℝ)/s^2

noncomputable def markedStepError (s ρ : ℝ) : ℝ :=
  ((16 : ℕ) : ℝ)/(s*Real.sqrt ρ)

open Classical in
theorem rank_one_budget_constants (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 768*ε ≤ γ/48 ∧
      2048*Real.sqrt (Real.sqrt (8*ε)) ≤ γ/24 := by
  let x := min 1 (γ/100000)
  let ε := x^4/8
  have hx : 0 < x := lt_min (by norm_num) (by positivity)
  have hx₁ : x ≤ 1 := min_le_left _ _
  have hxγ : x ≤ γ/100000 := min_le_right _ _
  have h1 : x^4 ≤ x := by
    have h2 : x*x ≤ x := by nlinarith only [mul_le_mul_of_nonneg_left hx₁ hx.le]
    have h3 := mul_le_mul h2 h2 (by positivity : 0 ≤ x*x) hx.le
    nlinarith only [h3,h2]
  have he : 8*ε = (x^2)^2 := by dsimp [ε]; ring
  refine ⟨ε,by dsimp [ε]; positivity,?_,?_,?_⟩
  · dsimp [ε]; linarith only [h1,hx₁]
  · dsimp [ε]; linarith only [h1,hxγ,hγ]
  · rw [he,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hx.le]
    linarith only [hxγ,hγ]

set_option maxHeartbeats 850000 in
theorem rank_one_budget_sparse (r b : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (r i : ℝ)))
    (γ ε η : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hη : 0 < η)
    (hGuard : 768*ε ≤ γ/48) (hLoss : 2048*Real.sqrt (Real.sqrt (8*ε)) ≤ γ/24) :
    ∀ᶠ i in atTop, 0 < b i →
      let s := (r i : ℝ)/32
      let ρ := γ*(b i : ℝ)/(12*(r i : ℝ))
      let h := (b i : ℝ)+1
      0 < ρ ∧ 3*(8*ε)/s ≤ ρ/4 ∧ h*markedStepLoss s (8*ε) ≤ ρ ∧
        h*markedStepError s ρ ≤ η := by
  let t (i : ℕ) := ((b i : ℝ)+1)/(r i : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := boundary_ratio_tends_zero r b hr hb
  let v : ℝ := η*Real.sqrt (γ/24)/512
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (max 1 (65536*48/γ))
  filter_upwards [(tendsto_atTop.mp hr) R,(tendsto_order.mp ht).2 _ (sq_pos_of_pos hv)]
    with i hRi ht'
  intro hBi s ρ H
  have hR' : (R : ℝ) ≤ r i := by exact_mod_cast hRi
  have hr₀ : (0 : ℝ) < r i := by linarith only [(le_max_left (1 : ℝ) _).trans_lt hR,hR']
  have hRich : 65536*48/γ ≤ (r i : ℝ) := ((le_max_right _ _).trans hR.le).trans hR'
  have hb₁ : (1 : ℝ) ≤ b i := by exact_mod_cast hBi
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have ht₀ : 0 < t i := by dsimp [t]; positivity
  have hTs : 0 < Real.sqrt (t i) := Real.sqrt_pos.2 ht₀
  have hTρ : (γ/24)*t i ≤ ρ := by
    have hB : (b i : ℝ)+1 ≤ 2*(b i : ℝ) := by linarith only [hb₁]
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hγ.le) hr₀.le
    dsimp [t,ρ]
    convert mul_le_mul_of_nonneg_left hh (show 0 ≤ (1 : ℝ)/24 by norm_num) using 1 <;> ring
  refine ⟨hρ,?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hb₁ (show 0 ≤ γ/48 by positivity)
    have hw : 768*ε ≤ (γ/48)*(b i : ℝ) := hGuard.trans (by simpa only [mul_one] using hh)
    have hl := div_le_div_of_nonneg_right hw hr₀.le
    dsimp [s,ρ]
    convert hl using 1 <;> ring
  · have hQ : 65536/(r i : ℝ) ≤ γ/48 := by
      apply (div_le_iff₀ hr₀).mpr
      have hh := (div_le_iff₀ hγ).mp hRich
      linarith only [hh]
    have hh := mul_le_mul_of_nonneg_left (show
      1024*Real.sqrt (Real.sqrt (8*ε)) + 65536/(r i : ℝ) ≤ γ/24 by linarith only [hLoss,hQ]) ht₀.le
    refine (le_trans ?_ hTρ)
    convert hh using 1 <;> dsimp [H,s,t,markedStepLoss] <;> field_simp <;> ring
  · have hSρ : Real.sqrt (γ/24)*Real.sqrt (t i) ≤ Real.sqrt ρ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ γ/24)]
      exact Real.sqrt_le_sqrt hTρ
    have hTV : Real.sqrt (t i) ≤ v := by rw [← Real.sqrt_sq hv.le]; exact Real.sqrt_le_sqrt ht'.le
    have hCancel : t i/Real.sqrt (t i) = Real.sqrt (t i) := by
      apply (div_eq_iff hTs.ne').mpr
      nlinarith only [Real.sq_sqrt ht₀.le]
    have hRewrite : H*markedStepError s ρ = 512*t i/Real.sqrt ρ := by
      dsimp [H,s,t,markedStepError]
      ring
    rw [hRewrite]
    calc
      _ ≤ (512*t i)/(Real.sqrt (γ/24)*Real.sqrt (t i)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hSρ
      _ = 512*Real.sqrt (t i)/Real.sqrt (γ/24) := by
        calc
          _ = 512*(t i/Real.sqrt (t i))/Real.sqrt (γ/24) := by ring
          _ = _ := by rw [hCancel]
      _ ≤ η := (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).mpr (by
        dsimp [v] at hTV
        linarith only [hTV])

theorem rank_one_budget_dense (r b : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (r i : ℝ)))
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ i in atTop,
      let s := (r i : ℝ)/32
      let h := (b i : ℝ)+1
      3/s ≤ ρ/4 ∧ h*markedStepLoss s 1 ≤ ρ ∧ h*markedStepError s ρ ≤ η := by
  let t (i : ℕ) := ((b i : ℝ)+1)/(r i : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := boundary_ratio_tends_zero r b hr hb
  obtain ⟨R,hR⟩ := exists_nat_gt (max 64 (384/ρ))
  filter_upwards [(tendsto_atTop.mp hr) R,
    (tendsto_order.mp ht).2 _ (show 0 < ρ/2048 by positivity),
    (tendsto_order.mp ht).2 _ (show 0 < η*Real.sqrt ρ/512 by positivity)]
    with i hR' hL hE
  intro s H
  have hRi : (R : ℝ) ≤ r i := by exact_mod_cast hR'
  have h64 := ((le_max_left (64 : ℝ) _).trans_lt hR).trans_le hRi
  have hRρ := ((le_max_right _ _).trans_lt hR).trans_le hRi
  have hr₀ : (0 : ℝ) < r i := by linarith only [h64]
  have ht₀ : 0 ≤ t i := by dsimp [t]; positivity
  refine ⟨?_,?_,?_⟩
  · dsimp [s]
    apply (div_le_iff₀ (show 0 < (r i : ℝ)/32 by positivity)).mpr
    have hh := (div_lt_iff₀ hρ).mp hRρ
    linarith only [hh]
  · have hQ : 65536/(r i : ℝ) ≤ 1024 := (div_le_iff₀ hr₀).mpr (by linarith only [h64])
    calc
      _ = t i*(1024+65536/(r i : ℝ)) := by
        dsimp [H,s,t,markedStepLoss]
        rw [Real.sqrt_one]
        rw [Real.sqrt_one]
        field_simp
        <;> ring
      _ ≤ t i*2048 := mul_le_mul_of_nonneg_left (by linarith only [hQ]) ht₀
      _ ≤ ρ := by linarith only [hL]
  · have he : H*markedStepError s ρ = 512*t i/Real.sqrt ρ := by dsimp [H,s,t,markedStepError]; ring
    rw [he]
    exact (div_le_iff₀ (Real.sqrt_pos.2 hρ)).mpr (by linarith only [hE])

end WindowRanks
