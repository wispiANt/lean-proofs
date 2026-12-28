module

public import Joined.WindowRepairs.UpperLoss

@[expose] public section

/-! Lemma 18.2 and (18.1) along a sequence. -/

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge Window.Location
open scoped BigOperators Topology

/-- `m/q' ≤ ⌊jm/q⌋` for `q' ≥ 8/ε`. -/
theorem le_allowed {ε : ℝ} {q q' m : ℕ} (hq : 8 ≤ ε*q) (hq' : 8 ≤ ε*q') :
    m/q' ≤ allowed ε q m := by
  have hq₀ : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; norm_num at hq
    · exact h
  have hq₁ : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with h | h
    · rw [h] at hq'; norm_num at hq'
    · exact h
  unfold allowed
  rw [Nat.le_div_iff_mul_le hq₀]
  have h₁ : ε*q/8 ≤ (⌊ε*q/4⌋₊:ℝ) := by have := Nat.lt_floor_add_one (ε*q/4); linarith
  have h₂ : ((m/q':ℕ):ℝ)*q' ≤ m := by exact_mod_cast Nat.div_mul_le_self m q'
  have h₃ : ((m/q':ℕ):ℝ)*q ≤ ⌊ε*q/4⌋₊*m := by
    have h₀ : (0:ℝ) ≤ ((m/q':ℕ):ℝ) := Nat.cast_nonneg _
    calc
      ((m/q':ℕ):ℝ)*q ≤ ((m/q':ℕ):ℝ)*q*(ε*q'/8) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ = ε*q/8*(((m/q':ℕ):ℝ)*q') := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  exact_mod_cast h₃

theorem small_window {R γ : ℝ} (hR : 0 ≤ R) (hγ : 0 < γ) : ∀ᶠ τ : ℝ in 𝓝[>] 0,
    R*√(Real.log (1/τ))*τ ≤ γ/64 ∧ 32*(R*√(Real.log (1/τ)))^2*τ^2 ≤ γ := by
  have h₁ : Tendsto (fun τ : ℝ => R*√τ) (𝓝[>] 0) (𝓝 (R*√0)) :=
    ((Real.continuous_sqrt.const_mul _).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Real.sqrt_zero,mul_zero] at h₁
  filter_upwards [h₁.eventually_le_const (show 0 < min (γ/64) 1 by positivity),
    h₁.eventually_le_const (show 0 < γ/32 by positivity),eventually_mem_nhdsWithin] with τ h₂ h₃ hτ
  have hτ : 0 < τ := hτ
  have h₄ : √(Real.log (1/τ))*τ ≤ √τ := by
    have h₁ : Real.log (1/τ) ≤ 1/τ :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc
      _ ≤ √(1/τ)*τ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₁) hτ.le
      _ = √τ := by
        rw [Real.sqrt_div zero_le_one,Real.sqrt_one,mul_comm,mul_one_div]
        exact Real.div_sqrt
  have h₅ : R*√(Real.log (1/τ))*τ ≤ R*√τ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₄ hR
  have h₆ : 0 ≤ R*√(Real.log (1/τ))*τ := by positivity
  refine ⟨h₅.trans (h₂.trans (min_le_left _ _)),?_⟩
  have h₇ : R*√(Real.log (1/τ))*τ ≤ 1 := h₅.trans (h₂.trans (min_le_right _ _))
  have h₈ := h₅.trans h₃
  calc
    _ = 32*(R*√(Real.log (1/τ))*τ)*(R*√(Real.log (1/τ))*τ) := by ring
    _ ≤ 32*(γ/32)*1 := by gcongr
    _ = γ := by ring

/-- The bound `ϖ_m` of Lemma 18.2 as a power of `ξ`. -/
theorem powers_small {x t : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (ht : ∀ᶠ i in atTop, 0 < t i)
    (htx : ∀ᶠ i in atTop, t i ≤ x i) {D κ θ G : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hθ : 0 < θ)
    (hG : 0 < G) : ∀ᶠ i in atTop, ∀ m : ℕ, 1 ≤ m →
      (2*Real.exp (-(1/16*(m/(t i)^2)))+(D*x i)^(κ*m))^θ*G^m ≤ (x i)^(κ*θ/8*m) := by
  have hx₀ : ∀ᶠ i in atTop, 0 < x i := by filter_upwards [ht,htx] with i h₁ h₂; linarith
  have hx' : Tendsto x atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hx,hx₀⟩
  have hp {c : ℝ} (hc : 0 < c) : Tendsto (fun i => (x i)^c) atTop (𝓝 0) := by
    have := hx.rpow_const (Or.inr hc.le) (p := c)
    rwa [Real.zero_rpow hc.ne'] at this
  have ht0 : Tendsto t atTop (𝓝 0) := squeeze_zero' (ht.mono fun _ h => h.le) htx hx
  have hexp : ∀ᶠ i in atTop, Real.exp (-(1/16*(1/(t i)^2))) ≤ (x i)^(κ/2) := by
    have h₁ : ∀ᶠ y : ℝ in atTop, y^(κ/2) ≤ Real.exp y := by
      have := isLittleO_rpow_exp_atTop (κ/2) |>.bound one_pos
      filter_upwards [this,eventually_ge_atTop 0] with y hy hy₀
      rwa [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_pos _).le,
        one_mul] at hy
    have h₂ : Tendsto (fun i => (t i)⁻¹) atTop atTop :=
      (tendsto_nhdsWithin_iff.mpr ⟨ht0,ht⟩).inv_tendsto_nhdsGT_zero
    filter_upwards [h₂.eventually h₁,h₂.eventually_ge_atTop 16,ht,htx,hx₀] with i h₃ h₄ h₅ h₆ h₇
    calc
      _ ≤ Real.exp (-(t i)⁻¹) := by
        rw [Real.exp_le_exp,neg_le_neg_iff,one_div ((t i)^2),← inv_pow]
        nlinarith
      _ ≤ ((t i)⁻¹^(κ/2))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h₃
      _ = (t i)^(κ/2) := by rw [Real.inv_rpow h₅.le,inv_inv]
      _ ≤ _ := Real.rpow_le_rpow h₅.le h₆ (by positivity)
  filter_upwards [hx₀,hexp,(hp (show 0 < κ/2 by positivity)).eventually_le_const
      (show 0 < (D^κ)⁻¹ by positivity),
    (hp (show 0 < κ/4 by positivity)).eventually_le_const (show (0:ℝ) < 1/3 by norm_num),
    (hp (show 0 < κ*θ/8 by positivity)).eventually_le_const (show 0 < G⁻¹ by positivity)]
    with i h₁ h₂ h₃ h₄ h₅
  intro m hm
  have hm₀ : m ≠ 0 := by omega
  have e₁ : Real.exp (-(1/16*(m/(t i)^2))) ≤ ((x i)^(κ/2))^m := by
    calc
      _ = Real.exp (-(1/16*(1/(t i)^2)))^m := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h₂ m
  have e₂ : (D*x i)^(κ*m) ≤ ((x i)^(κ/2))^m := by
    rw [Real.rpow_mul (by positivity),Real.rpow_natCast]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [Real.mul_rpow hD.le h₁.le]
    have e₃ : (x i)^κ = (x i)^(κ/2)*(x i)^(κ/2) := by rw [← Real.rpow_add h₁]; congr 1; ring
    rw [e₃,← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ?_
    have := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ D^κ by positivity)
    rwa [mul_inv_cancel₀ (by positivity : D^κ ≠ 0)] at this
  have e₄ : 2*Real.exp (-(1/16*(m/(t i)^2)))+(D*x i)^(κ*m) ≤ ((x i)^(κ/4))^m := by
    have e₅ : (x i)^(κ/2) = (x i)^(κ/4)*(x i)^(κ/4) := by
      rw [← Real.rpow_add h₁]; congr 1; ring
    calc
      _ ≤ 3*((x i)^(κ/2))^m := by linarith
      _ = 3*((x i)^(κ/4))^m*((x i)^(κ/4))^m := by rw [e₅,mul_pow]; ring
      _ ≤ 3*(1/3)*((x i)^(κ/4))^m := by
        gcongr
        exact (pow_le_of_le_one (by positivity) (by linarith) hm₀).trans h₄
      _ = _ := by ring
  calc
    _ ≤ (((x i)^(κ/4))^m)^θ*(G^m) := by gcongr
    _ = ((x i)^(κ*θ/8))^m*(((x i)^(κ*θ/8))^m*G^m) := by
      have : (((x i)^(κ/4))^m)^θ = ((x i)^(κ*θ/8))^m*((x i)^(κ*θ/8))^m := by
        rw [← mul_pow,← Real.rpow_add h₁,← Real.rpow_natCast,← Real.rpow_natCast,
          ← Real.rpow_mul h₁.le,← Real.rpow_mul h₁.le,← Real.rpow_mul h₁.le]
        congr 1; ring
      rw [this]; ring
    _ ≤ ((x i)^(κ*θ/8))^m*1 := by
      gcongr
      rw [← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := mul_le_mul_of_nonneg_right h₅ hG.le
      rwa [inv_mul_cancel₀ hG.ne'] at this
    _ = _ := by rw [mul_one,← Real.rpow_natCast,← Real.rpow_mul h₁.le]

/-- **Lemma 18.2** along a sequence. The constants depend on `ε` only. -/
theorem high_scores {ε : ℝ} (hε : 0 < ε) : ∃ κ C₁ : ℝ, 0 < κ ∧ 0 < C₁ ∧
    ∀ {C₀ δ : ℝ}, C₁ ≤ C₀ → 0 < δ → δ ≤ 1 → ∀ {s : HomogeneousSequence}, s.Valid ε →
    ∀ᶠ i in atTop, ∀ q m : ℕ, 8 ≤ ε*q → 8 ≤ q → q ≤ m → m ≤ s.r i →
      rowAvg (m*s.d i) univ (fun U : Row (s.N i) => ind (C₀*m/6 ≤ score (s.coeff i) U ∧
        ¬Repairable (support s i) (s.d i) m U (allowed ε q m))) ≤
        2*Real.exp (-(1/16*(m/(s.tau i)^2)))+((2:ℝ)^(κ⁻¹)/δ*s.xi i)^(κ*m) := by
  obtain ⟨q',hq'⟩ := exists_nat_ge (8/ε+2)
  have hq₂ : 2 ≤ q' := by
    have : (2:ℝ) ≤ q' := by have : 0 < 8/ε := by positivity
                            linarith
    exact_mod_cast this
  have hq₈ : 8 ≤ ε*q' := by
    have : 8/ε ≤ q' := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  obtain ⟨κ,C₁,hκ,hC₁,hmain⟩ := high_score q' hq₂
  refine ⟨κ,C₁,hκ,hC₁,?_⟩
  intro C₀ δ hC hδ hδ₁ s hs
  filter_upwards [eventually_good hs,eventually_card hs 2] with i hi hN
  intro q m hq hq₁ hqm hmr
  have h₁ := hmain (scores_of_good hi) (hq₁.trans hqm) hmr hN (support s i) (support_closed hi)
    C₀ δ hC hδ₁
  refine (rowAvg_mono fun U _ _ => ?_).trans (h₁.trans ?_)
  · exact ind_mono fun h => ⟨h.1,fun h' => h.2 (h'.mono (le_allowed hq hq₈))⟩
  · have h₂ : dens (s.d i) (failing (support s i) (s.coeff i) (s.d i) δ) ≤ s.xi i/δ :=
      (failing_dens hi hδ hδ₁).trans (by gcongr; exact discrepancy_le_xi)
    have h₃ : 0 ≤ dens (s.d i) (failing (support s i) (s.coeff i) (s.d i) δ) :=
      rowAvg_nonneg fun _ _ _ => ind_nonneg _
    refine add_le_add_right (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) _
    calc
      _ ≤ (2:ℝ)^(κ⁻¹)*(s.xi i/δ) := by gcongr
      _ = _ := by ring

/-- **(18.1)**: the exponent `c` depends on `ε` and the lower bound `γ₀` of the intensities. -/
theorem high_score_loss {ε γ₀ : ℝ} (hε : 0 < ε) (hγ₀ : 0 < γ₀) : ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧
    ∀ {C₀ R : ℝ} (h : ℕ), C₁ ≤ C₀ → 0 ≤ R → ∀ {s : HomogeneousSequence}, s.Valid ε →
    ∀ᶠ i in atTop, ∀ (q m : ℕ) (γ : ℝ), 8 ≤ ε*q → 8 ≤ q → q ≤ m → 5*m ≤ 3*s.r i →
      γ₀ ≤ γ → γ ≤ 1/5 → ∀ {K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O]
      [DecidableEq I] [DecidableEq O], Node (s.N i) (s.d i) m K I O γ →
      nodeLoss K I O (s.coeff i) (γ*m*s.d i) (s.d i) (m*(R*√(Real.log (1/s.tau i)))) h
        (fun U => (C₀*m/6 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*m) ∧
          ¬Repairable (support s i) (s.d i) m U (allowed ε q m)) ≤ (s.xi i)^(c*m) := by
  obtain ⟨κ,C₁,hκ,hC₁,hmain⟩ := high_scores hε
  refine ⟨κ*(γ₀/36864)/8,C₁,by positivity,hC₁,?_⟩
  intro C₀ R h hC hR s hs
  have hC₀ : 0 < C₀ := hC₁.trans_le hC
  have hG : 0 < growth C₀ h := by unfold growth; positivity
  have hτ : ∀ᶠ i in atTop, 0 < s.tau i := by
    filter_upwards [eventually_good hs] with i hi using (scores_of_good hi).tau_pos
  have ht : Tendsto s.tau atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.2.2.2.1,hτ⟩
  filter_upwards [hmain hC one_pos le_rfl hs,eventually_good hs,eventually_card hs 12,
    ht.eventually (small_window hR hγ₀),
    powers_small (xi_tendsto hs) hτ (Eventually.of_forall fun i => tau_le_xi)
      (show 0 < (2:ℝ)^(κ⁻¹)/1 by positivity) hκ (show 0 < γ₀/36864 by positivity) hG]
    with i h₁ hi hN h₂ h₃
  intro q m γ hq hq₁ hqm hmr hγ hγ₁ K I O _ _ _ _ hn
  have hS := scores_of_good hi
  have hτ := hS.tau_pos
  have hd : (0:ℝ) < s.d i := by exact_mod_cast hi.d_pos
  have h₄ := upper_node h (node_data hi hmr hn) (by omega) hγ₀ hγ hγ₁ rfl hN hC₀
    h₂.1 (?_)
    (E := fun U => (C₀*m/6 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*m) ∧
      ¬Repairable (support s i) (s.d i) m U (allowed ε q m)) (fun U hU => ?_)
  · refine h₄.trans (le_trans ?_ (h₃ m (by omega)))
    rw [hn.size]
    gcongr
    · exact rowAvg_nonneg fun _ _ _ => ind_nonneg _
    · exact (rowAvg_mono fun U _ _ => ind_mono fun h => ⟨h.1.1,h.2⟩).trans
        (h₁ q m hq hq₁ hqm (by omega))
  · have h₅ := hS.tau_large
    have h₆ := h₂.2
    set S := R*√(Real.log (1/s.tau i))
    calc
      16*S^2 ≤ 16*S^2*(2*s.d i*(s.tau i)^2) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = 32*S^2*(s.tau i)^2*s.d i := by ring
      _ ≤ γ₀*s.d i := by gcongr
  · have : 0 ≤ C₀*m/6 := by positivity
    exact abs_le.mpr ⟨by linarith [hU.1.1],hU.1.2⟩

end WindowRepairs
