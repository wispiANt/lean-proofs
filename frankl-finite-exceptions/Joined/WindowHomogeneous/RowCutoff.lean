module

public import Joined.WindowHomogeneous.RowValue

@[expose] public section

namespace WindowHomogeneous

open Finset WindowMerge Filter MeasureTheory
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d]

theorem tiltMass_eq {ρ : ℝ} (hρ : 0 < ρ) (V : ℝ) :
    tiltMass (ρ^2) V = rootTau*ρ*cobell (V/ρ) := by
  unfold tiltMass rootTau cobell
  rw [Real.sqrt_mul (by positivity) (ρ^2),Real.sqrt_sq hρ.le]
  congr 2; field_simp

/-- `(f-g)W` split into the mean of `f`, the odd function and a local error. -/
theorem weight_split (g : ℝ → ℝ) (hs : ∀ x, g (-x) = 1-g x) {ρ : ℝ} (hρ : 0 < ρ) (V a : ℝ) :
    (a-g (V/ρ))*tiltMass (ρ^2) V = ρ*(rootTau*(a-1/2)+oddGap g (V/ρ))+
      (a-(if 0 ≤ V then 1 else 0))*(rootTau*ρ*(cobell (V/ρ)-1)) := by
  rw [tiltMass_eq hρ]
  have hc (y : ℝ) : cobell (-y) = cobell y := by unfold cobell; rw [neg_sq]
  have hiff : 0 ≤ V/ρ ↔ 0 ≤ V := by rw [le_div_iff₀ hρ,zero_mul]
  unfold oddGap od
  by_cases hV : 0 ≤ V
  · rw [ite_eq_left (hiff.mpr hV),ite_eq_left hV]; ring
  · rw [ite_eq_right (fun h => hV (hiff.mp h)),ite_eq_right hV]
    simp only [hs,hc]; ring

theorem one_div_le {v : Fin N → ℝ} {τ : ℝ} (h : RowScores d m N v τ) : 1 ≤ 2*(d*τ^2) := by
  have hN : (2:ℝ) ≤ N := by
    have := h.card; have := h.large; exact_mod_cast (by omega : 2 ≤ N)
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have h₁ : ∑ x, (v x)^2 ≤ N*τ^2 := by
    refine (sum_le_sum fun x _ => (sq_abs (v x)).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (h.bd x) 2)).trans ?_
    simp
  have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
  rw [h.norm] at h₂
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.mp hc) (by linarith : (0:ℝ) < N)
  nlinarith

/-- The window is admissible for small `τ`. -/
theorem winR_window {R₀ : ℝ} (hR₀ : 36 ≤ R₀) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1/100 ∧ ∀ τ, 0 < τ → τ < τ₀ →
    72 ≤ winR R₀ τ ∧ endErr (winR R₀ τ) ≤ 3*τ^2 ∧
      ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
        RowWindow d N τ (winR R₀ τ) ∧ 60 ≤ d := by
  have hR : 0 < R₀ := by linarith
  refine ⟨min (Real.exp (-5)) (1/(25600*R₀^2)),by positivity,?_,fun τ hτ hτ₁ => ?_⟩
  · refine (min_le_right _ _).trans ?_
    apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have t₁ : τ < Real.exp (-5) := hτ₁.trans_le (min_le_left _ _)
  have t₂ : τ*(25600*R₀^2) < 1 := by
    have := hτ₁.trans_le (min_le_right _ _); rwa [lt_div_iff₀ (by positivity)] at this
  set L := Real.log (1/τ) with hL
  have hL₄ : 4 ≤ L := by
    rw [hL,one_div,Real.log_inv]
    have := Real.log_lt_log hτ t₁
    rw [Real.log_exp] at this; linarith
  have hL₁ : L ≤ 1/τ := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hsq : (winR R₀ τ)^2 = R₀^2*L := by
    unfold winR; rw [mul_pow,Real.sq_sqrt (by linarith)]
  have hs : 2 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have hR₂ : 72 ≤ winR R₀ τ := by
    unfold winR; rw [← hL]; nlinarith
  have hLτ : L*τ ≤ 1 := by rwa [le_div_iff₀ hτ] at hL₁
  refine ⟨hR₂,?_,fun {d m N} _ {v} h => ?_⟩
  · have e₁ : τ^2 = Real.exp (-(2*L)) := by
      rw [hL,one_div,Real.log_inv,mul_neg,neg_neg,two_mul,Real.exp_add,Real.exp_log hτ,pow_two]
    have e₂ : endErr (winR R₀ τ) ≤ Real.exp (1+-(2*L)) := by
      refine Real.exp_le_exp.mpr ?_
      have : 1296*L ≤ (winR R₀ τ)^2 := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      nlinarith [sq_nonneg (winR R₀ τ/36-1)]
    rw [Real.exp_add,← e₁] at e₂
    have := Real.exp_one_lt_d9
    nlinarith [sq_nonneg τ]
  · have hd := one_div_le h
    have hτ₂ : 0 < τ^2 := by positivity
    have q₁ : (winR R₀ τ)^2*τ ≤ R₀^2 := by
      rw [hsq,mul_assoc]; exact mul_le_of_le_one_right (by positivity) hLτ
    refine ⟨⟨by linarith,?_,?_⟩,?_⟩
    · have : (160*(winR R₀ τ*τ))^2 ≤ 1^2 := by
        have := mul_le_mul_of_nonneg_right q₁ hτ.le
        nlinarith
      exact le_of_sq_le_sq this (by norm_num)
    · have : 100*(winR R₀ τ)^2*τ^2 ≤ d*τ^2 := by
        have := mul_le_mul_of_nonneg_right q₁ hτ.le
        nlinarith
      exact le_of_mul_le_mul_right this hτ₂
    · have h₁ : τ ≤ 1/25600 := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      have : (60:ℝ) ≤ d := by
        by_contra hc
        have h₂ := mul_lt_mul_of_pos_right (not_le.mp hc) hτ₂
        nlinarith
      exact_mod_cast this
where
  le_of_sq_le_sq {a b : ℝ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b := abs_le_of_sq_le_sq' h hb |>.2

theorem err_small {v : Fin N → ℝ} {τ ω : ℝ} (h : RowScores d m N v τ) (hr : (d:ℝ)/N ≤ ω)
    (hω : 3*τ ≤ ω) : steinErr d N τ ≤ 648*ω*τ ∧ stepErr d N τ ≤ Real.exp 60*(2*ω*τ) := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hτ := h.pos
  have h₁ : 1/(d:ℝ) ≤ 2*τ^2 := by
    rw [div_le_iff₀ hd]; linarith [one_div_le h]
  have h₂ : d/N*τ+τ^2+1/(d:ℝ) ≤ 2*ω*τ := by
    have := mul_le_mul_of_nonneg_right hr hτ.le
    have := mul_le_mul_of_nonneg_right hω hτ.le
    nlinarith
  constructor
  · unfold steinErr; linarith
  · unfold stepErr; exact mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le

theorem weight_mean {g G g' g'' : ℝ → ℝ} {κ : ℝ} (P : SymStep g G g' g'' κ) {v : Fin N → ℝ}
    {τ : ℝ} (h : RowScores d m N v τ) {f : Finset (Fin N) → ℝ} {δ : ℝ} (hδ₁ : δ ≤ 1)
    (hfH : ∀ U, δ < |∑ i ∈ U, v i| → f U = rowHalf v U) :
    |setMean d m (fun U => (f U-g ((∑ i ∈ U, v i)/rowSigma d N))*
        tiltMass ((rowSigma d N)^2) (∑ i ∈ U, v i))-
      rowSigma d N*(rootTau*(setMean d m f-1/2)+
        uniMean d m v (fun x => oddGap g (x/rowSigma d N)))| ≤
      6*δ*setMean d m (fun U => |f U-rowHalf v U| *|∑ i ∈ U, v i|) := by
  have := h.nonempty
  obtain ⟨r₁,r₂,r₃,r₄⟩ := rowSigma_facts h
  set ρ := rowSigma d N with hρ
  have hρ₀ : 0 < ρ := by linarith
  let e := fun U : Finset (Fin N) => (f U-rowHalf v U)*
    (rootTau*ρ*(cobell ((∑ i ∈ U, v i)/ρ)-1))
  have k₄ : setMean d m (fun U => (f U-g ((∑ i ∈ U, v i)/ρ))*tiltMass (ρ^2) (∑ i ∈ U, v i)) =
      ρ*(rootTau*(setMean d m f-1/2)+uniMean d m v (fun x => oddGap g (x/ρ)))+
        setMean d m e := by
    have e₁ : (fun U => (f U-g ((∑ i ∈ U, v i)/ρ))*tiltMass (ρ^2) (∑ i ∈ U, v i)) = fun U =>
        ρ*(rootTau*(f U-1/2)+oddGap g ((∑ i ∈ U, v i)/ρ))+e U := by
      funext U; exact weight_split g P.symm hρ₀ _ _
    rw [e₁,setMean_add,setMean_mul,setMean_add,setMean_mul,setMean_sub,setMean_const,
      setMean_score v (fun x => oddGap g (x/ρ))]
  have k₅ : |setMean d m e| ≤
      6*δ*setMean d m (fun U => |f U-rowHalf v U| *|∑ i ∈ U, v i|) := by
    rw [← setMean_mul]
    refine setMean_abs fun U => ?_
    by_cases hU : δ < |∑ i ∈ U, v i|
    · simp only [e]; rw [hfH U hU]; simp
    set V := ∑ i ∈ U, v i
    have hV := not_lt.mp hU
    have a₁ := tiltMass_le r₄ (V := V) (hV.trans hδ₁)
    have a₂ := le_tiltMass (by positivity : 0 < ρ^2) V
    have a₃ : Real.sqrt (2*Real.pi*ρ^2) = rootTau*ρ := by
      unfold rootTau; rw [Real.sqrt_mul (by positivity) (ρ^2),Real.sqrt_sq hρ₀.le]
    rw [a₃,tiltMass_eq hρ₀] at a₁ a₂
    have hrt := rootTau_pos; have hrt₁ := rootTau_le
    have a₄ : |rootTau*ρ*(cobell (V/ρ)-1)| ≤ 6*V^2 := by
      have : rootTau*ρ ≤ 3 := by nlinarith
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2*V^2)
      rw [abs_of_nonneg (by linarith)]; linarith
    have a₅ : 6*V^2 ≤ 6*δ*|V| := by
      rw [← sq_abs]; nlinarith [abs_nonneg V]
    simp only [e]; rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (a₄.trans a₅) (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  rw [k₄,add_sub_cancel_left]; exact k₅

theorem SymStep.far {g G g' g'' : ℝ → ℝ} {κ : ℝ} (P : SymStep g G g' g'' κ) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (x : ℝ) (hx : κ < |x/ρ|) : g (x/ρ) = if 0 ≤ x then 1 else 0 := by
  split_ifs with h₀
  · rw [abs_of_nonneg (by positivity)] at hx; exact (P.right _ hx.le).2.1
  · rw [abs_of_neg (div_neg_of_neg_of_pos (not_le.mp h₀) hρ₀)] at hx
    exact (P.left _ (by linarith)).2.1

theorem gap_square_mean {g G g' g'' : ℝ → ℝ} {κ : ℝ} (P : SymStep g G g' g'' κ)
    {v : Fin N → ℝ} {τ : ℝ} (h : RowScores d m N v τ) {f : Finset (Fin N) → ℝ}
    (hf : ∀ U, 0 ≤ f U ∧ f U ≤ 1) :
    (setMean d m fun U => (f U-g ((∑ i ∈ U, v i)/rowSigma d N))^2) ≤
      setMean d m (fun U => |f U-rowHalf v U|)+setMean d m (fun U =>
        if |(∑ i ∈ U, v i)/rowSigma d N| ≤ κ then 1 else 0) := by
  have r₁ := (rowSigma_facts h).1
  set ρ := rowSigma d N with hρ
  have hρ₀ : 0 < ρ := by linarith
  rw [← setMean_add]
  refine setMean_mono fun U => ?_
  have hp := P.mem ((∑ i ∈ U, v i)/ρ)
  have hfar := P.far hρ₀ (∑ i ∈ U, v i)
  have hu := hf U
  set y := g ((∑ i ∈ U, v i)/ρ)
  have hΔ₁ : |f U-y| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have c₁ : (f U-y)^2 ≤ |f U-y| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (f U-y)]
  refine c₁.trans ((abs_sub_le _ (rowHalf v U) _).trans (add_le_add_right ?_ _))
  unfold rowHalf
  split_ifs with h₁ h₂ h₂
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [hfar (not_le.mp h₂),ite_eq_left h₁]; simp
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [hfar (not_le.mp h₂),ite_eq_right h₁]; simp

/-- (16.1) for one row, with the cutoff `T` on the window `±R₀√log(1/τ)`. -/
theorem row_cutoff {R₀ : ℝ} (hR₀ : 36 ≤ R₀) {ε : ℝ} (hε : 0 < ε) : ∃ ω : ℝ, 0 < ω ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      (d:ℝ)/N ≤ ω → ∀ f : Finset (Fin N) → ℝ, (∀ U, 0 ≤ f U ∧ f U ≤ 1) → ∀ δ : ℝ, 0 ≤ δ →
      δ ≤ 1 → (∀ U, δ < |∑ i ∈ U, v i| → f U = rowHalf v U) →
      setMean d m (fun U => |f U-rowHalf v U|) ≤ ω →
      |cutoffMean d m v (winR R₀ τ) f-
          (rootTau*rowSigma d N*(setMean d m f-1/2)-2/3*halfCubic d v)| ≤
        6*δ*setMean d m (fun U => |f U-rowHalf v U| *|∑ i ∈ U, v i|)+ε*τ := by
  obtain ⟨C,hC,hwin⟩ := window_integral (R₀ := R₀) (by linarith)
  obtain ⟨τ₀,hτ₀,hτ₀',hadm⟩ := winR_window hR₀
  have hC₀ : 0 < C := by linarith
  set θ := (ε/(8*C))^2 with hθ
  have hθ₀ : 0 < θ := by positivity
  -- the scale of the step
  set κ := min 1 (min (ε/48) (θ/(64*Real.exp 36))) with hκd
  have hκ : 0 < κ := by positivity
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκ₂ : κ ≤ ε/48 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₃ : 16*Real.exp 36*κ ≤ θ/4 := by
    have := (min_le_right 1 (min (ε/48) (θ/(64*Real.exp 36)))).trans (min_le_right _ _)
    rw [← hκd,le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨g,G,g',g'',P⟩ := exists_step hκ hκ₁
  obtain ⟨B₁,hB₁,hodd⟩ := oddGap_mean P
  obtain ⟨B₂,hB₂,hprof⟩ := P.profile
  set ω := min (θ/4) (min (θ*κ/(4*4*648)) (min (ε/(8*(648*B₁)))
    (min (ε/(8*(80*B₂*Real.exp 60))) (ε/(8*(40*B₂)))))) with hωd
  have hω : 0 < ω := by positivity
  have w₁ : ω ≤ θ/4 := min_le_left _ _
  have w₂ : ω ≤ θ*κ/(4*4*648) := (min_le_right _ _).trans (min_le_left _ _)
  have w₃ : ω ≤ ε/(8*(648*B₁)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have w₄ : ω ≤ ε/(8*(80*B₂*Real.exp 60)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have w₅ : ω ≤ ε/(8*(40*B₂)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at w₂ w₃ w₄ w₅
  refine ⟨ω,hω,?_⟩
  have hsmall : 0 < min τ₀ (min (ω/3) (ε/(8*C))) := by positivity
  filter_upwards [hwin,Ioo_mem_nhdsGT hsmall] with τ hw hτI d m N _ v h hr f hf δ hδ hδ₁ hfH hfω
  have hτ := h.pos
  have t₁ : τ < τ₀ := hτI.2.trans_le (min_le_left _ _)
  have t₂ : 3*τ ≤ ω := by
    have := hτI.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have t₃ : C*τ ≤ ε/8 := by
    have := hτI.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have := h.nonempty
  obtain ⟨hR₇,hend,hadm'⟩ := hadm τ hτ t₁
  obtain ⟨hRW,hd⟩ := hadm' h
  obtain ⟨r₁,r₂,r₃,r₄⟩ := rowSigma_facts h
  obtain ⟨es₁,es₂⟩ := err_small h hr t₂
  set ρ := rowSigma d N with hρ
  have hρ₀ : 0 < ρ := by linarith
  set R := winR R₀ τ with hRd
  let gT := fun U : Finset (Fin N) => g ((∑ i ∈ U, v i)/ρ)
  let Δ := fun U : Finset (Fin N) => f U-gT U
  have far := P.far hρ₀
  have hΔ₁ (U) : |Δ U| ≤ 1 := by
    have := hf U; have := P.mem ((∑ i ∈ U, v i)/ρ)
    exact abs_le.mpr ⟨by simp only [Δ,gT]; linarith,by simp only [Δ,gT]; linarith⟩
  have hΔ₀ (U : Finset (Fin N)) (hU : 1 < |∑ i ∈ U, v i|) : Δ U = 0 := by
    simp only [Δ,gT]
    rw [hfH U (by linarith),far _ (by
      rw [abs_div,abs_of_pos hρ₀,lt_div_iff₀ hρ₀]; nlinarith)]
    unfold rowHalf; ring
  -- the `L²` norm
  have hL₂ : Real.sqrt (setMean d m fun U => (Δ U)^2) ≤ ε/(8*C) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have b₁ := gap_square_mean P h hf
    rw [← hρ] at b₁
    have b₂ := near_mass hκ hκ₁ h hd (by linarith [hτ₀'])
    rw [← hρ] at b₂
    set Q := setMean d m (fun U => if |(∑ i ∈ U, v i)/ρ| ≤ κ then 1 else 0)
    have b₃ : 4/κ*steinErr d N τ ≤ θ/4*τ := by
      have : 4/κ*steinErr d N τ ≤ 4/κ*(648*ω*τ) :=
        mul_le_mul_of_nonneg_left es₁ (by positivity)
      refine this.trans ?_
      have e : 4/κ*(648*ω*τ) = (4*648*ω)/κ*τ := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hτ.le
      rw [div_le_iff₀ hκ]; linarith
    have b₄ : Q ≤ θ/2 := by
      have b₅ := mul_le_mul_of_nonneg_right hκ₃ hτ.le
      have : τ*Q ≤ τ*(θ/2) := by linarith
      exact le_of_mul_le_mul_left this hτ
    linarith
  -- the two cutoffs
  have hcut : cutoffMean d m v R f = cutoffMean d m v R gT+
      ∫ s in (-R)..R, (1:ℝ)*rowMean d m v (rowRate d) s Δ := by
    have e₀ (s : ℝ) : (1:ℝ)*rowMean d m v (rowRate d) s Δ =
        rowMean d m v (rowRate d) s f-rowMean d m v (rowRate d) s gT := by
      rw [one_mul]; exact rowMean_sub v _ s rowRate_floor.le f gT
    simp only [e₀]
    rw [intervalIntegral.integral_sub ((rowMean_continuous v f).intervalIntegrable _ _)
      ((rowMean_continuous v gT).intervalIntegrable _ _)]
    unfold cutoffMean; ring
  have k₁ := hw h Δ hΔ₁ hΔ₀ (fun _ => 1) continuous_const
    (fun s => by simp)
  have k₂ := smooth_cutoff h hRW hR₇ hB₂ (hprof ρ r₁ r₂)
  change |cutoffMean d m v R gT+halfCubic d v| ≤ _ at k₂
  have k₃ := hodd h
  rw [← hρ] at k₃
  have hW (U : Finset (Fin N)) : ∫ s, (fun _ : ℝ => (1:ℝ)) s*rowTilt d v s U =
      tiltMass (ρ^2) (∑ i ∈ U, v i) := by
    simp only [one_mul]; exact integral_tilt (by positivity) _
  simp only [hW] at k₁
  have k₅ := weight_mean P h hδ₁ hfH
  rw [← hρ] at k₅
  -- collect
  have k₅ : |(setMean d m fun U => Δ U*tiltMass (ρ^2) (∑ i ∈ U, v i))-ρ*(rootTau*(setMean d m f-1/2)+
      uniMean d m v (fun x => oddGap g (x/ρ)))| ≤
        6*δ*setMean d m (fun U => |f U-rowHalf v U| *|∑ i ∈ U, v i|) := k₅
  have j₁ : |ρ*(uniMean d m v (fun x => oddGap g (x/ρ)))-halfCubic d v/3| ≤
      6*κ*τ+B₁*steinErr d N τ := by
    have e₁ : ρ*(uniMean d m v (fun x => oddGap g (x/ρ)))-halfCubic d v/3 =
        ρ*(uniMean d m v (fun x => oddGap g (x/ρ))-halfCubic d v/ρ/3) := by field_simp
    rw [e₁,abs_mul,abs_of_pos hρ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) r₂).trans k₃
  have m₁ : 6*κ*τ ≤ ε/8*τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
  have m₂ : B₁*steinErr d N τ ≤ ε/8*τ := by
    refine (mul_le_mul_of_nonneg_left es₁ (by linarith)).trans ?_
    have : B₁*(648*ω) ≤ ε/8 := by linarith
    have := mul_le_mul_of_nonneg_right this hτ.le; linarith
  have m₃ : 40*B₂*stepErr d N τ ≤ ε/8*τ := by
    refine (mul_le_mul_of_nonneg_left es₂ (by linarith)).trans ?_
    have : 80*B₂*Real.exp 60*ω ≤ ε/8 := by linarith
    have := mul_le_mul_of_nonneg_right this hτ.le; linarith
  have m₄ : 40*B₂*endErr R ≤ ε/8*τ := by
    refine (mul_le_mul_of_nonneg_left hend (by linarith)).trans ?_
    have a₁ : 40*B₂*(3*τ) ≤ 40*B₂*ω := mul_le_mul_of_nonneg_left t₂ (by linarith)
    have a₂ : 40*B₂*ω ≤ ε/8 := by linarith
    have := mul_le_mul_of_nonneg_right (a₁.trans a₂) hτ.le
    linarith
  have m₅ : C*(τ*Real.sqrt (setMean d m fun U => (Δ U)^2)+τ^2) ≤ ε/8*τ+ε/8*τ := by
    have a₁ : C*Real.sqrt (setMean d m fun U => (Δ U)^2) ≤ ε/8 := by
      refine (mul_le_mul_of_nonneg_left hL₂ hC₀.le).trans (le_of_eq ?_)
      field_simp
    have a₂ := mul_le_mul_of_nonneg_right a₁ hτ.le
    have a₃ := mul_le_mul_of_nonneg_right t₃ hτ.le
    linarith
  rw [hcut]
  have n₁ := abs_le.mp k₁; have n₂ := abs_le.mp k₂; have n₃ := abs_le.mp k₅
  have n₄ := abs_le.mp j₁
  have n₅ : 0 ≤ ε*τ := by positivity
  clear_value ρ
  generalize setMean d m (fun U => Δ U*tiltMass (ρ^2) (∑ i ∈ U, v i)) = X₁ at *
  generalize uniMean d m v (fun x => oddGap g (x/ρ)) = X₂ at *
  generalize (∫ s in (-R)..R, (1:ℝ)*rowMean d m v (rowRate d) s Δ) = X₃ at *
  generalize cutoffMean d m v R gT = X₄ at *
  rw [abs_le]
  constructor <;> linarith

end WindowHomogeneous
