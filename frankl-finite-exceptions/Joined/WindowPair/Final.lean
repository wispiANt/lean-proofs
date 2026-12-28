module

public import Joined.WindowHomogeneous.SectionSixteen
public import Joined.WindowPair.ExcessBound
public import Joined.WindowPair.Lemma172
public import Joined.WindowPair.LinearRead
public import Joined.WindowPair.Sequence

@[expose] public section

/-! Proposition 17.1 for the pair of rows with the leaf test of a homogeneous sequence. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter Window Window.Location
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

section Steps
variable {d k N n : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R δ : ℝ} {f : Finset (Fin N) → ℝ}

/-- The constant of the steps, `c` being the constant of (16.3). -/
noncomputable def stepK (c : ℝ) : ℝ := pathK+2400*momK+crossK+500*c+excessK

theorem stepK_large {c : ℝ} (hc : 1 ≤ c) : pathK ≤ stepK c ∧ 2400*momK ≤ stepK c ∧
    crossK ≤ stepK c ∧ 500*c ≤ stepK c ∧ excessK ≤ stepK c ∧ 1 ≤ stepK c := by
  have h₁ := pathK_large
  have h₂ := momK_large.2.2.2.2
  have h₃ : 0 ≤ crossK := by
    unfold crossK; have := normK_nonneg; have := errK_nonneg; positivity
  have h₄ : 0 ≤ endK := by
    unfold endK; have := momK_large.1; have := momK_large.2.1; have := lastK_large; positivity
  have h₅ : 0 ≤ excessK := by unfold excessK; positivity
  unfold stepK
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The steps of §17 for one pair of rows. -/
theorem PairRows.steps (h : PairRows d k N n v τ R f) (hδ : 0 ≤ δ)
    (hoff : ∀ U, δ < |∑ i ∈ U, v i| → f U = thresholdTest v U)
    (hends : Real.exp (-(1/576)*(R-1)^2) ≤ τ^2)
    (hl₁ : lossRate 10 τ (n:ℝ) (d/((N:ℝ)-d)) ≤ 1/2000)
    (hl₂ : lossRate 10 τ (n:ℝ) (1/2) ≤ 1/2+1/100) {c p : ℝ} (hc : 1 ≤ c) (hp : 0 ≤ p)
    (hQ : LinearCounts k R f v 10 (rowRate d) (n:ℝ) d (c*p)) :
    PairSteps (pairLaw d k n v) (trialU R) (scoreU h.win.R0 v) (trialSum R f) (trialZ R f v)
      (fun ω => trialZB R f v ω 0) (fun ω => trialZB R f v ω (cutA R f ω)) (2*R+N*τ) (stepK c) δ τ
        (∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v) p := by
  obtain ⟨c₁,c₂,c₃,c₄,c₅,-⟩ := stepK_large hc
  have hR := h.R1
  have hτ := h.win.τ0
  have hN : 0 ≤ N*τ := by positivity
  set H := ∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v with hH
  have hH₀ : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hs : Real.sqrt H^2 = H := Real.sq_sqrt hH₀
  have hs₀ := Real.sqrt_nonneg H
  have hcov := pair_covariance h.win hQ
  have hproj := fun (ψ : UData N (rowRate d) R → ℝ) (hψ : Measurable ψ)
    (hD : ∀ y, |ψ y| ≤ 2*(2*R+N*τ)) => pair_projection h.win hQ hψ hD
  rw [← hH] at hcov
  exact {
    mu := trialU_measurable
    mg := (setScore_measurable v).comp ((measurable_pi_apply _).comp measurable_snd)
    mS := h.mT.add h.mQ
    mZ := trialZ_measurable hR.le
    mZ' := trialZB_measurable hR.le measurable_const
    mW := h.mZT
    bg := fun y => (h.bA _).trans (by linarith)
    bS := fun ω => (abs_add_le _ _).trans (by linarith [h.bT ω,h.bQ ω])
    bZ := fun ω => (h.bZ ω).trans (by linarith)
    bZ' := fun ω => (h.bZB _ ω).trans (by linarith)
    bW := fun ω => (h.bZB _ ω).trans (by linarith)
    sq := rfl
    split := h.split.trans (mul_le_mul_of_nonneg_right c₁ hτ.le)
    sqW := h.claim_sq.trans (add_le_add_right (mul_le_mul_of_nonneg_right c₂ hτ.le) _)
    cross := h.claim_cross.trans (mul_le_mul_of_nonneg_right c₃ (by positivity))
    cov := by
      refine hcov.trans ?_
      have h₁ : lossRate 10 τ (n:ℝ) (d/((N:ℝ)-d))*H ≤ 1/2000*H := mul_le_mul_of_nonneg_right hl₁ hH₀
      have h₂ := mul_le_mul_of_nonneg_right c₄ hp
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c) hp]
    proj := by
      intro ψ hψ hD
      refine (hproj ψ hψ hD).trans (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right hl₂ hs₀) ?_) (Real.sqrt_nonneg _))
      rw [Real.sqrt_mul (by linarith)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have : Real.sqrt c ≤ c := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
      linarith
    excess := (h.excess hδ hoff hends).trans (mul_le_mul_of_nonneg_right c₅ hτ.le) }
end Steps

/-- The window of the pair for small `τ`. -/
theorem small_window {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1/10^32) :
    τ*(⌈2*winR 36 τ⌉₊:ℝ) ≤ 1/10^12 ∧ Real.exp (-(1/576)*(winR 36 τ-1)^2) ≤ τ^2 := by
  have hs := Real.sqrt_nonneg τ
  have hs' := Real.sq_sqrt hτ.le
  have hs₁ : Real.sqrt τ ≤ 1/10^16 := Real.sqrt_le_iff.mpr ⟨by positivity,by norm_num at hτ₁ ⊢; linarith⟩
  set L := Real.log (1/τ) with hL
  have hL₁ : 1 ≤ L := by
    rw [hL,Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hτ]
    have := Real.exp_one_lt_d9
    nlinarith
  have hq := Real.sq_sqrt (by linarith : 0 ≤ L)
  have hq₁ : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL₁
  constructor
  · have h₁ : L ≤ 1/τ := Real.log_le_self (by positivity)
    have h₂ : Real.sqrt τ*Real.sqrt L ≤ 1 := by
      rw [← Real.sqrt_mul hτ.le]
      refine Real.sqrt_le_one.mpr ?_
      calc τ*L ≤ τ*(1/τ) := mul_le_mul_of_nonneg_left h₁ hτ.le
        _ = 1 := by field_simp
    have h₃ : (⌈2*winR 36 τ⌉₊:ℝ) ≤ 2*winR 36 τ+1 :=
      (Nat.ceil_lt_add_one (by unfold winR; positivity)).le
    have h₄ : winR 36 τ = 36*Real.sqrt L := rfl
    have h₅ : τ*Real.sqrt L ≤ Real.sqrt τ := by
      calc τ*Real.sqrt L = Real.sqrt τ*(Real.sqrt τ*Real.sqrt L) := by rw [← mul_assoc,← sq,hs']
        _ ≤ Real.sqrt τ*1 := mul_le_mul_of_nonneg_left h₂ hs
        _ = _ := mul_one _
    rw [h₄] at h₃ ⊢
    have h₆ := mul_le_mul_of_nonneg_left h₃ hτ.le
    norm_num at hs₁ hτ₁ ⊢
    nlinarith
  · have h₁ : τ^2 = Real.exp (-(2*L)) := by
      rw [hL,one_div,Real.log_inv,show -(2*-Real.log τ) = ((2:ℕ):ℝ)*Real.log τ by push_cast; ring,
        Real.exp_nat_mul,Real.exp_log hτ]
    rw [h₁]
    refine Real.exp_le_exp.mpr ?_
    change -(1/576)*(36*Real.sqrt L-1)^2 ≤ _
    nlinarith

theorem window_le {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    τ*(⌈2*winR 36 τ⌉₊:ℝ) ≤ 73*Real.sqrt τ := by
  have hs := Real.sqrt_nonneg τ
  have hs' := Real.sq_sqrt hτ.le
  have hs₁ : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr hτ₁
  have hw : 0 ≤ winR 36 τ := by unfold winR; positivity
  have h₃ : (⌈2*winR 36 τ⌉₊:ℝ) ≤ 2*winR 36 τ+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h₁ : Real.log (1/τ) ≤ 1/τ := Real.log_le_self (by positivity)
  have h₂ : Real.sqrt τ*Real.sqrt (Real.log (1/τ)) ≤ 1 := by
    rw [← Real.sqrt_mul hτ.le]
    refine Real.sqrt_le_one.mpr ?_
    calc τ*Real.log (1/τ) ≤ τ*(1/τ) := mul_le_mul_of_nonneg_left h₁ hτ.le
      _ = 1 := by field_simp
  have h₅ : τ*Real.sqrt (Real.log (1/τ)) ≤ Real.sqrt τ := by
    calc τ*Real.sqrt (Real.log (1/τ)) =
          Real.sqrt τ*(Real.sqrt τ*Real.sqrt (Real.log (1/τ))) := by rw [← mul_assoc,← sq,hs']
      _ ≤ Real.sqrt τ*1 := mul_le_mul_of_nonneg_left h₂ hs
      _ = _ := mul_one _
  have h₆ := mul_le_mul_of_nonneg_left h₃ hτ.le
  unfold winR at h₆ ⊢
  nlinarith

theorem loss_aux {a b x y r κ : ℝ} (hκ : 0 < κ) (h₂ : a+2*x < κ/2) (h₃ : y ≤ x) (h₄ : r ≤ κ/2)
    (h₅ : b ≤ a) : b+r+2*y ≤ κ ∧ b+1/2+2*y ≤ 1/2+κ := by constructor <;> linarith

/-- The losses in 17.2 are `o(1)`. -/
theorem eventually_loss {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in atTop, lossRate 10 (s.tau i) ⌈2*winR 36 (s.tau i)⌉₊ (s.d i/((s.N i:ℝ)-s.d i)) ≤ κ ∧
      lossRate 10 (s.tau i) ⌈2*winR 36 (s.tau i)⌉₊ (1/2) ≤ 1/2+κ := by
  have h₁ : Tendsto (fun i => 5840*Real.sqrt (s.tau i)+2*Real.sqrt (1460*Real.sqrt (s.tau i))) atTop
      (𝓝 (5840*Real.sqrt 0+2*Real.sqrt (1460*Real.sqrt 0))) := by
    have h₀ := (Real.continuous_sqrt.tendsto 0).comp hs.2.2.2.1
    exact (h₀.const_mul 5840).add (((Real.continuous_sqrt.tendsto _).comp
      (h₀.const_mul 1460)).const_mul 2)
  simp only [Real.sqrt_zero,mul_zero,add_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds (half_pos hκ)),
    (tau_within hs).eventually (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)),
    eventually_good hs,hs.1.eventually_ge_atTop (⌈2/κ⌉₊+2)] with i h₂ hτ hi hr
  have w := window_le hτ.1 hτ.2.le
  have hw : 0 ≤ s.tau i*(⌈2*winR 36 (s.tau i)⌉₊:ℝ) := mul_nonneg hτ.1.le (Nat.cast_nonneg _)
  have h₃ : Real.sqrt (2*10*s.tau i*(⌈2*winR 36 (s.tau i)⌉₊:ℝ)) ≤
      Real.sqrt (1460*Real.sqrt (s.tau i)) := Real.sqrt_le_sqrt (by linarith)
  have h₄ : (s.d i:ℝ)/((s.N i:ℝ)-s.d i) ≤ κ/2 := by
    have hd : (0:ℝ) < s.d i := by exact_mod_cast hi.d_pos
    have h₅ : (s.N i:ℝ) = s.r i*s.d i := by simp only [HomogeneousSequence.N,Nat.cast_mul]
    have h₆ : 2/κ+2 ≤ (s.r i:ℝ) := by
      have : ((⌈2/κ⌉₊+2:ℕ):ℝ) ≤ s.r i := by exact_mod_cast hr
      push_cast at this; linarith [Nat.le_ceil (2/κ)]
    have h₇ : 0 < 2/κ := by positivity
    have h₈ : (s.N i:ℝ)-s.d i = (s.r i-1)*s.d i := by rw [h₅]; ring
    rw [h₈,div_le_iff₀ (mul_pos (by linarith) hd)]
    have h₉ : 1 ≤ κ/2*((s.r i:ℝ)-1) := by
      calc (1:ℝ) = κ/2*(2/κ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h₀ := Real.sqrt_nonneg (s.tau i)
  have h₅ : 2*(2*10*s.tau i*(⌈2*winR 36 (s.tau i)⌉₊:ℝ)) ≤ 5840*Real.sqrt (s.tau i) := by linarith
  unfold lossRate
  exact loss_aux hκ h₂ h₃ h₄ h₅

/-- `𝖦`: the mean gain of two conditionally independent trials of a pair of rows of the leaf test,
given the data of the union path. -/
noncomputable def leafGain (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : ℝ :=
  open Classical in
  let R := winR 36 (s.tau i)
  let P := trialLaw (s.d i) (s.N i-3*s.d i) (s.coeff i) 10 (rowRate (s.d i)) (⌈2*R⌉₊:ℝ)
  if h : IsProbabilityMeasure P then
    haveI := h
    trialGain (trialSum R (leafRow s η δ i)) (trialU R) P
  else 0

/-- The pair of rows at every large index. -/
theorem eventually_rows {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {η δ : ℝ} (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) : ∀ᶠ i in atTop, ∀ [NeZero (s.d i)],
      PairRows (s.d i) (s.N i-3*s.d i) (s.N i) ⌈2*winR 36 (s.tau i)⌉₊ (s.coeff i) (s.tau i)
        (winR 36 (s.tau i)) (leafRow s η δ i) ∧
      s.N i-2*s.d i = s.d i+(s.N i-3*s.d i) ∧
      Real.exp (-(1/576)*(winR 36 (s.tau i)-1)^2) ≤ s.tau i^2 ∧
      lossRate 10 (s.tau i) ⌈2*winR 36 (s.tau i)⌉₊ (s.d i/((s.N i:ℝ)-s.d i)) ≤ 1/2000 ∧
      lossRate 10 (s.tau i) ⌈2*winR 36 (s.tau i)⌉₊ (1/2) ≤ 1/2+1/100 := by
  obtain ⟨t,ht,k⟩ := setup_winR (R₀ := 36) le_rfl
  filter_upwards [eventually_scores hs,(tau_within hs).eventually (Ioo_mem_nhdsGT ht),
    (tau_within hs).eventually (Ioo_mem_nhdsGT (show (0:ℝ) < 1/10^32 by positivity)),
    hs.1.eventually_ge_atTop 4001] with i hi hτ hτ' hr _
  have S := k _ hτ.1 hτ.2 hi.2
  obtain ⟨w₁,w₂⟩ := small_window hτ'.1 hτ'.2.le
  have hd : 0 < s.d i := NeZero.pos _
  have hN : 3*s.d i ≤ s.N i := Nat.mul_le_mul_right _ (by omega : 3 ≤ s.r i)
  have e : s.N i-2*s.d i = s.d i+(s.N i-3*s.d i) := by omega
  set τ := s.tau i
  set R := winR 36 τ
  set n := ⌈2*R⌉₊
  have hR : 72 ≤ R := S.large
  have hn : 2*R ≤ n := Nat.le_ceil _
  have hτ₀ : 0 < τ := hτ.1
  have hw : 0 ≤ τ*(n:ℝ) := by positivity
  norm_num at w₁
  have hroot : Real.sqrt (2*10*τ*n) ≤ 1/20000 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by norm_num; nlinarith⟩
  refine ⟨⟨e ▸ S,⟨by omega,hd,rowRate_pos.le,by norm_num,hτ₀,by linarith,by linarith,hn,S.scores.bd,
    by nlinarith⟩,by norm_num; nlinarith,leafRow_shift hi.1,leafRow_test hi.1 hη hηδ hδ⟩,e,w₂,?_,?_⟩
  · have h₁ : (s.d i:ℝ)/((s.N i:ℝ)-s.d i) ≤ 1/4000 := by
      have h₂ : (4001:ℝ)*s.d i ≤ s.N i := by exact_mod_cast Nat.mul_le_mul_right (s.d i) hr
      have h₃ : (0:ℝ) < s.d i := by exact_mod_cast hd
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    unfold lossRate
    nlinarith
  · unfold lossRate
    nlinarith

/-- The steps of §17 hold for the leaf rows, with one constant. -/
theorem pair_at : ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ : ℝ} {q : ℕ} {s : HomogeneousSequence} {ε : ℝ}, 0 < δ →
    δ ≤ 1 → 1 ≤ q → s.Valid ε → ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop,
      PairAt.{0,0} C δ κ q s (leafGain s (cut δ q) δ) i := by
  obtain ⟨C₂,-,k₂⟩ := leaf_square
  obtain ⟨C₃,hC₃,k₃⟩ := leaf_projection
  refine ⟨stepK C₃,(stepK_large hC₃).2.2.2.2.2,fun {δ q s ε} hδ hδ₁ hq hs κ hκ => ?_⟩
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hη : 0 < cut δ q := by unfold cut; positivity
  have hηδ : cut δ q ≤ δ := div_le_self hδ.le (by linarith)
  filter_upwards [eventually_rows hs hη hηδ hδ₁,k₂ hs hη hηδ hδ₁ κ hκ,k₃ hs hη hηδ hδ₁,
    eventually_scores hs] with i h₁ h₂ h₃ hi
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  obtain ⟨h,e,hends,hl₁,hl₂⟩ := h₁
  have hread : LeafRead s (cut δ q) δ i (pairLaw (s.d i) (s.N i-3*s.d i) ⌈2*winR 36 (s.tau i)⌉₊
      (s.coeff i)) (fun ω => ω.1.1.1.val) (fun ω => stateA ω.1 0)
        (cutA (winR 36 (s.tau i)) (leafRow s (cut δ q) δ i)) := by
    unfold LeafRead; rw [e]; exact h.read
  have hp : 0 ≤ price s δ q i := by
    unfold price
    have := WindowPair.leafProjection_nonneg s (cut δ q) δ i
    have : 0 ≤ leafDiscrepancy s (cut δ q) δ i := leafDiscrepancy_nonneg
    have := h.win.τ0
    positivity
  have hQ := linear_counts (f := leafRow s (cut δ q) δ i) h.win
    (Q := C₃*price s δ q i) (by positivity) (h₃ hread)
  have hst := h.steps hδ.le (fun U hU => leafRow_off hη hηδ U hU) hends hl₁ hl₂ hC₃ hp hQ
  have hprob := h.prob
  refine ⟨_,_,_,_,_,hprob,_,_,_,_,_,_,_,_,hst,?_,?_⟩
  · unfold leafGain; exact dif_pos hprob
  · have h₄ := (h₂ hread).1
    have h₅ : s.tau i ≤ s.xi i := by
      unfold HomogeneousSequence.xi
      have h₇ : 0 ≤ s.discrepancy i := discrepancy_nonneg
      have h₈ : 0 ≤ s.projection i := by
        apply Real.sSup_nonneg
        rintro a ⟨w,-,-,-,rfl⟩
        exact sq_nonneg _
      have := abs_nonneg (s.mu i)
      linarith
    have h₆ := mul_le_mul_of_nonneg_left h₅ hκ.le
    change _ ≤ (∫ ω, trialZ _ _ _ ω^2 ∂_)+_
    have h₇ : 4*leafDiscrepancy s (cut δ q) δ i-κ*s.tau i ≤
      ∫ ω, trialZ (winR 36 (s.tau i)) (leafRow s (cut δ q) δ i) (s.coeff i) ω^2
        ∂pairLaw (s.d i) (s.N i-3*s.d i) ⌈2*winR 36 (s.tau i)⌉₊ (s.coeff i) := h₄
    linarith

/-- **Proposition 17.1** for the actual pair of rows. -/
theorem pair_gain : ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1/10 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ q : ℕ, 1 ≤ q → ∀ (s : HomogeneousSequence) (ε : ℝ), s.Valid ε →
      PairGain C δ q s (leafGain s (cut δ q) δ) := by
  obtain ⟨C,hC,h⟩ := pair_at
  obtain ⟨C',δ₀,h₁,h₂,h₃,h₄⟩ := pairGain_of_steps.{0,0} hC
  exact ⟨C',δ₀,h₁,h₂,h₃,fun δ hδ hδ' q hq s ε hs =>
    h₄ δ q s _ hδ hδ' (h hδ (by linarith) hq hs)⟩

/-- The gain is a mean of absolute values. -/
theorem leafGain_nonneg (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : 0 ≤ leafGain s η δ i := by
  unfold leafGain
  dsimp only
  split_ifs
  · exact trialGain_nonneg _ _ _
  · exact le_rfl

/-- The row `A` of the pair has the mean cutoff `leafCutoff` of (16.1). -/
theorem pair_mean {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {η δ : ℝ} (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) : ∀ᶠ i in atTop,
      ∫ ω, cutA (winR 36 (s.tau i)) (leafRow s η δ i) ω ∂trialLaw (s.d i) (s.N i-3*s.d i)
        (s.coeff i) 10 (rowRate (s.d i)) (⌈2*winR 36 (s.tau i)⌉₊:ℝ) = leafCutoff s η δ i := by
  filter_upwards [eventually_rows hs hη hηδ hδ,leaf_mean hs η δ,eventually_scores hs] with i h₁ h₂ hi
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  obtain ⟨h,e,-⟩ := h₁
  refine h₂ (L := fun ω => ω.1.1.1.val) (U₀ := fun ω => stateA ω.1 0) ?_
  unfold LeafRead; rw [e]; exact h.read
end WindowPair
