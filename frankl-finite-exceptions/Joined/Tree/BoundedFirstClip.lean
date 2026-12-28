module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Tree.ActualTreeMeanExactDensity
public import Joined.Tree.BoundedClipError
public import Joined.Tree.BoundedWidthRankLimit
public import Joined.Tree.PureClippedLeafLower
public import Joined.Tree.PureDeletedClipMean
public import Joined.Tree.PureDeletedRootBudget
public import Joined.Tree.PureTreeGeometry

@[expose] public section

open Filter Finset Window WindowRanks
open scoped BigOperators Topology

namespace WindowTree

section

attribute [local instance] Classical.propDecidable

/-- The simultaneous first-clip estimates at a specified short-width threshold. -/
def BoundedFirstClipEstimate (c₁ δ₀ : ℝ) : Prop :=
    letI : CharZero ℝ := Last.Lev.averagingCharZero
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
        ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ L₀ : ℕ, ∀ L ≥ L₀,
        ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
          let A := clippedOrderData (v i) hm (s.family i) L (4*q*L) 8 q
          (|𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε) ∧
          ∀ d ≤ (s.params i).r/500, ∃ A' : CompletedOrderData ((v i).m-d) (v i).N (s.params i).n,
            A'.family = s.family i ∧ A'.K = K i ∧ A'.g = (v i).g ∧
            A'.L = L ∧ A'.M = 4*q*L ∧ A'.J = 8 ∧ A'.q = q ∧
            StrictMono A'.inside ∧ A'.outside = A.outside ∧
            univ.map A'.inside = (univ.map A.inside) \ initialSegment (s.params i).n d ∧
            |𝔼 π, (A'.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A'.pairGain ≤ ε ∧
            ∀ z ∈ Ioc (-(4*q*L : ℕ) : ℤ) (L : ℤ),
              let k := ((K i : ℤ)+z).toNat
              let l := (((v i).g : ℤ)-z).toNat
              let p := density (productSlice (v i).m (v i).N k l)
                (· ∉ acceptedProductSlice A.inside A.outside (s.family i) k l)
              let p' := density (productSlice ((v i).m-d) (v i).N k l)
                (· ∉ acceptedProductSlice A'.inside A'.outside (s.family i) k l)
              0 ≤ p-p' ∧ p-p' ≤ ε

end

/-- The initial rejection estimate used by the fixed-rank bootstrap. -/
def BoundedInitialRankEstimate (c₁ δ₀ : ℝ) : Prop :=
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
        let v i := Split.pure (s.params i) (K i)
        let w := ShortWidth s δ₀ K
        ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
          ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
            ∀ᶠ i in atTop, (v i).reject (s.family i) k ≤ C/(k : ℝ)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
/-- The first clip and the rank estimates use the same short-width threshold. -/
theorem bounded_deleted_first_clip_joint (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧ Stmt_22_4 c₁ δ₀ ∧ BoundedInitialRankEstimate c₁ δ₀ ∧
      BoundedFirstClipEstimate c₁ δ₀ := by
  obtain ⟨δ₀,hδ,h22,hbound⟩ := bounded_width_rank_limit c₁ hc₁
  obtain ⟨Cp,hCp,hpos⟩ := growing_rank_positive_input_of_tail c₁ δ₀ hδ.1.le h22 3 (by decide)
  refine ⟨δ₀,hδ,h22,hbound,?_⟩
  intro s K hset v w B hB hw ε hε
  have hH : Tendsto (fun i => (v i).H) atTop (𝓝 0) :=
    (short_width_scales hset.1 hset.2.2.1 hc₁ hset.2.2.2.2.1 rank_ratios).1
  obtain ⟨D,hD,hd⟩ := hbound s K hset B hB hw
  let q₀ := ⌈max (8001 : ℝ) (48*(8+640*D)/ε)⌉₊
  refine ⟨q₀,?_⟩
  intro q hq
  have hq' : max (8001 : ℝ) (48*(8+640*D)/ε) ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have hq₈ : 1000*8 < q := by
    have hh := (le_max_left _ _).trans hq'
    exact_mod_cast (show (8000 : ℝ) < q by linarith only [hh])
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqsmall : (8+640*D)/(q : ℝ) ≤ ε/48 := by
    have hq' := (le_max_right _ _).trans hq'
    have hh := (div_le_iff₀ hε).mp hq'
    exact (div_le_iff₀ hq₀).mpr (by linarith only [hh])
  have hqterm : (8 : ℝ)/q+640*D/(q : ℝ)^6 ≤ ε/48 := by
    have hqpow : (q : ℝ) ≤ (q : ℝ)^6 := by
      simpa only [pow_one] using pow_le_pow_right₀ hq₁ (show (1 : ℕ) ≤ 6 by decide)
    refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hq₀ hqpow)).trans ?_
    rwa [← add_div]
  let h : ℝ := 513/256
  obtain ⟨C,E,e,δtree,ηtree,k₀,hC,hE,he,hδtree,hηtree,htree⟩ :=
    actual_tree_mean_exact_density 8 q (by decide) hq₈ h (by norm_num [h]) (by norm_num [h])
  have hu : Tendsto (fun L : ℕ => 1/(L : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hdL : Tendsto (fun L : ℕ => D/L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,one_div,one_mul] using hu.const_mul D
  have heL : Tendsto (fun L : ℕ => (D/L)^e) atTop (𝓝 0) := by
    have hh : ContinuousAt (fun t : ℝ => t^e) 0 := Real.continuousAt_rpow_const 0 e (Or.inr he.le)
    simpa only [Function.comp_def,Real.zero_rpow he.ne'] using hh.tendsto.comp hdL
  have htL : Tendsto (fun L : ℕ => 4*(q : ℝ)*E*D*(D/L)^e) atTop (𝓝 0) := by
    simpa only [mul_zero] using heL.const_mul (4*(q : ℝ)*E*D)
  have hpL : Tendsto (fun L : ℕ => Cp*B*(B/L)^3) atTop (𝓝 0) := by
    have hb := hu.const_mul B
    have hp := hb.pow 3
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_zero,zero_pow (by decide : (3:ℕ) ≠ 0)] using
      hp.const_mul (Cp*B)
  have Hlarge : ∀ᶠ L : ℕ in atTop, 2 ≤ L ∧ D/L ≤ δtree ∧
      4*(q : ℝ)*E*D*(D/L)^e ≤ ε/48 ∧ Cp*B*(B/L)^3 ≤ ε/12 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),hdL.eventually (gt_mem_nhds hδtree),
      htL.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/48)),
      hpL.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/12))] with L hL h₁ h₂ h₃
    exact ⟨hL,h₁.le,h₂.le,h₃.le⟩
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp Hlarge
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨hL₂,hδL,hfL,hUL⟩ := hL₀ L hL
  let M := 4*q*L
  let R := 8*q*L
  let η := min 1 c₁
  let C₀ := 2*(1+6/η+32/η^2)
  have hη : 0 < η := lt_min zero_lt_one hc₁
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hHR : Tendsto (fun i => (v i).H*(R : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hH.mul_const (R : ℝ)
  have hH₁ : ∀ᶠ i in atTop, (v i).H*(R : ℝ) < 1/(16*C₀) :=
    hHR.eventually (gt_mem_nhds (by positivity))
  have hH₂ : ∀ᶠ i in atTop, C₀*(v i).H*((L : ℝ)^2+(M : ℝ)^2) < ε/12 := by
    have he := (hH.const_mul C₀).mul_const ((L : ℝ)^2+(M : ℝ)^2)
    simp only [mul_zero,zero_mul] at he
    exact he.eventually (gt_mem_nhds (by positivity))
  have hRinv : ∀ᶠ i in atTop, 1/((s.params i).r : ℝ) < ε/48 := by
    have hf : Tendsto (fun i : ℕ => ((s.params i).r : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hset.1.2.1)
    have he := tendsto_inv_atTop_zero.comp hf
    simpa only [one_div,Function.comp_def] using he.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/48))
  have hKinv : ∀ᶠ i in atTop, C*((M : ℝ)^2/(K i : ℝ)) < ε/48 := by
    have hf : Tendsto (fun i : ℕ => (K i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hset.2.2.2.2.1.1
    have he := (tendsto_inv_atTop_zero.comp hf).const_mul (C*(M : ℝ)^2)
    simp only [Function.comp_def,mul_zero] at he
    have he' := he.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε/48))
    simpa only [div_eq_mul_inv,mul_assoc] using he'
  have hwindow := eventual_pure_tree_rank_window c₁ δ₀ ηtree hc₁ hηtree s K hset q k₀ (by omega)
  filter_upwards [hH₁,hH₂,hRinv,hKinv,hd L (by omega),hpos s K hset,hw,hwindow,
    eventual_clipped_rank_window c₁ δ₀ hc₁ s K hset] with i hi hi' hrinv hkinv hdl
    ⟨hwi,hp,_⟩ hwi' hwin ⟨hpop,hℓ,hHi,hroom⟩
  intro hm A
  have hiR : (R : ℝ) ≤ 1/(16*C₀*(v i).H) := by
    rw [← div_div]
    exact (le_div_iff₀ hHi).mpr (by linarith only [hi])
  obtain ⟨hroom',hshort⟩ := hroom R hiR
  have hiH : (R : ℝ) ≤ 1/(v i).H := by
    apply (le_div_iff₀ hHi).mpr
    have hC₁ : 1 ≤ C₀ := by
      dsimp only [C₀]
      have hh : 0 ≤ 6/η+32/η^2 := by positivity
      linarith only [hh]
    have hb : 1/(16*C₀) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hC₁])
    simpa only [mul_comm (v i).H (R : ℝ)] using hi.le.trans hb
  have hRL : R/(8*q) = L := by dsimp only [R]; exact Nat.mul_div_cancel_left L (by omega)
  have hRq : 16*q ≤ R := by
    dsimp only [R]
    calc
      _ = (8*q)*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hL₂
  have hwdata := hwin R hiH hRq
  dsimp only at hwdata
  rw [hRL] at hwdata
  obtain ⟨hr,hL',hMK,hMg,hO,hlarge,hk₀,hg₀,hRatio,_⟩ := hwdata
  have ha := hset.1.1 i
  obtain ⟨_,_,hσ,hτ,hdis,hsep,hcover⟩ := pure_tree_label_parts (v i) hm
  obtain ⟨hz₀,hzt,hg⟩ := pure_tree_root_budget (s.params i) (K i) 8 q hpop.count_le hm
    ha.2.1 ha.2.2.1 hr (by decide) hq₈
  have hI : (s.params i).r*K i ≤ (v i).m := by change _ ≤ (s.params i).t+_; omega
  have hrow : (v i).K+(v i).g = (s.params i).d := by
    have hh : K i ≤ (s.params i).d := hpop.count_le
    change K i+((s.params i).d-K i) = (s.params i).d
    omega
  have hLK : L ≤ (v i).K := by
    have hLM : L ≤ M := by
      dsimp only [M]
      simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ 4*q by omega)
    change 8*M ≤ (v i).K at hMK
    omega
  have hδeq := bad_pool_rank_rejection (v i) hm hpop.count_le (s.family i) L hLK
  have ht := htree A ha.2.2.2.2.2.1 ha.2.2.2.2.1 hσ hτ hdis hsep rfl rfl hr hL' rfl
    hMK hMg hI hO hcover rfl hg hz₀ (by simpa using hzt) rfl hrow hlarge hk₀ hg₀ hRatio
    (by exact hδeq.trans_le (hdl.trans hδL))
  change (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤ _ at ht
  let d := (v i).reject (s.family i) L
  have hdn : 0 ≤ d := by dsimp only [d,Split.reject]; positivity
  have hdl' : (L : ℝ)*d ≤ D := by
    have h := (le_div_iff₀ (by exact_mod_cast hL' : (0 : ℝ) < L)).mp hdl
    simpa only [mul_comm] using h
  have hft := bounded_clip_failure_error q 8 L M d D E e (by omega) (by decide)
    (by exact_mod_cast hL') hdn hD.le hE he (by simp [M,Nat.cast_mul]) hdl'
  simp only [A,clippedOrderData,CompletedOrderData.M,CompletedOrderData.K,CompletedOrderData.L,
    CompletedOrderData.g,CompletedOrderData.inside,CompletedOrderData.outside,CompletedOrderData.family,
    hδeq,Nat.cast_ofNat] at ht
  change (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤
    C*((M : ℝ)^2/K i)+8/q+1/((s.params i).r : ℝ)+
    160*(M : ℝ)*(d/(q : ℝ)^(8-1 : ℕ))+E*(M : ℝ)*d^(1+e) at ht
  have hupper : (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤ ε/6 := by
    norm_num only [Nat.reduceSub] at hft ht
    nlinarith only [ht,hft,hqterm,hrinv,hkinv,hfL,hε]
  have hl := pure_clipped_leaf_lower (s.params i) (K i) (s.family i) ha.2.2.2.2.2.1
    ha.2.2.2.2.1 (ha.2.2.2.2.2.2 (K i) hm) L M 8 q R
    (by dsimp [R]; exact Nat.le_mul_of_pos_left _ (by positivity))
    (by dsimp [M,R]; exact Nat.mul_le_mul_right _ (by omega)) η hη (min_le_left _ _)
    hm hpop.count_le (by have h := hpop.K_large; omega) hℓ.le
    ((mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans hpop.inside_gap)
    hpop.relative_g (hpop.relative_g.trans hpop.outside_gap) hroom' (by
      change 4*(C₀*(v i).H)*(R : ℝ) ≤ 1/4 at hshort
      change C₀*(v i).H*(R : ℝ) ≤ _
      linarith only [hshort])
  have hW : 0 < (v i).W 0 := actual_central_rank_weight_pos (v i) hm hpop.count_le
    (by exact_mod_cast (show ((v i).K : ℝ) ≤ (v i).m by
      have hh := hpop.inside_gap
      change ((v i).K : ℝ) ≤ ((v i).m : ℝ)-(v i).K at hh
      linarith only [hh,show 0 ≤ ((v i).K : ℝ) by positivity]))
    (by exact_mod_cast (show ((v i).g : ℝ) ≤ (v i).N by
      have hh := hpop.outside_gap
      linarith only [hh,show 0 ≤ ((v i).g : ℝ) by positivity]))
  have hU : (v i).upper (s.family i) L/(v i).W 0 ≤ ε/12 := by
    apply (div_le_iff₀ hW).mpr
    refine (hp L hL').trans ?_
    have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL'
    have hww : 0 ≤ w i := by linarith
    have hpw : (w i/(L : ℝ))^3 ≤ (B/L)^3 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hwi' hL₀.le) _
    have he := mul_le_mul (mul_le_mul_of_nonneg_left hwi' hCp.le) hpw
      (pow_nonneg (by positivity) _) (by positivity : 0 ≤ Cp*B)
    calc
      _ = (v i).W 0*(Cp*w i*(w i/L)^3) := by ring
      _ ≤ (v i).W 0*(ε/12) := mul_le_mul_of_nonneg_left (he.trans hUL) hW.le
      _ = _ := by ring
  have hl' : -(ε/6) ≤ 𝔼 π, (A.clippedCutoff 1 π : ℝ) := by
    change -((v i).upper (s.family i) L/(v i).W 0+
      C₀*(v i).H*((L : ℝ)^2+(M : ℝ)^2)) ≤ _ at hl
    linarith only [hU,hi',hl]
  have hgain := pure_tree_gain_nonneg A
  refine ⟨⟨abs_le.mpr ⟨by linarith only [hl',hε],by linarith only [hupper,hgain,hε]⟩,
    by linarith only [hupper,hl']⟩,?_⟩
  intro n₀ hn₀
  have hr₂ : 3 ≤ (s.params i).r := by
    have hq₃ : 3 ≤ q := by omega
    exact hq₃.trans ((Nat.le_mul_of_pos_right q (by omega)).trans hr)
  obtain ⟨hz₀',hzt',hg',hI',hwidth'⟩ := pure_deleted_tree_root_budget (s.params i) (K i) 8 q n₀
    hpop.count_le hm ha.2.1 ha.2.2.1 hr (by decide) hq₈ hn₀
  change (v i).m-n₀+n₀ = (v i).m at hwidth'
  have hD : n₀ ≤ (v i).m := by omega
  have hLM : L ≤ M := by
    dsimp only [M]
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ 4*q by omega)
  have hIK : (v i).K+L ≤ (v i).m-n₀ := by
    have hb := Nat.mul_le_mul_right (K i) hr₂
    change (s.params i).r*K i ≤ (v i).m-n₀ at hI'
    change K i+L ≤ _
    have hk : L ≤ K i := hLK
    omega
  have hOG : (v i).g+M ≤ (v i).N := by
    have hb := Nat.mul_le_mul_right (v i).g hr₂
    change 4*((s.params i).r*(v i).g) ≤ 5*(v i).N at hO
    change 8*M ≤ (v i).g at hMg
    omega
  change 8*M ≤ (v i).K at hMK
  change 8*M ≤ (v i).g at hMg
  obtain ⟨A',hAF,hAK,hAg,hAL,hAM,hAJ,hAq,hσ',hτ',hdis',hsep',hparts',hAinside,hAoutside,hbad',hμ,hμeq,hΔ⟩ :=
    pure_deleted_clip_mean (v i) hm (s.family i) ha.2.2.2.2.2.1 ha.2.2.2.2.1 hpop.count_le
      n₀ L M 8 q hD (by omega) (by omega) hIK hOG
  have hcard' : (univ \ ((univ.map A'.inside) ∪ (univ.map A'.outside))).card = n₀ := by
    rw [hparts',card_initialSegment (hD.trans hm)]
  have hD' : Admissible (s.params i) A'.family := by rw [hAF]; exact ha.2.2.2.2.2.1
  have hshift' : Shifted A'.family := by rw [hAF]; exact ha.2.2.2.2.1
  let d' := density (productSlice ((v i).m-n₀) (v i).N ((v i).K-L) ((v i).g+L))
      (· ∉ acceptedProductSlice A'.inside A'.outside (s.family i) ((v i).K-L) ((v i).g+L))
  have hd' : d' ≤ d := hbad' L hLK (by omega) (by omega)
  have hd'n : 0 ≤ d' := by dsimp only [d',density]; positivity
  have ht' := htree A' hD' hshift' hσ' hτ' hdis' hsep' hAJ hAq
    (by rwa [hAq]) (by rwa [hAL]) (by simp only [hAM,hAq,hAL,M])
    (by rwa [hAM,hAK]) (by rwa [hAM,hAg]) (by rwa [hAK]) (by rwa [hAg])
    hcard' (by rwa [hAK]) (by rwa [hAg]) hz₀' hzt' (by rw [hAJ,hAq])
    (by rwa [hAK,hAg]) (by rwa [hAK]) (by rwa [hAK,hAL]) (by rwa [hAg,hAL])
    (by rwa [hAK,hAM,hAL]) (by simpa only [hAK,hAg,hAL,hAF] using hd'.trans (hdl.trans hδL))
  simp only [hAK,hAM,hAL,hAg,hAF] at ht'
  change (𝔼 π, (A'.clippedCutoff 1 π : ℝ))+A'.pairGain/3 ≤
    C*((M : ℝ)^2/K i)+8/q+1/((s.params i).r : ℝ)+
    160*(M : ℝ)*(d'/(q : ℝ)^(8-1 : ℕ))+E*(M : ℝ)*d'^(1+e) at ht'
  have ht'' := ht'.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd' (by positivity))
      (by positivity)))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd'n hd' (by positivity)) (by positivity)))
  have hupper' : (𝔼 π, (A'.clippedCutoff 1 π : ℝ))+A'.pairGain/3 ≤ ε/6 := by
    norm_num only [Nat.reduceSub] at ht'' hft
    nlinarith only [ht'',hft,hqterm,hrinv,hkinv,hfL,hε]
  have hgain' := pure_tree_gain_nonneg A'
  change 0 ≤ (𝔼 π, (A'.clippedCutoff 1 π : ℝ))-(𝔼 π, (A.clippedCutoff 1 π : ℝ)) at hμ
  refine ⟨A',hAF,hAK,hAg,hAL,hAM,hAJ,hAq,hσ',hAoutside,hAinside,abs_le.mpr ⟨?_,?_⟩,?_,?_⟩
  · linarith only [hμ,hl',hε]
  · linarith only [hupper',hgain',hε]
  · linarith only [hupper',hμ,hl']
  · intro z hz k l p p'
    have hh := (hΔ z hz).2
    change p-p' ≤ (𝔼 π, (A'.clippedCutoff 1 π : ℝ))-(𝔼 π, (A.clippedCutoff 1 π : ℝ)) at hh
    exact ⟨(hΔ z hz).1,hh.trans (by linarith only [hupper',hgain',hl',hε])⟩

/-- The first clipped means and deletion estimates. -/
theorem bounded_deleted_first_clip (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
        ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ L₀ : ℕ, ∀ L ≥ L₀,
        ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
          let A := clippedOrderData (v i) hm (s.family i) L (4*q*L) 8 q
          (|𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε) ∧
          ∀ d ≤ (s.params i).r/500, ∃ A' : CompletedOrderData ((v i).m-d) (v i).N (s.params i).n,
            A'.family = s.family i ∧ A'.K = K i ∧ A'.g = (v i).g ∧
            A'.L = L ∧ A'.M = 4*q*L ∧ A'.J = 8 ∧ A'.q = q ∧
            StrictMono A'.inside ∧ A'.outside = A.outside ∧
            univ.map A'.inside = (univ.map A.inside) \ initialSegment (s.params i).n d ∧
            |𝔼 π, (A'.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A'.pairGain ≤ ε ∧
            ∀ z ∈ Ioc (-(4*q*L : ℕ) : ℤ) (L : ℤ),
              let k := ((K i : ℤ)+z).toNat
              let l := (((v i).g : ℤ)-z).toNat
              let p := density (productSlice (v i).m (v i).N k l)
                (· ∉ acceptedProductSlice A.inside A.outside (s.family i) k l)
              let p' := density (productSlice ((v i).m-d) (v i).N k l)
                (· ∉ acceptedProductSlice A'.inside A'.outside (s.family i) k l)
              0 ≤ p-p' ∧ p-p' ≤ ε := by
  obtain ⟨δ₀,hδ,_,_,h⟩ := bounded_deleted_first_clip_joint c₁ hc₁
  exact ⟨δ₀,hδ,h⟩


/-- The actual unmarked mean and pair gain are small in the bounded
first clip. The quantifiers choose q, then L, then the population
threshold. -/
theorem bounded_pure_first_clip (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
        ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ L₀ : ℕ, ∀ L ≥ L₀,
        ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
          let A := clippedOrderData (v i) hm (s.family i) L (4*q*L) 8 q
          |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε := by
  obtain ⟨δ₀,hδ,h⟩ := bounded_deleted_first_clip c₁ hc₁
  refine ⟨δ₀,hδ,?_⟩
  intro s K hs v w B hB hw ε hε
  obtain ⟨q₀,hq₀⟩ := h s K hs B hB hw ε hε
  refine ⟨q₀,fun q hq => ?_⟩
  obtain ⟨L₀,hL₀⟩ := hq₀ q hq
  exact ⟨L₀,fun L hL => (hL₀ L hL).mono (fun i hi hm => (hi hm).1)⟩



end WindowTree
