module

public import Joined.Cases.RejectionTail
public import Joined.Cases.Transfer
public import Joined.Tree.ActualCutoffMoments
public import Joined.Tree.GrowingClip

@[expose] public section

/-! The growing clip (§26.2) with the threshold as given
data and with any group count below the explicit one, read on `familyCutoff`. -/

open Filter Finset Window WindowRanks WindowShort WindowTree
open scoped BigOperators Topology

namespace WindowCases

theorem moment_constant_pos (j p : ℕ) {C : ℝ} (hj : 0 < j) (hC : 0 < C) :
    0 < (j : ℝ)*(2*(2+C*2^p)+2*C) := by positivity

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The clip and the moments of 26.2. -/
theorem growing_clip_of (c₁ : ℝ) (hc₁ : 0 < c₁) (δ₀ : ℝ) (hδ : δ₀ ∈ Set.Ioo 0 1)
    (h22 : Stmt_22_4 c₁ δ₀) (s : Sequence) (K : ℕ → ℕ) (hset : TailSetting s K c₁ δ₀) :
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      let H i := (v i).H
      let B i := 1+H i*(w i)^2
      let A i := w i/B i
      let q₁ i := 2*⌊(A i)^(1/100 : ℝ)⌋₊
      let L₁ i := ⌈w i*(A i)^(1/50 : ℝ)⌉₊
      Tendsto w atTop atTop →
      ∀ q L : ℕ → ℕ, (∀ᶠ i in atTop, 1 ≤ q i ∧ q i ≤ q₁ i) → (∀ᶠ i in atTop, L i = L₁ i) →
      let M i := 4*q i*L i
      Tendsto A atTop atTop ∧
        Tendsto (fun i => H i*M i) atTop (𝓝 0) ∧
        Tendsto (fun i => (M i : ℝ)^3/K i/B i) atTop (𝓝 0) ∧
        Tendsto (fun i => (v i).upper (s.family i) (L i)/((v i).W 0*B i)) atTop (𝓝 0) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, (L i : ℝ)*(v i).reject (s.family i) (L i) ≤ C*B i) ∧
        (∃ ρ : ℝ, ∀ᶠ i in atTop, 0 < L i ∧ L i ≤ M i ∧
          (M i : ℝ) ≤ ρ/H i ∧ (L i : ℝ) ≤ 1/H i ∧
          ∀ z ∈ Ioc (-(M i : ℤ)) (L i : ℤ),
            0 ≤ ((v i).K : ℤ)+z ∧ ((v i).K : ℤ)+z ≤ (v i).m ∧
            0 ≤ ((v i).g : ℤ)-z ∧ ((v i).g : ℤ)-z ≤ (v i).N) ∧
        (∀ b : ℝ, ∀ᶠ i in atTop, b*w i < L i) ∧
        Tendsto (fun i => B i*M i/(w i)^2) atTop (𝓝 0) ∧
        ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
          expectation (univ : Finset (ChainOrders (v i))) (fun o =>
            |(familyCutoff (v i) (s.family i) (M i) (L i) o : ℝ)|^12) ≤ F*(w i)^12 := by
  have h26 := pure_rejection_tail_of c₁ hc₁ δ₀ hδ h22
  intro v w H B A q₁ L₁ hw q L hqb hLe M
  have hwH : Tendsto (fun i => H i*w i) atTop (𝓝 0) := by
    simpa only [H,w,v,mul_comm] using
      short_width_scale_small hset.1 hset.2.2.1 hc₁ hδ.1 hset.2.2.2.2.1 rank_ratios hset.2.2.2.1
  let p := 1001
  let η := min 1 c₁
  have hη : 0 < η := lt_min zero_lt_one hc₁
  have hWin := eventual_clipped_rank_window c₁ δ₀ hc₁ s K hset
  have hH : ∀ᶠ i in atTop, 0 ≤ H i := hWin.mono fun _ h => h.2.2.1.le
  have hK : ∀ᶠ i in atTop, (0 : ℝ) < K i :=
    hWin.mono fun i hi => by exact_mod_cast ((by decide : 0 < 8).trans_le hi.1.K_large)
  have hwidth : ∀ᶠ i in atTop, 1/(K i : ℝ) ≤ 1*(H i)^2 := by
    filter_upwards [hWin,hK] with i ⟨_,hℓ,_,_⟩ hKi
    have hp : 0 < (v i).P := Real.sqrt_pos.mpr hKi
    have hh : 1/(v i).P ≤ H i := by dsimp only [H,Split.H]; linarith only [hℓ.le]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(v i).P) hh 2
    have he : (v i).P^2 = K i := Real.sq_sqrt hKi.le
    simpa only [one_mul,div_pow,one_pow,he] using hsq
  have hAS : Tendsto A atTop atTop := growing_clip_effective_width w H hw hwH hH
  have hgrow := growing_clip_scale_limits w H (fun i => (K i : ℝ)) 1 hw hwH hH hK (by norm_num) hwidth
  have hMle : ∀ᶠ i in atTop, (M i : ℝ) ≤ 4*(q₁ i : ℝ)*L₁ i := by
    filter_upwards [hqb,hLe] with i hq hL
    have : M i ≤ 4*q₁ i*L₁ i := by
      dsimp only [M]; rw [hL]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq.2)
    exact_mod_cast this
  have hBp : ∀ᶠ i in atTop, 0 < B i := hH.mono fun i hi => by dsimp only [B]; positivity
  have hHM : Tendsto (fun i => H i*(M i : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (hH.mono fun i hi => by positivity) ?_ hgrow.2.1
    filter_upwards [hMle,hH] with i h hi
    exact mul_le_mul_of_nonneg_left h hi
  have hM3 : Tendsto (fun i => (M i : ℝ)^3/K i/B i) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hgrow.2.2.1
    · filter_upwards [hBp,hK] with i hi hk
      positivity
    · filter_upwards [hMle,hBp,hK] with i h hi hk
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h 3) hk.le) hi.le
  obtain ⟨ρ,Cn,hρ,hCn,hneg⟩ := h26 p (by decide)
  obtain ⟨Cp,hCp,hpos⟩ := growing_rank_positive_input_of_tail c₁ δ₀ hδ.1.le h22 p (by decide)
  let C := max Cn Cp
  have hC : 0 < C := hCp.trans_le (le_max_right _ _)
  have hgeometry : ∀ᶠ i in atTop, 0 < L i ∧ L i ≤ M i ∧
      (M i : ℝ) ≤ ρ/H i ∧ (L i : ℝ) ≤ 1/H i ∧
      ∀ z ∈ Ioc (-(M i : ℤ)) (L i : ℤ),
        0 ≤ ((v i).K : ℤ)+z ∧ ((v i).K : ℤ)+z ≤ (v i).m ∧
        0 ≤ ((v i).g : ℤ)-z ∧ ((v i).g : ℤ)-z ≤ (v i).N := by
    have hlimit := hset.2.2.2.2.1.1
    filter_upwards [hqb,hLe,tendsto_atTop.mp hAS (1 : ℝ),tendsto_atTop.mp hw (1 : ℝ),
      hWin,hK,hHM.eventually (gt_mem_nhds (lt_min hρ zero_lt_one)),
      tendsto_atTop.mp hlimit ⌈1/η^2⌉₊] with i ⟨hqi,_⟩ hLi' hai hwi ⟨hpop,hℓ,hHi,_⟩ hKi hmi hlim
    have hLi : 0 < L i := by
     rw [hLi']
     exact Nat.ceil_pos.mpr (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
    have hLM : L i ≤ M i := by
      dsimp only [M]
      simpa only [one_mul] using Nat.mul_le_mul_right (L i) (show 1 ≤ 4*q i by omega)
    have hMP : (M i : ℝ) ≤ (v i).P := by
      have hm : (M i : ℝ) ≤ 1/H i := (le_div_iff₀ hHi).mpr (by
        have hh := hmi.trans_le (min_le_right _ _)
        linarith only [hh])
      have hP : 0 < (v i).P := Real.sqrt_pos.mpr hKi
      have hP' : 1/(v i).P ≤ H i := by dsimp only [H,Split.H]; linarith only [hℓ.le]
      exact hm.trans (by
        apply (div_le_iff₀ hHi).mpr
        have hh := mul_le_mul_of_nonneg_left hP' hP.le
        rw [mul_one_div_cancel hP.ne'] at hh
        exact hh)
    have hKbound : 1/η^2 ≤ (K i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlim)
    have hPη : (v i).P ≤ η*(K i : ℝ) := by
      have heP : (v i).P^2 = K i := Real.sq_sqrt hKi.le
      have he : 1 ≤ (η*(v i).P)^2 := by
        rw [mul_pow,heP,mul_comm]
        exact (div_le_iff₀ (sq_pos_of_pos hη)).mp hKbound
      have hκ : 0 ≤ η*(v i).P := mul_nonneg hη.le (Real.sqrt_nonneg _)
      have h₁ : 1 ≤ η*(v i).P := by nlinarith only [he,hκ]
      have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (K i : ℝ))
      change 1*(v i).P ≤ (η*(v i).P)*(v i).P at h₂
      rw [one_mul,mul_assoc,← pow_two,show (v i).P^2 = K i from Real.sq_sqrt hKi.le] at h₂
      exact h₂
    have hMη : (M i : ℝ) ≤ η*(K i : ℝ) := hMP.trans hPη
    have hMK : M i ≤ K i :=
      by exact_mod_cast hMη.trans (mul_le_of_le_one_left hKi.le (min_le_left _ _))
    have hMg : M i ≤ (v i).g := by exact_mod_cast hMη.trans hpop.relative_g
    have hI : 2*(K i) ≤ (v i).m := by exact_mod_cast (show (2 : ℝ)*(K i : ℝ) ≤ (v i).m by
      have h' := hpop.inside_gap
      change (K i : ℝ) ≤ ((v i).m : ℝ)-(K i : ℝ) at h'
      linarith only [h'])
    have hO : 2*(v i).g ≤ (v i).N := by exact_mod_cast (show (2 : ℝ)*(v i).g ≤ (v i).N by
      linarith only [hpop.outside_gap])
    refine ⟨hLi,hLM,?_,?_,?_⟩
    · exact (le_div_iff₀ hHi).mpr (by have hh := hmi.trans_le (min_le_left _ _); linarith only [hh])
    · exact (le_div_iff₀ hHi).mpr (by
        have h := mul_le_mul_of_nonneg_right (show (L i : ℝ) ≤ M i by exact_mod_cast hLM) hHi.le
        have hh := hmi.trans_le (min_le_right _ _)
        linarith only [h,hh])
    · intro z hz
      have hz' := mem_Ioc.mp hz
      change 0 ≤ (K i : ℤ)+z ∧ (K i : ℤ)+z ≤ _ ∧ 0 ≤ ((v i).g : ℤ)-z ∧ _ ≤ _
      omega
  let U i := (v i).upper (s.family i) (L i)/(v i).W 0
  have hdata : ∀ᶠ i in atTop, 0 < w i ∧ 0 < B i ∧ 0 ≤ U i ∧
      w i*(w i/B i)^(1/50 : ℝ) ≤ (L i : ℝ) ∧ U i ≤ C*w i*(w i/L i)^p ∧
      (v i).reject (s.family i) (L i) ≤ C*((w i/L i)^p+B i/L i) := by
    filter_upwards [hpos s K hset,hneg s K hset,hgeometry,hH,hLe] with i ⟨hwi,hU,_⟩ hn hgeo hHi hLi'
    have hU' := hU (L i) hgeo.1
    have hN := hn (L i) hgeo.1 ((by exact_mod_cast hgeo.2.1 : (L i : ℝ) ≤ M i).trans hgeo.2.2.1)
    have hW : 0 ≤ (v i).W 0 := by unfold Split.W; positivity
    refine ⟨by linarith,by dsimp only [B]; positivity,by dsimp only [U]; unfold Split.upper density; positivity,
      by rw [hLi']; exact Nat.le_ceil _,?_,?_⟩
    · by_cases hh : (v i).W 0 = 0
      · simp [U,hh]
        positivity
      · apply (div_le_iff₀ (lt_of_le_of_ne hW (Ne.symm hh))).mpr
        exact hU'.trans (by
          have hx := mul_le_mul_of_nonneg_right (le_max_right Cn Cp)
            (show 0 ≤ (v i).W 0*w i*(w i/L i)^p by positivity)
          nlinarith only [hx])
    · exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left Cn Cp) (by positivity))
  have htail := growing_clip_tail_limits w B (fun i => (L i : ℝ)) U (fun i => (v i).reject (s.family i) (L i))
    C p hC.le (by decide) hAS hdata
  refine ⟨hAS,hHM,hM3,?_,⟨2*C,by positivity,htail.2⟩,⟨ρ,hgeometry⟩,?_,?_,?_⟩
  · simpa only [U,div_div] using htail.1
  · intro b
    have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 1/50 by norm_num)).comp hAS
    filter_upwards [tendsto_atTop.mp hr (b+1),tendsto_atTop.mp hw 1,hLe] with i hi hwi hLi
    have h₁ : w i*(A i)^(1/50 : ℝ) ≤ (L i : ℝ) := by rw [hLi]; exact Nat.le_ceil _
    change b+1 ≤ (A i)^(1/50 : ℝ) at hi
    nlinarith only [h₁,hi,hwi]
  · refine squeeze_zero' ?_ ?_ (hgrow.2.2.2 1 (by decide))
    · filter_upwards [hBp] with i hb
      positivity
    · filter_upwards [hMle,hBp] with i h hb
      rw [pow_one]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hb.le) (sq_nonneg _)
  let j : ℕ := 12
  have hj₂ : 2 ≤ j := by decide
  have hj₁₂ : j ≤ 12 := by decide
  have hscale := hgrow.2.2.2 (j-1) (by omega)
  have hscale' : ∀ᶠ i in atTop, B i*(M i : ℝ)^(j-1 : ℕ) ≤ (w i)^j := by
    filter_upwards [hscale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      tendsto_atTop.mp hw 1,hMle,hBp] with i hi hwi hm hb
    have hp : 0 < (w i)^j := by positivity
    have h' : (B i*(4*(q₁ i : ℝ)*L₁ i)^(j-1 : ℕ))/(w i)^j < 1 := by
      have he : j-1+1 = j := by omega
      simpa only [he] using hi
    have hb' := (div_lt_iff₀ hp).mp h'
    rw [one_mul] at hb'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _) hb.le).trans hb'.le
  let E := (j : ℝ)*(2*(2+C*2^p)+2*C)
  have hE : 0 < E := moment_constant_pos j p (by norm_num [j]) hC
  refine ⟨E,hE,?_⟩
  filter_upwards [hpos s K hset,hneg s K hset,hgeometry,hH,hscale',hset.2.2.1] with i ⟨hwi,_,hp'⟩ hn hgeo hHi hs ⟨hK',hm'⟩
  have hm : (v i).m ≤ (s.params i).n := hm'.le
  let T (π : OrderPair (v i).m (v i).N) := lastPassing (-(M i : ℤ)) (L i) (fun z =>
    chainPool (π.1.toEmbedding.trans (rankPairInside (v i) hm))
      (π.2.toEmbedding.trans (rankPairOutside (v i) hm)) (v i).K (v i).g z ∈ s.family i)
  let u := (v i).transition (s.family i) δ₀
  have hu : 0 < u := by
    have hw' : (1 : ℝ) ≤ (u : ℝ) := hwi
    have hu₁ : 1 ≤ u := by exact_mod_cast hw'
    exact hu₁
  have hb : 0 ≤ B i := by dsimp only [B]; positivity
  have hCC : 0 ≤ C*B i := mul_nonneg hC.le hb
  have hpos' (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ L i) :
      (v i).p (s.family i) j ≤ C*((u : ℝ)/j)^p :=
    (hp' j hj ((by exact_mod_cast hjL : (j : ℝ) ≤ L i).trans hgeo.2.2.2.1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right Cn Cp) (by positivity))
  have hneg' (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M i) :
      (v i).reject (s.family i) j ≤ C*((u : ℝ)/j)^p+(C*B i)/j := by
    have h := hn j hj ((by exact_mod_cast hjM : (j : ℝ) ≤ M i).trans hgeo.2.2.1)
    have h' := mul_le_mul_of_nonneg_right (le_max_left Cn Cp)
      (show 0 ≤ ((u : ℝ)/j)^p+B i/j by positivity)
    exact h.trans (h'.trans_eq (by ring))
  have hf := actual_single_cutoff_absolute_moment (v i) hm hK'
    (s.family i) (hset.1.1 i).2.2.2.2.1 (M i) (L i) u j p hu hj₂ (by decide)
    C (C*B i) hC.le hCC hgeo.2.2.2.2 hpos' hneg'
  have hraw : (𝔼 π, |(T π : ℝ)|^12) ≤ E*(w i)^12 := by
    refine hf.trans ?_
    change (j : ℝ)*(2*(2+C*2^p)*(w i)^j+2*(C*B i)*(M i : ℝ)^(j-1 : ℕ)) ≤ _
    have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*C by positivity)
    have ht : 2*(C*B i)*(M i : ℝ)^(j-1 : ℕ) ≤ 2*C*(w i)^j := by
      simpa only [mul_assoc] using he
    calc
      _ ≤ (j : ℝ)*(2*(2+C*2^p)*(w i)^j+2*C*(w i)^j) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (Nat.cast_nonneg _)
      _ = _ := by
        change _ = (j : ℝ)*(2*(2+C*2^p)+2*C)*(w i)^j
        conv_rhs => rw [mul_assoc,add_mul]
  have ht := expectation_familyCutoff' (v i) hm (s.family i) (M i) (L i) (fun t => |(t : ℝ)|^12)
  exact ht.le.trans hraw

end WindowCases
