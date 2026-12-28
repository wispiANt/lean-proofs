module

public import Joined.PairRoundingCentralEnergy
public import Joined.PairWindowRates
public import Joined.PrivateRankAverageBounds
public import Joined.RoundingBoxNoiseRate
public import Joined.RoundingSequenceExperiment
public import Joined.RoundingSequenceWidth
public import Joined.RoundingWindowSmallBudgets

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

theorem private_rank_average_constant_choice {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (G : ChainOrders b → ℝ) :
    f.average (fun o _ => G o) = 𝔼 o : ChainOrders b, G o := by
  rw [private_rank_average_by_choice]
  simp only [← sum_mul,hf.2.1,one_mul]

open Classical in
set_option maxHeartbeats 1600000 in
/-- The terminal residual and the linear recentering bounds imply
the small absolute noise error and bounded central linear energy
for the original private cutoff experiment. -/
theorem rounding_actual_noise_limit (D : PairCutoffSequence) (c₁ : ℝ)
    (hc₁ : 0 < c₁) (hD : D.Valid c₁) (F : RoundingFieldSequence D) (S R β : ℕ → ℝ)
    (hV : F.Valid S R)
    (hCenter : ∀ᶠ i in atTop, CenteredOnParts (Split.pure (D.s.params i) (D.K i)) (D.coeff i))
    (hSR : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i)
    (hSmall : LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P))
    (hBound : ∀ᶠ i in atTop, ∀ o u, |((D.tests i).cutoff o u : ℝ)| ≤ R i)
    (hApprox : LittleO (fun i => (D.tests i).average (fun o _ =>
      (F.value i ((chainOfOrders o).row 0)-β i-score (D.coeff i) ((chainOfOrders o).row 0))^2))
      (fun i => (S i)^2))
    (hEnergy : BigO (fun i => ∑ x, (D.coeff i x)^2) (fun i => (D.s.params i).r*(S i)^2)) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∑ x, roundingSequenceWeight D S i x*
      (roundingSequenceCentralChange D i x)^2 ≤ B) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i =>
      ∑ x, if ε < |roundingSequenceNoiseError F i x| then roundingSequenceWeight D S i x else 0)
        atTop (𝓝 0) := by
  classical
  obtain ⟨C₀,c,hC₀,hc,hV⟩ := hV
  obtain ⟨C₁,hC₁,hEn⟩ := hEnergy
  let C := max C₀ C₁
  have hC : 0 ≤ C := hC₀.le.trans (le_max_left _ _)
  let a i := D.s.params i
  let b i := Split.pure (a i) (D.K i)
  let f := D.tests
  let w := roundingSequenceWeight D S
  let p i := 1/(((4 : ℕ) : ℝ)*S i^2)
  let E i := ∑ x, w i x*(roundingSequenceNoiseError F i x)^2
  let e i := (𝔼 o : ChainOrders (b i),
    (F.value i ((chainOfOrders o).row 0)-β i-score (D.coeff i) ((chainOfOrders o).row 0))^2)/(S i)^2
  let H := 4*(∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (1/(1+c/2)))^j)
  let Q := H*C+4*Real.sqrt (4*C)
  let L := 256*(1/c+1/(c*c₁))*C^2+8*C*(1+1/c₁)
  have hL : 0 ≤ L := by unfold L; positivity
  have hp : ∀ᶠ i in atTop, p i ∈ Set.Icc 0 1 := by
    filter_upwards [hSR] with i hi
    have hS : 1 ≤ S i^2 := by nlinarith only [hi.1,sq_nonneg (S i-1)]
    unfold p
    exact ⟨by positivity,(div_le_one (by norm_num; positivity)).mpr (by norm_num; linarith)⟩
  have hw : ∀ᶠ i in atTop, ∀ x, 0 ≤ w i x := by
    filter_upwards [hp,hD.2.2.2.2] with i hpi hfi
    exact pair_rounding_weight_nonneg (f i) hfi _ hpi
  have hCoef : ∀ᶠ i in atTop, (∑ x, (D.coeff i x)^2) ≤ C*((a i).r : ℝ)*(S i)^2 := by
    filter_upwards [hEn] with i hi
    have hz : 0 ≤ ((a i).r : ℝ)*(S i)^2 := by positivity
    change |∑ x, (D.coeff i x)^2| ≤ C₁*|((a i).r : ℝ)*(S i)^2| at hi
    rw [abs_of_nonneg hz] at hi
    rw [mul_assoc]
    exact ((le_abs_self _).trans hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz)
  have hRate := pair_window_part_rates D c₁ hc₁ hD
  have hWindow := pair_window_room D c₁ hc₁ hD 6
  have hWidth := rounding_sequence_width D c₁ c hc₁ hc hD R
    (hSR.mono fun _ hi => zero_le_one.trans (hi.1.trans hi.2)) hBound
  have he : Tendsto e atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall (fun i => hx.trans_le ?_),
      fun x hx => ?_⟩
    · exact div_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    · filter_upwards [hApprox (x/2) (by positivity),hSR,hD.2.2.2.2] with i hi hSi hfi
      have hPos := sq_pos_of_pos (zero_lt_one.trans_le hSi.1)
      have H' : (𝔼 o : ChainOrders (b i),
          (F.value i ((chainOfOrders o).row 0)-β i-score (D.coeff i) ((chainOfOrders o).row 0))^2) ≤
          (x/2)*(S i)^2 := by
        rw [← private_rank_average_constant_choice (f i) hfi]
        exact (le_abs_self _).trans (by simpa only [abs_of_nonneg (sq_nonneg (S i))] using hi)
      exact ((div_le_iff₀ hPos).mpr H').trans_lt (by linarith)
  let q i := (R i)^2/(D.K i : ℝ)
  have hq : Tendsto q atTop (𝓝 0) :=
    (rounding_window_small_budgets D c₁ hc₁ hD S R hSR hSmall).1
  have hLim : Tendsto E atTop (𝓝 0) := by
    let U i := 96*Q*Real.sqrt (4*(e i+L*q i))+3072*C*((1+1/c₁)*q i)
    have hU : Tendsto U atTop (𝓝 0) := by
      have h₁ : Tendsto (fun i => 4*(e i+L*q i)) atTop (𝓝 0) := by
        simpa only [mul_zero,add_zero] using
          tendsto_const_nhds.mul (he.add (tendsto_const_nhds.mul hq))
      simpa only [U,Real.sqrt_zero,mul_zero,add_zero] using
        (tendsto_const_nhds.mul h₁.sqrt).add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hq))
    refine squeeze_zero' (hw.mono fun i hi => sum_nonneg fun x _ => mul_nonneg (hi x) (sq_nonneg _)) ?_ hU
    filter_upwards [hWidth,hV,hSR,hCoef,hRate,hWindow,hCenter,hD.2.2.2.2] with
      i hi hVi hSi hCoi hRatei hWi hCeni hfi
    let a' := a i
    let b' := b i
    let W := min (D.M i) ⌊R i⌋₊
    let v := D.coeff i
    let G := F.field i
    obtain ⟨hm,hK,hG,hGap,hWR,hWK,hWG,hI,hO,hMI,hMO,hCut⟩ := hi
    change 0 < b'.K at hK
    change 0 < b'.g at hG
    change c₁*(b'.K : ℝ) ≤ b'.g at hGap
    change 2*(b'.K+W) ≤ b'.m at hI
    change 2*(b'.g+W) ≤ b'.N at hO
    have hF (j : Fin (F.count i)) (X : Row a'.n)
        (hx : |(prefixCount b'.m X : ℝ)-b'.K| ≤ R i)
        (hy : |((X.card-prefixCount b'.m X : ℕ) : ℝ)-b'.g| ≤ R i) :
        ((G j).conditionalRows b' X).Nonempty ∧ HiddenFieldMode.rec (motive := fun _ => Prop)
          (c*(b'.K : ℝ) ≤ ((G j).insideSize : ℝ)-prefixCount b'.m X ∧
            c*(b'.g : ℝ) ≤ ((G j).outsideSize : ℝ)-(X.card-prefixCount b'.m X : ℕ))
          (c*(b'.K : ℝ) ≤ (b'.m : ℝ)-prefixCount b'.m X-(G j).insideSize ∧
            c*(b'.g : ℝ) ≤ (b'.N : ℝ)-(X.card-prefixCount b'.m X : ℕ)-(G j).outsideSize) (G j).mode := by
      have H' := (hVi.2.2 j).2.2.2 X hx hy
      refine ⟨H'.1,?_⟩
      have H'' := H'.2
      change (match (G j).mode with | .contains => _ | .avoids => _) at H''
      generalize (G j).mode = mode at H'' ⊢
      cases mode <;> exact H''
    have hW₂ : 2 ≤ b'.K-W ∧ 2 ≤ b'.g-W := by
      have h₁ := hWi.2.2.2.2.2.1
      have h₂ := hWi.2.2.2.2.2.2
      change 6*(D.M i+1) ≤ b'.K at h₁
      change 6*(D.M i+1) ≤ b'.g at h₂
      have H : W ≤ D.M i := min_le_left _ _
      omega
    have hSI : 0 < S i := zero_lt_one.trans_le hSi.1
    have hRI : 0 ≤ R i := hSI.le.trans hSi.2
    have hWp : (W : ℝ) ≤ R i^2 := hWR.trans (by
      have H' : 1 ≤ R i := hSi.1.trans hSi.2
      nlinarith only [sq_nonneg (R i-1),H'])
    have hK' : (0 : ℝ) < b'.K := by exact_mod_cast hK
    have hG' : (0 : ℝ) < b'.g := by exact_mod_cast hG
    have hI' : (0 : ℝ) < b'.m := by exact_mod_cast (show 0 < b'.m by omega)
    have hO' : (0 : ℝ) < b'.N := by exact_mod_cast (show 0 < b'.N by omega)
    have hWidthI : (W : ℝ)/(b'.K : ℝ) ≤ q i :=
      div_le_div_of_nonneg_right hWp hK'.le
    have hWidthO : (W : ℝ)/(b'.g : ℝ) ≤ (1/c₁)*q i := by
      have H' := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) W) (mul_pos hc₁ hK') hGap)
      refine H'.trans ((div_le_div_of_nonneg_right hWp (mul_pos hc₁ hK').le).trans_eq ?_)
      unfold q
      change R i^2/(c₁*(b'.K : ℝ)) = (1/c₁)*(R i^2/(b'.K : ℝ))
      field_simp
    have hRateI : (a'.r : ℝ)*((b'.K : ℝ)/b'.m) ≤ 2 := hRatei.1.2.trans (by norm_num)
    have hRateO : (a'.r : ℝ)*((b'.g : ℝ)/b'.N) ≤ 2 := hRatei.2.2
    have hDev : (∑ j, (G j).deviation b') ≤ C*S i := hVi.2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hSI.le)
    let d₁ (x : Fin b'.m) := v (rankPairInside b' hm x)
    let d₂ (x : Fin b'.N) := v (rankPairOutside b' hm x)
    let r := roundingTerminalResidual b' hm G W (β i-F.constant i) d₁ d₂
    let A := Real.sqrt (𝔼 V ∈ slice b'.N (b'.g+W), 𝔼 U ∈ slice b'.m (b'.K+W), (r U V)^2)
    have hEnI : (∑ x, (d₁ x)^2) ≤ C*(a'.r : ℝ)*(S i)^2 := by
      have hMap : (univ : Row b'.m).map (rankPairInside b' hm) = initialSegment a'.n b'.m :=
        map_orderEmbOfFin_univ _ _
      rw [show (∑ x, (d₁ x)^2) = ∑ x ∈ initialSegment a'.n b'.m, (v x)^2 by rw [← hMap,sum_map]]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hCoi
    have hEnO : (∑ x, (d₂ x)^2) ≤ C*(a'.r : ℝ)*(S i)^2 := by
      have hMap : (univ : Row b'.N).map (rankPairOutside b' hm) = (initialSegment a'.n b'.m)ᶜ :=
        map_orderEmbOfFin_univ _ _
      rw [show (∑ x, (d₂ x)^2) = ∑ x ∈ (initialSegment a'.n b'.m)ᶜ, (v x)^2 by rw [← hMap,sum_map]]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hCoi
    have hTerm := rounding_terminal_residual_norm b' hm G W (R i) c hc hWR
      (by have := hW₂.1; omega) (by have := hW₂.2; omega) ⟨by omega,by omega⟩ hI hO ⟨hMI,hMO⟩
      (fun j => (hVi.2.2 j).1) hF (β i-F.constant i) v hCeni
    have hOrder : (𝔼 o : ChainOrders b', (r (orderedPrefix o.1 (b'.K+W)) (orderedPrefix o.2 (b'.g+W)))^2) =
        𝔼 V ∈ slice b'.N (b'.g+W), 𝔼 U ∈ slice b'.m (b'.K+W), (r U V)^2 := by
      rw [← univ_product_univ,expect_product]
      dsimp only [Prod.fst,Prod.snd]
      rw [rounding_product_prefix_expectation (show b'.K+W ≤ b'.m by omega)
        (show b'.g+W ≤ b'.N by omega) (fun U V => (r U V)^2),
        slice_point_product_expectation (fun U V => (r U V)^2),expect_comm]
    change (𝔼 o : ChainOrders b', (r (orderedPrefix o.1 (b'.K+W)) (orderedPrefix o.2 (b'.g+W)))^2) ≤ _ at hTerm
    rw [hOrder] at hTerm
    have hA₀ : 0 ≤ A := Real.sqrt_nonneg _
    have hAS : A/(S i) ≤ Real.sqrt (4*(e i+L*q i)) := by
      let Hs := 2*((2*(W : ℝ))/(c*(b'.K : ℝ))+(2*(W : ℝ))/(c*(b'.g : ℝ)))
      let D₀ := ∑ j, (G j).deviation b'
      let e₀ := 𝔼 o : ChainOrders b',
        ((∑ j, (G j).value b' ((chainOfOrders o).row 0))-(β i-F.constant i)-
          score v ((chainOfOrders o).row 0))^2
      have hSq : A^2 ≤ 4*(e₀+64*Hs*D₀^2+
          (4*(W : ℝ)/b'.m)*(∑ x, (d₁ x)^2)+(4*(W : ℝ)/b'.N)*(∑ x, (d₂ x)^2)) := by
        unfold A
        rw [Real.sq_sqrt (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)]
        exact hTerm
      have hE₀ : e₀ = e i*(S i)^2 := by
        unfold e
        rw [div_mul_cancel₀ _ (sq_pos_of_pos hSI).ne']
        apply expect_congr rfl
        intro o _
        unfold RoundingFieldSequence.value
        ring
      have hHs : 64*Hs*D₀^2 ≤ (256*(1/c+1/(c*c₁))*C^2*q i)*(S i)^2 := by
        have hRaw : 64*Hs ≤ 256*(1/c+1/(c*c₁))*q i := by
          unfold Hs
          have hh := add_le_add (mul_le_mul_of_nonneg_left hWidthI (show 0 ≤ 256/c by positivity))
            (mul_le_mul_of_nonneg_left hWidthO (show 0 ≤ 256/c by positivity))
          convert hh using 1 <;> field_simp <;> ring
        have hD₀ : 0 ≤ D₀ := sum_nonneg fun _ _ => Real.sqrt_nonneg _
        have HH := mul_le_mul hRaw (pow_le_pow_left₀ hD₀ hDev 2) (sq_nonneg _)
          (show 0 ≤ 256*(1/c+1/(c*c₁))*q i by unfold q; positivity)
        convert HH using 1 <;> ring
      have hRatio (n t : ℕ) (hn : 0 < (n : ℝ)) (ht : 0 < (t : ℝ)) (d : Fin n → ℝ)
          (hd : (∑ x, (d x)^2) ≤ C*(a'.r : ℝ)*(S i)^2)
          (hR : (a'.r : ℝ)*((t : ℝ)/n) ≤ 2) :
          (4*(W : ℝ)/(n : ℝ))*(∑ x, (d x)^2) ≤ (8*C*((W : ℝ)/t))*(S i)^2 := by
        refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
        have HH := mul_le_mul_of_nonneg_left hR
          (show 0 ≤ 4*C*((W : ℝ)/t)*(S i)^2 by positivity)
        convert HH using 1 <;> field_simp <;> ring
      have hLI := (hRatio b'.m b'.K hI' hK' d₁ hEnI hRateI).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthI (show 0 ≤ 8*C by positivity)) (sq_nonneg _))
      have hLO := (hRatio b'.N b'.g hO' hG' d₂ hEnO hRateO).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidthO (show 0 ≤ 8*C by positivity)) (sq_nonneg _))
      have hFinal : A^2 ≤ (4*(e i+L*q i))*(S i)^2 := by unfold L; nlinarith only [hSq,hE₀,hHs,hLI,hLO]
      have hDiv : (A/S i)^2 ≤ 4*(e i+L*q i) := by
        rw [div_pow]
        exact (div_le_iff₀ (sq_pos_of_pos hSI)).mpr hFinal
      exact (Real.sqrt_sq (div_nonneg hA₀ hSI.le)).symm.le.trans (Real.sqrt_le_sqrt hDiv)
    have hRateBox := rounding_box_noise_rate (f i) hfi hm G W (R i) c (S i) hc hSi.1 hWR
      hW₂ hI hO ⟨hMI,hMO⟩ (fun j => (hVi.2.2 j).1) hF hCut (β i-F.constant i) v hCeni
      C hC hDev hCoi hRateI hRateO
    have hE : E i ≤ 96*Q*(A/(S i))+3072*C*((W : ℝ)/b'.K+(W : ℝ)/b'.g) := by
      refine le_trans (le_of_eq ?_) hRateBox
      unfold E
      apply sum_congr rfl
      intro x _
      unfold w roundingSequenceWeight roundingSequenceNoiseError roundingSequenceField
        roundingSequenceCentralChange roundingSequenceCutoff roundingSequenceOrder RoundingFieldSequence.value
      simp only [Bool.false_eq_true,if_false,if_true]
      congr 2
      ring
    refine hE.trans ?_
    unfold U
    have hQ : 0 ≤ Q := by unfold Q H; positivity
    have HH := mul_le_mul_of_nonneg_left hAS (show 0 ≤ 96*Q by positivity)
    have H₁ := mul_le_mul_of_nonneg_left (add_le_add hWidthI hWidthO) (show 0 ≤ 3072*C by positivity)
    nlinarith only [HH,H₁]
  refine ⟨⟨8*C,by positivity,?_⟩,?_⟩
  · filter_upwards [hWindow,hSR,hCoef,hRate,hp,hD.2.2.2.2] with i hi hSi hCoi hRatei hpi hfi
    obtain ⟨hm,_,_,hI,hO,hK,hG⟩ := hi
    change 9*(b i).K ≤ (b i).m at hI
    change 9*(b i).g ≤ (b i).N at hO
    change 6*(D.M i+1) ≤ (b i).K at hK
    change 6*(D.M i+1) ≤ (b i).g at hG
    have hK₂ : 2 ≤ (b i).K := by omega
    have hG₂ : 2 ≤ (b i).g := by omega
    have hk : (b i).K ≤ (b i).m := by omega
    have hg : (b i).g ≤ (b i).N := by omega
    let d₁ (x : Fin (b i).m) := D.coeff i (rankPairInside (b i) hm x)
    let d₂ (x : Fin (b i).N) := D.coeff i (rankPairOutside (b i) hm x)
    have hMapI : (univ : Row (b i).m).map (rankPairInside (b i) hm) = initialSegment (a i).n (b i).m :=
      map_orderEmbOfFin_univ _ _
    have hMapO : (univ : Row (b i).N).map (rankPairOutside (b i) hm) = (initialSegment (a i).n (b i).m)ᶜ :=
      map_orderEmbOfFin_univ _ _
    have hEnI : (∑ x, (d₁ x)^2) ≤ C*((a i).r : ℝ)*(S i)^2 := by
      rw [show (∑ x, (d₁ x)^2) = ∑ x ∈ initialSegment (a i).n (b i).m, (D.coeff i x)^2 by rw [← hMapI,sum_map]]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hCoi
    have hEnO : (∑ x, (d₂ x)^2) ≤ C*((a i).r : ℝ)*(S i)^2 := by
      rw [show (∑ x, (d₂ x)^2) = ∑ x ∈ (initialSegment (a i).n (b i).m)ᶜ, (D.coeff i x)^2 by rw [← hMapO,sum_map]]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hCoi
    have hS₁ : 0 < S i := zero_lt_one.trans_le hSi.1
    have hB (n t : ℕ) (d : Fin n → ℝ) (hd : (∑ x, (d x)^2) ≤ C*((a i).r : ℝ)*(S i)^2)
        (h : ((a i).r : ℝ)*((t : ℝ)/n) ≤ 2) :
        ((t : ℝ)/n)*(4*p i*(∑ x, (d x)^2)) ≤ 2*C := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
        (show 0 ≤ 4*p i by positivity)) (by positivity)).trans ?_
      have HH := mul_le_mul_of_nonneg_right h hC
      convert HH using 1
      unfold p
      have hs := hS₁.ne'
      field_simp
      <;> ring
    have hP := pair_rounding_central_energy (f i) hfi hm hK₂ hG₂ hk hg (D.coeff i) (p i) hpi
    refine hP.trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left (hB _ _ d₁ hEnI
      (hRatei.1.2.trans (by norm_num))) (by norm_num))
      (mul_le_mul_of_nonneg_left (hB _ _ d₂ hEnO hRatei.2.2) (by norm_num))).trans_eq (by ring)
  · intro ε hε
    have hUpper : Tendsto (fun i => E i/ε^2) atTop (𝓝 0) := by
      simpa only [zero_div] using hLim.div_const (ε^2)
    refine squeeze_zero' (hw.mono fun i hi => sum_nonneg fun x _ => ?_) ?_ hUpper
    · split_ifs <;> first | exact hi x | exact le_rfl
    · filter_upwards [hw] with i hi
      rw [show E i/ε^2 = ∑ x, w i x*(roundingSequenceNoiseError F i x)^2/ε^2 by rw [← sum_div]]
      apply sum_le_sum
      intro x _
      by_cases hx : ε < |roundingSequenceNoiseError F i x|
      · rw [if_pos hx]
        apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
        rw [← sq_abs (roundingSequenceNoiseError F i x)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hx.le 2) (hi x)
      · exact (if_neg hx).symm ▸ div_nonneg (mul_nonneg (hi x) (sq_nonneg _)) (sq_nonneg _)

end WindowRanks
