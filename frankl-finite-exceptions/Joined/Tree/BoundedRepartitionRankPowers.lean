module

public import Joined.Tree.ActualPrivateAgreement
public import Joined.Tree.ActualPrivateTailLaw
public import Joined.Tree.BoundedRepartitionPopulation
public import Joined.Tree.FixedRankDeletionJoint
public import Joined.Tree.RankTailInput
public import Joined.Tree.RepartitionActualRankRecurrence
public import Joined.Tree.RepartitionEventualRankPowers
public import Joined.Tree.RepartitionVanishingLoss

@[expose] public section

open Filter Finset Window WindowRanks
open scoped BigOperators Topology

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2100000 in
/-- Every fixed negative rank has an eventual polynomial bound
of any order in the bounded-width regime, with one constant per
order. The bound holds on the original sequence. -/
theorem bounded_repartition_rank_powers (c₁ δ₀ : ℝ) (hc₁ : 0 < c₁) (hδ : 0 ≤ δ₀)
    (h22 : Stmt_22_4 c₁ δ₀) (hfirst : BoundedFirstClipEstimate c₁ δ₀)
    (hinitial : BoundedInitialRankEstimate c₁ δ₀)
    (s : Sequence) (K : ℕ → ℕ) (hs : TailSetting s K c₁ δ₀)
    (B : ℝ) (hB : 1 ≤ B) (hw : ∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ B) :
    let v i := Split.pure (s.params i) (K i)
    ∀ p : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ᶠ i in atTop,
      (v i).reject (s.family i) k ≤ C/((k : ℝ)+1)^p := by
  intro v
  let r (i : ℕ) := (s.params i).r
  let g (i : ℕ) := (v i).g
  let D (i k : ℕ) := (v i).reject (s.family i) k
  let Δ (i z : ℕ) :=
    let I := initialSegment (s.params i).n (v i).m
    let O := Iᶜ
    let R := I \ initialSegment (s.params i).n (r i/500)
    (𝔼 XY ∈ I.powersetCard (K i-z) ×ˢ O.powersetCard (g i+z), if XY.1∪XY.2 ∉ s.family i then (1 : ℝ) else 0)-
    (𝔼 XY ∈ R.powersetCard (K i-z) ×ˢ O.powersetCard (g i+z), if XY.1∪XY.2 ∉ s.family i then (1 : ℝ) else 0)
  obtain ⟨A,hA,hA'⟩ := hinitial s K hs B hB hw
  let A' := 2*A+1
  have hA₀ (i k : ℕ) : D i k ∈ Set.Icc 0 1 := by
    unfold D Split.reject
    exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast card_le_card sdiff_subset) (by positivity)⟩
  have hA₁ (k : ℕ) : ∀ᶠ i in atTop, D i k ≤ A'/((k : ℝ)+1) := by
    by_cases hk : k = 0
    · subst k
      apply Eventually.of_forall
      intro i
      have hm := (hA₀ i 0).2
      simp only [Nat.cast_zero,zero_add,div_one,A']
      linarith
    · have hk' : 1 ≤ k := by omega
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk'
      filter_upwards [hA' k hk'] with i hi
      exact hi.trans (by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        unfold A'
        nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hkr),hkr])
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (32000*A'+10)
  have hk₀' : 5 ≤ k₀ := by exact_mod_cast (show (5 : ℝ) ≤ k₀ by dsimp only [A'] at hk₀; linarith)
  let Q (i z : ℕ) := 2*Real.sqrt 20*(8000*D i (z-1))^(5/8 : ℝ)+Real.sqrt (2*Δ i z)
  let C₀ := 4*(2*Real.sqrt 20*(8000 : ℝ)^(5/8 : ℝ))^2
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hpop := bounded_repartition_population c₁ δ₀ hc₁ s K hs
  let room (i q L : ℕ) := 8*(4*q*L) ≤ K i ∧ 8*(4*q*L) ≤ g i
  have hfixed (q L : ℕ) : ∀ᶠ i in atTop, room i q L :=
    bounded_repartition_fixed_room c₁ δ₀ hc₁ s K hs (4*q*L)
  obtain ⟨q,L,hq,hL,_,hroom,hagree⟩ :=
    bounded_cutoff_agreement_of_first @privateDisagreementProbability @actual_private_agreement_rate
      c₁ δ₀ hc₁ hfirst s K hs B hB hw room hfixed
  let M i := 4*q i*L i
  let P (i : ℕ) := if hm : (v i).m ≤ (s.params i).n then
    privateDisagreementProbability (clippedOrderData (v i) hm (s.family i) (L i) (M i) 8 (q i)) else 0
  have hP : Tendsto P atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hpop,hagree (ε/2) (by positivity)] with i hi he
    rw [Real.dist_eq,sub_zero]
    have hm := hi.1
    rw [show P i = privateDisagreementProbability
      (clippedOrderData (v i) hm (s.family i) (L i) (M i) 8 (q i)) from dif_pos hm]
    unfold privateDisagreementProbability
    rw [abs_of_nonneg (expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => by unfold cutoffMismatch; split <;> norm_num)]
    exact (he hm).2.2.trans_lt (by linarith)
  have hH : Tendsto (fun i => (v i).H) atTop (𝓝 0) :=
    (short_width_scales hs.1 hs.2.2.1 hc₁ hs.2.2.2.2.1 rank_ratios).1
  have hΔ (z : ℕ) : Tendsto (fun i => Δ i z) atTop (𝓝 0) :=
    fixed_rank_deleted_loss_of_first c₁ δ₀ hfirst s K hs B hB hw z
  apply repartition_eventual_rank_powers D A' C₀ (by dsimp [A']; positivity) hC₀ hA₀ hA₁
  intro a p
  let d := max 1 a
  have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  let b := 2^d
  let cc := (2 : ℝ)^d+(2 : ℝ)^(2*d)
  let u := max 1 ⌈p⌉₊
  have hu : 1 ≤ u := le_max_left ..
  obtain ⟨C,hC,hpos⟩ := growing_rank_positive_input_of_tail c₁ δ₀ hδ h22 u hu
  let E₀ := (2 : ℝ)^d*C*(B^u)*(8*b : ℝ)^u
  let E' := E₀+A'*((k₀+1 : ℕ) : ℝ)^(max p 0 : ℝ)
  have hE : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hE' : E₀ ≤ E' := le_add_of_nonneg_right (by dsimp only [A']; positivity)
  refine ⟨cc,E',by dsimp only [cc]; positivity,hE.trans hE',?_⟩
  intro f F hf ht k hk
  have F₀ (z : ℕ) : 0 ≤ F z :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (ht z) (fun n => (hA₀ (f n) z).1)
  have F₁ (z : ℕ) : F z ≤ A'/((z : ℝ)+1) :=
    le_of_tendsto_of_tendsto (ht z) tendsto_const_nhds (hf.tendsto_atTop.eventually (hA₁ z))
  have hbgeom : (2^a : ℕ) ≤ b := Nat.pow_le_pow_right (by decide) (le_max_right ..)
  let j := k/(8*b)
  let j₀ := k/(8*2^a)
  have hj : j ≤ j₀ := Nat.div_le_div_left (Nat.mul_le_mul_left 8 hbgeom) (by positivity)
  -- The smaller-rank pair term can be moved from depth one to
  -- depth zero by using the depth-zero case's full trivial bound.
  by_cases hka : a = 0
  · have hcase : F k ≤ Real.sqrt (F k*F (k/2)) := by
      have hmono : F k ≤ F (k/2) := by
        apply le_of_tendsto_of_tendsto (ht k) (ht (k/2))
        filter_upwards [hf.tendsto_atTop.eventually hpop,hf.tendsto_atTop.eventually
          (bounded_repartition_fixed_room c₁ δ₀ hc₁ s K hs k),
          hf.tendsto_atTop.eventually (hs.1.2.1.eventually_ge_atTop 8)] with n
          ⟨hm,hK,hK₀,hg₀,hpopI,_,hpopO⟩ hroom hrn
        obtain ⟨hIK,hOK⟩ := hroom
        have hi : (v (f n)).K ≤ (v (f n)).m := by
          change K (f n) ≤ (v (f n)).m
          have h : 1*K (f n) ≤ (v (f n)).m :=
            (Nat.mul_le_mul_right (K (f n)) (show 1 ≤ r (f n) from (by decide : 1 ≤ 8).trans hrn)).trans hpopI
          rwa [one_mul] at h
        have ho : 4*(v (f n)).g ≤ 2*(v (f n)).N :=
          (Nat.mul_le_mul_right (g (f n)) (show 4 ≤ r (f n) from (by decide : 4 ≤ 8).trans hrn)).trans hpopO
        have hKI : 8*k ≤ (v (f n)).K := hIK
        have hgI : 8*k ≤ (v (f n)).g := hOK
        have hne : ((v (f n)).rank (-(k : ℤ))).Nonempty :=
          rank_nonempty_of_bounds (b := v (f n)) hm hK (j := -(k : ℤ)) (by omega) (by omega) (by omega) (by omega)
        exact negative_rejection_antitone (v (f n)) (s.family (f n)) ((hs.2.1 (f n)).1) hm hK hi hg₀
          (Nat.div_le_self ..) hne
      calc
        F k = Real.sqrt ((F k)^2) := (Real.sqrt_sq (F₀ k)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hmono (F₀ k))
    simp only [hka,pow_zero,inv_one,one_mul]
    exact hcase.trans (by
      have h₁ : 0 ≤ C₀*(F (k-1)*F (k/2-1))^(5/8 : ℝ) := by
        exact mul_nonneg hC₀ (Real.rpow_nonneg (mul_nonneg (F₀ _) (F₀ _)) _)
      have h₂ : 0 ≤ cc*(F (k/8))^2 := mul_nonneg (by dsimp only [cc]; positivity) (sq_nonneg _)
      have h₃ : 0 ≤ E'/((k : ℝ)+1)^p := div_nonneg (hE.trans hE') (Real.rpow_nonneg (by positivity) _)
      linarith only [h₁,h₂,h₃])
  by_cases hcut : k < k₀
  · have hden : ((k : ℝ)+1)^p ≤ ((k₀+1 : ℕ) : ℝ)^(max p 0) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) k]) (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show k+1 ≤ k₀+1 by omega)) (le_max_right _ _))
    have he : A' ≤ E'/((k : ℝ)+1)^p := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr
      exact (mul_le_mul_of_nonneg_left hden (by dsimp only [A']; positivity)).trans (le_add_of_nonneg_left hE)
    refine ((F₁ k).trans (div_le_self (by dsimp only [A']; positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) k]))).trans (he.trans ?_)
    have h₁ : 0 ≤ C₀*(F (k-1)*F (k/2-1))^(5/8 : ℝ) :=
      mul_nonneg hC₀ (Real.rpow_nonneg (mul_nonneg (F₀ _) (F₀ _)) _)
    have h₂ : 0 ≤ ((2^a : ℕ) : ℝ)⁻¹*Real.sqrt (F k*F (k/2)) := by positivity
    have h₃ : 0 ≤ cc*(F (k/(8*2^a)))^2 := mul_nonneg (by dsimp only [cc]; positivity) (sq_nonneg _)
    linarith only [h₁,h₂,h₃]
  have hda : d = a := max_eq_right (Nat.one_le_iff_ne_zero.mpr hka)
  have hk' : k₀ ≤ k := by omega
  have hsmall (z : ℕ) (hz : k/2-1 ≤ z) : ∀ᶠ i in atTop, 8000*D i z ≤ 1 := by
    have hz' : (8000 : ℝ)*A' ≤ (z : ℝ)+1 := by
      have hn : k ≤ 2*(z+1)+1 := by omega
      have hn' : (k : ℝ) ≤ 2*((z : ℝ)+1)+1 := by exact_mod_cast hn
      have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk'
      linarith only [hn',hkk,hk₀,show (0 : ℝ) ≤ A' by dsimp only [A']; positivity]
    exact (hA₁ z).mono fun i hi => (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 8000)).trans
      (by rw [← mul_div_assoc]; exact (div_le_one (by positivity)).mpr hz')
  have hEv := repartition_positional_loss_vanishes (fun i => (v i).m) (fun i => (v i).N) K g r d hs.1.2.1
    (hpop.mono fun i ⟨hm,hK,hK₀,hg₀,hi,_,ho⟩ =>
      let h : r i*K i ≤ (v i).m := hi
      ⟨hK₀,hg₀,h.trans (by omega),ho⟩)
  let Epos (i : ℕ) := ∑ t ∈ range d, Real.sqrt (2*(((t*K i : ℕ) : ℝ)/((v i).m-K i-K i : ℕ)*
    ((K i : ℝ)/((v i).m-K i-t*K i : ℕ))+
    (((t*g i : ℕ) : ℝ)/((v i).N-g i-g i : ℕ))*((g i : ℝ)/((v i).N-g i-t*g i : ℕ))))
  have hid : ((k : ℝ)+1) ≤ (8*b : ℝ)*((j : ℝ)+1) := by
    have hh := Nat.div_add_mod k (8*b)
    have hm := Nat.mod_lt k (show 0 < 8*b by dsimp [b]; positivity)
    have hn : k+1 ≤ (8*b)*(j+1) := by rw [Nat.mul_add,Nat.mul_one]; dsimp only [j]; omega
    exact_mod_cast hn
  have hposbound : ((2 : ℝ)^d)*C*(B/((j : ℝ)+1))^u ≤ E₀/((k : ℝ)+1)^p := by
    rw [div_pow,← mul_div_assoc]
    have h1 : ((k : ℝ)+1)^u ≤ (8*b : ℝ)^u*((j : ℝ)+1)^u := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hid _
    have h2 : (2 : ℝ)^d*C*B^u/((j : ℝ)+1)^u ≤
        ((2 : ℝ)^d*C*B^u*(8*b : ℝ)^u)/((k : ℝ)+1)^u := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ)^d*C*B^u)).trans_eq (by ring)
    refine h2.trans ?_
    dsimp only [E₀]
    apply div_le_div_of_nonneg_left hE (Real.rpow_pos_of_pos (by positivity) _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) k])
      ((Nat.le_ceil p).trans (by exact_mod_cast (le_max_right 1 ⌈p⌉₊)))
  have hposIdx : ∀ᶠ i in atTop, ((j+1 : ℕ) : ℝ) ≤ 1/(v i).H := by
    have hh := hH.eventually (gt_mem_nhds (show 0 < 1/((j : ℝ)+1) by positivity))
    filter_upwards [hh,eventual_clipped_rank_window c₁ δ₀ hc₁ s K hs] with i hi hp
    exact (le_div_iff₀ hp.2.2.1).mpr (by
      have hb := (lt_div_iff₀ (show (0 : ℝ) < (j : ℝ)+1 by positivity)).mp hi
      push_cast
      nlinarith only [hb])
  have hfin : ∀ᶠ i in atTop, D i k ≤
        4*Q i k*Q i (k/2)+((2 : ℝ)^d)⁻¹*Real.sqrt (D i k*D i (k/2))+
        cc*(D i j)^2+((d : ℝ)*2^d)*P i+E₀/((k : ℝ)+1)^p+(2 : ℝ)^d*Epos i := by
    filter_upwards [hpop,hroom,hq.eventually_ge_atTop 1,hL.eventually_ge_atTop (k+1),
      hs.1.2.1.eventually_ge_atTop (max 1000 (2*max (2^d) (d+4))),
      hsmall (k-1) (by omega),hsmall (k/2-1) le_rfl,hpos s K hs,hw,hposIdx] with
      i ⟨hm,hK,hK₀,hg₀,hm₀,hm₁,hN₀⟩ hroom hqi hLi hri hs₁ hs₂ hpos' hwi hIdx
    have hr : 1000 ≤ r i := (le_max_left ..).trans hri
    have hrr : 2*max (2^d) (d+4) ≤ r i := (le_max_right ..).trans hri
    have hMulI : max (2^d) (d+4)*K i ≤ (v i).m := by
      exact (Nat.mul_le_mul_right _ (by omega : max (2^d) (d+4) ≤ r i)).trans hm₀
    have hMulO : max (2^d) (d+4)*g i ≤ (v i).N := by
      have h : (2*max (2^d) (d+4))*g i ≤ r i*g i := Nat.mul_le_mul_right (g i) hrr
      have hn : r i*g i ≤ 2*(v i).N := hN₀
      rw [Nat.mul_assoc] at h
      omega
    have hLi' : L i ≤ M i := by
      dsimp only [M]
      simpa using Nat.mul_le_mul_right (L i) (show 1 ≤ 4*q i by omega)
    have hMi : k < M i := (Nat.lt_of_succ_le hLi).trans_le hLi'
    have h₁ : (d+4)*K i ≤ (v i).m := (Nat.mul_le_mul_right _ (le_max_right ..)).trans hMulI
    have h₂ : (d+4)*g i ≤ (v i).N := (Nat.mul_le_mul_right _ (le_max_right ..)).trans hMulO
    have h₃ := (Nat.mul_le_mul_right (K i) (le_max_left (2^d) (d+4))).trans hMulI
    have h₄ := (Nat.mul_le_mul_right (g i) (le_max_left (2^d) (d+4))).trans hMulO
    have hi₁ := (Nat.mul_le_mul_right (K i) (show d+3 ≤ d+4 by omega)).trans h₁
    have hi₂ := (Nat.mul_le_mul_right (g i) (show d+3 ≤ d+4 by omega)).trans h₂
    have hMI : 8*M i ≤ K i := hroom.1
    have hMO : 8*M i ≤ g i := hroom.2
    have hI₄ := (Nat.mul_le_mul_right (K i) (show 4 ≤ d+4 by omega)).trans h₁
    have hO₄ := (Nat.mul_le_mul_right (g i) (show 4 ≤ d+4 by omega)).trans h₂
    have hri₁ : 2*K i+4*M i ≤ (v i).m := by omega
    have hri₂ : 2*g i+4*M i ≤ (v i).N := by omega
    have hMk : M i ≤ (v i).K := by change M i ≤ K i; omega
    have hLg : L i ≤ (v i).g := by change L i ≤ g i; omega
    have hkj : 2*k ≤ (v i).K := by change 2*k ≤ K i; omega
    have hkl : 2*((v i).g+k) ≤ (v i).N := by change 2*(g i+k) ≤ (v i).N; omega
    have hU₁ : (v i).K+L i ≤ (v i).m := by change K i+L i ≤ (v i).m; omega
    have hU₂ : (v i).g+M i ≤ (v i).N := by change g i+M i ≤ (v i).N; omega
    have ha := hs.1.1 i
    have he := actual_clipped_rejection_recurrence (v i) hm (s.family i) (hs.2.1 i).2.1 (hs.2.1 i).1 hK
      hK₀ hg₀ hr hm₀ hm₁ d 8 (q i) (L i) (M i) k hd (by omega) hMi hMk hLg hLi'
      hri₁ hri₂ hi₁ hi₂ h₃ h₄ hkj hkl hs₁ hs₂
    dsimp only at he
    have hU := actual_clipped_cutoff_positive_tail (v i) hm hK (s.family i) (hs.2.1 i).2.1 (hs.2.1 i).1
      (M i) (L i) 8 (q i) j hMk hLg hU₁ hU₂
    have hUp := (hU.trans (hpos'.2.2 (j+1) (Nat.succ_pos j) hIdx)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (by linarith only [hpos'.1]) (by positivity)) (div_le_div_of_nonneg_right hwi (by positivity)) u) hC.le)
    have hpr := (mul_le_mul_of_nonneg_left hUp (show (0 : ℝ) ≤ 2^d by positivity)).trans
      (by simpa only [Nat.cast_add,Nat.cast_one,mul_assoc] using hposbound)
    have hPM : P i = privateDisagreementProbability (clippedOrderData (v i) hm (s.family i)
        (L i) (M i) 8 (q i)) := dif_pos hm
    rw [hPM]
    exact he.trans (add_le_add (add_le_add le_rfl hpr) le_rfl)
  have hQlim (z : ℕ) : Tendsto (fun n => Q (f n) z) atTop
      (𝓝 (2*Real.sqrt 20*(8000*F (z-1))^(5/8 : ℝ))) := by
    have hh := (((ht (z-1)).const_mul 8000).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 5/8))).const_mul
      (2*Real.sqrt 20)
    simpa only [Q,Function.comp_def,mul_zero,Real.sqrt_zero,add_zero] using hh.add (((hΔ z).comp hf.tendsto_atTop).const_mul 2).sqrt
  have hterm := (((((hQlim k).mul (hQlim (k/2))).const_mul 4).add
    (((ht k).mul (ht (k/2))).sqrt.const_mul ((2 : ℝ)^d)⁻¹)).add (((ht j).pow 2).const_mul cc)).add
      ((hP.comp hf.tendsto_atTop).const_mul ((d : ℝ)*2^d))
  have he₀ : Tendsto (fun _ : ℕ => E₀/((k : ℝ)+1)^p) atTop (𝓝 (E₀/((k : ℝ)+1)^p)) := tendsto_const_nhds
  have htail := (hterm.add he₀).add ((hEv.comp hf.tendsto_atTop).const_mul (2^d : ℝ))
  have hh := le_of_tendsto_of_tendsto (ht k) htail (by
    filter_upwards [hf.tendsto_atTop.eventually hfin] with n hn
    refine hn.trans_eq ?_
    simp only [Epos,Function.comp_def,mul_assoc])
  simp only [mul_zero,add_zero] at hh
  have hprod : 4*((2*Real.sqrt 20*(8000*F (k-1))^(5/8 : ℝ))*
      (2*Real.sqrt 20*(8000*F (k/2-1))^(5/8 : ℝ))) =
      C₀*(F (k-1)*F (k/2-1))^(5/8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8000) (F₀ (k-1)),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8000) (F₀ (k/2-1)),
      Real.mul_rpow (F₀ (k-1)) (F₀ (k/2-1))]
    dsimp only [C₀]
    ring
  rw [hprod,hda] at hh
  have hj' : j = k/(8*2^a) := by dsimp only [j,b]; rw [hda]
  have hcc : cc = (2 : ℝ)^a+(2 : ℝ)^(2*a) := by dsimp only [cc]; rw [hda]
  rw [hj',hcc] at hh
  rw [hcc]
  push_cast
  exact hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hE' (by positivity)))

end WindowTree
