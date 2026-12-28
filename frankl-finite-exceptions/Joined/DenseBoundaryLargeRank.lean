module

public import Joined.BoundaryBudgetLimits
public import Joined.BoundaryHighTargets
public import Joined.CentralComplementLinks
public import Joined.RankWindowNumerics

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 1600000 in
open Classical in
/-- Large positive ranks cannot be the witness supplied by §23.1(iii).
The cutoff J is independent of the fixed positive outside-link bound. -/
theorem dense_boundary_large_rank (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∀ (s : Sequence) (K moved : ℕ → ℕ) (h : BoundarySetting s K c₁),
      LittleO (fun i => (moved i : ℝ)) (fun i => (s.params i).r) →
      Tendsto (fun i => (shiftedSplit (s.params i) (K i) (moved i)).p
        (s.family i) 0) atTop (𝓝 1) →
      (∀ᶠ i in atTop, let b := shiftedSplit (s.params i) (K i) (moved i)
        ∀ x : Fin (s.params i).n, b.m ≤ x.val → ε ≤ rankLink b (s.family i) 0 x) →
      ∀ᶠ i in atTop, let b := shiftedSplit (s.params i) (K i) (moved i)
        ∀ j : ℕ, J ≤ j → j ≤ moved i →
          b.p (s.family i) j < (moved i : ℝ)*Real.exp (-(b.ell*j))/
            (4*Real.exp 1*(s.params i).r*(j : ℝ)^2) := by
  classical
  -- The pool-loss constant comes from §2.15 and is independent of the
  -- density threshold used for the final central partition.
  obtain ⟨R₀,C,hR₀,hC,HT⟩ := boundary_high_targets
  let A := Real.log (8*Real.exp 1)
  have hA : 0 ≤ A := Real.log_nonneg (by
    have H := Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    rw [Real.exp_zero] at H
    linarith only [H])
  obtain ⟨J,hJ,HJ⟩ := boundary_pool_loss_cutoff C A hC hA
  refine ⟨J,hJ,?_⟩
  intro ε hε hεhalf s K moved h hmove hDense hLinks
  obtain ⟨τ,hτ,hτsmall,HC⟩ := HT (ε/2) (by positivity)
    (by linarith only [hεhalf])
  let σ := min (τ/4) (ε/4)
  let η := σ^2/200
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hη : 0 < η := by positivity
  have hRatio := boundary_pool_ratio_diverges (fun i => (s.params i).r) moved h.2.1 hmove
  obtain ⟨R₁,hR₁⟩ := exists_nat_gt (Real.exp 1)
  have hRBig := (tendsto_atTop.mp hRatio) (max (max R₀ 200) R₁)
  have hTiny := (tendsto_order.mp (boundary_ratio_tends_zero (fun i => (s.params i).r)
    moved h.2.1 hmove)).2 (1/1000) (by norm_num)
  have hBudget := boundary_source_budget_small (fun i => (s.params i).r) moved h.2.1 hmove A η hA hη
  have hEll := shifted_ell_small c₁ hc₁ s K moved h hmove (min 1 (1/(64*C))) (by positivity)
  have hDense' := (tendsto_order.mp hDense).1 (1-τ/4) (by linarith only [hτ])
  have hRi : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.2.1
  have hLarge := (tendsto_atTop.mp hRi) (max (16/τ) ((4-Real.log (1/4))/η))
  filter_upwards [h.1,shifted_rank_populations c₁ hc₁ s K moved h hmove,
    rank_window_numbers c₁ hc₁ s K moved h hmove,hRBig,hTiny,hBudget,hEll,hDense',hLinks,hLarge]
    with i hBase hPop hNum hR_i hTiny_i hB_i hEll_i hDense_i hLink_i hLarge_i
  dsimp only
  intro j hj hjm
  let a := s.params i
  let m := moved i
  let b := shiftedSplit a (K i) m
  let D := s.family i
  let R := boundaryPoolRatio a.r m
  let h := boundaryTargetCount m j
  let n := b.N-1
  let k := K i+j
  let l := b.g-j
  let trim := a.t+m-h*j
  let Q := (h : ℝ)*j/4
  let B := η*(a.r : ℝ)
  change RankWindowNumbers b (min 1 c₁) at hNum
  change ((m : ℝ)+1)/(a.r : ℝ) < 1/1000 at hTiny_i
  change b.p D (j : ℕ) < (m : ℝ)*Real.exp (-(b.ell*j))/(4*Real.exp 1*(a.r : ℝ)*(j : ℝ)^2)
  by_contra! hp
  have hj₀ : 0 < j := hJ.trans hj
  have hm₀ : 0 < m := hj₀.trans_le hjm
  obtain ⟨_,hRT,hu,_,hD,hAd,_⟩ := hBase
  obtain ⟨_,hRoom,hKd,hr,hPopM,hPopN⟩ := hPop
  change 100 ≤ a.r at hr
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hSmall := (div_lt_iff₀ hr₀).mp hTiny_i
  have hSmallNat : 1000*(m+1) ≤ a.r := by
    exact_mod_cast (show (1000 : ℝ)*((m : ℝ)+1) ≤ a.r by linarith only [hSmall])
  have hK : 0 < K i := Nat.lt_of_lt_of_le (by decide) hNum.K_large
  have hg : 0 < b.g := Nat.lt_of_lt_of_le (by decide) hNum.g_large
  have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
  have hg₀ : (0 : ℝ) < b.g := by exact_mod_cast hg
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj₀
  have hlb : 0 < (m : ℝ)*Real.exp (-(b.ell*j))/(4*Real.exp 1*(a.r : ℝ)*(j : ℝ)^2) := by positivity
  have hp₀ : 0 < b.p D j := hlb.trans_le hp
  have hRank : (b.rank (j : ℤ)).Nonempty := by
    by_contra! hN
    rw [Split.p,hN,empty_inter,card_empty,Nat.cast_zero,zero_div] at hp₀
    exact lt_irrefl _ hp₀
  have hjg : j ≤ b.g := by
    have H := (Window.rank_bounds hNum.width_le hKd hRank).2.2.1
    omega
  have hmB : b.m ≤ a.n := hNum.width_le
  have hgN : b.g < b.N := by
    have H := hNum.outside_gap
    exact_mod_cast (show (b.g : ℝ) < b.N by linarith only [H,hg₀])
  have hN : n+1 = b.N := by dsimp [n]; omega
  have hM : a.r*K i ≤ b.m := by change _ ≤ a.t+a.r*K i+m; omega
  have hNpop : a.r*b.g ≤ 2*(n+1) := by rw [hN]; exact_mod_cast hPopN
  have hR200 : 200 ≤ R := (le_max_right R₀ 200).trans ((le_max_left _ R₁).trans hR_i)
  have hRR : R₀ ≤ R := (le_max_left R₀ 200).trans ((le_max_left _ R₁).trans hR_i)
  have hLogR : 1 ≤ Real.log R := by
    have HL : (R₁ : ℝ) ≤ R := by exact_mod_cast (le_max_right (max R₀ 200) R₁).trans hR_i
    have HH := Real.log_le_log (Real.exp_pos 1) (hR₁.le.trans HL)
    rwa [Real.log_exp] at HH
  obtain ⟨hCap₁,hCap₂⟩ := boundary_pool_capacity a.r m j (K i) b.g b.m n
    (by omega) hj₀ (by omega) hg hK hM hNpop
  obtain ⟨hh,hJlo,hJhi,hHhi⟩ := boundary_target_count_bounds m j hj₀ (by omega)
  change 2*(m+1) ≤ h*j at hJlo
  change h*j ≤ 3*(m+1) at hJhi
  change h ≤ 3*(m+1) at hHhi
  have hHR : h < a.r := by omega
  change a.r ≤ 100*a.t at hRT
  have htrim : h*j ≤ a.t+m := by omega
  have htrim' : 0 ≤ (trim : ℝ) := by positivity
  have htrimHalf : (a.t : ℝ)/2 ≤ trim := by
    have h₁ : 2*(h*j) ≤ a.t := by omega
    dsimp [trim]
    rw [Nat.cast_sub htrim,Nat.cast_add]
    have H : (2 : ℝ)*(h*j : ℕ) ≤ a.t := by exact_mod_cast h₁
    linarith only [H,Nat.cast_nonneg (α := ℝ) m]
  change (b.m : ℝ) ≤ 2*(a.r : ℝ)*K i at hPopM
  have hBad : 40*τ*(b.m : ℝ) ≤ (trim : ℝ)*K i := by
    have h₁ := mul_le_mul_of_nonneg_left hPopM (show 0 ≤ 40*τ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hτsmall (show 0 ≤ 40*(2*(a.r : ℝ)*K i) by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (show (a.r : ℝ) ≤ 100*a.t by exact_mod_cast hRT) hK₀.le
    have h₄ := mul_le_mul_of_nonneg_right htrimHalf hK₀.le
    nlinarith only [h₁,h₂,h₃,h₄]
  have hVleft : 2*(h*k) ≤ b.m := by
    have H := (Nat.le_div_iff_mul_le hh).mp hCap₁
    have H' := Nat.mul_le_mul_right (h*k) (show 2 ≤ R by omega)
    rw [show R*(h*k) = R*k*h by ring] at H'
    exact H'.trans H
  have hVright : 2*(h*l) ≤ n := by
    have H := (Nat.le_div_iff_mul_le hh).mp hCap₂
    have H' := Nat.mul_le_mul_right (h*l) (show 2 ≤ R by omega)
    rw [show R*(h*l) = R*l*h by ring] at H'
    exact H'.trans H
  have hnlarge : 8*b.g ≤ n := by
    have H := (Nat.mul_le_mul_right b.g (show 18 ≤ a.r by omega)).trans hNpop
    omega
  have hm' : 2*K i ≤ b.m := (Nat.mul_le_mul_right _ (by omega : 2 ≤ a.r)).trans hM
  have hku : h*k+K i ≤ b.m := by omega
  have hlv : h*l+b.g ≤ n := by omega
  have hLeft : (K i : ℝ)/(b.m-h*k : ℕ) ≤ 8/(a.r : ℝ) := by
    have hden : (0 : ℝ) < (b.m-h*k : ℕ) := by exact_mod_cast (show 0 < b.m-h*k by omega)
    apply (div_le_div_iff₀ hden hr₀).mpr
    have H : a.r*K i ≤ 2*(b.m-h*k) := hM.trans (by omega)
    have H' : (K i : ℝ)*a.r ≤ 2*((b.m-h*k : ℕ) : ℝ) := by exact_mod_cast (by simpa [Nat.mul_comm] using H : K i*a.r ≤ 2*(b.m-h*k))
    linarith only [H',hden]
  have hRight : (b.g : ℝ)/(n-h*l : ℕ) ≤ 8/(a.r : ℝ) := by
    have hden : (0 : ℝ) < (n-h*l : ℕ) := by exact_mod_cast (show 0 < n-h*l by omega)
    apply (div_le_div_iff₀ hden hr₀).mpr
    have H : a.r*b.g ≤ 8*(n-h*l) := hNpop.trans (by omega)
    exact_mod_cast (show b.g*a.r ≤ _ by rwa [Nat.mul_comm])
  have hRestore : (b.g : ℝ)/(b.N-h*l : ℕ) ≤ τ/2 := by
    have hden : (0 : ℝ) < (n-h*l : ℕ) := by exact_mod_cast (show 0 < n-h*l by omega)
    have H : ((n-h*l : ℕ) : ℝ) ≤ ((b.N-h*l : ℕ) : ℝ) :=
      by exact_mod_cast (show n-h*l ≤ b.N-h*l by omega)
    have hR := (le_max_left (16/τ) _).trans hLarge_i
    have hR' := (div_le_iff₀ hτ).mp hR
    exact (div_le_div_of_nonneg_left hg₀.le hden H).trans
      (hRight.trans ((div_le_iff₀ hr₀).mpr (by linarith only [hR'])))
  have hLoss : (trim : ℝ)+Q < a.t := by
    have H : (2 : ℝ)*((m : ℝ)+1) ≤ (h : ℝ)*j := by exact_mod_cast hJlo
    dsimp [trim,Q]
    rw [Nat.cast_sub htrim,Nat.cast_add,Nat.cast_mul]
    linarith only [H,Nat.cast_nonneg (α := ℝ) m]
  have hCost := boundary_source_cost a.r m j (by omega) hm₀ hj₀ b.ell (b.p D j) hp
  have hLoss₀ : (h : ℝ)*(C*(1+(-Real.log (b.p D j))/Real.log R)) ≤ Q/4 := by
    have H := HJ a.r m j b.ell (-Real.log (b.p D j)) hj hR200 hLogR hEll_i.1
      (hEll_i.2.trans (min_le_right _ _)) hCost
    dsimp [Q]
    linarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) h)]
  have hB : (h : ℝ)*(5*(-Real.log (b.p D j))) ≤ B :=
    hB_i j hj₀ (by omega) b.ell (-Real.log (b.p D j)) hEll_i.1
      (hEll_i.2.trans (min_le_left _ _)) hCost
  -- The two protected complement samples use the same entropy budget.
  have hErr (u : ℝ) (hu' : 0 ≤ u) (hU : u ≤ 8/(a.r : ℝ)) :
      2*Real.sqrt (u*((B+1)/(1/4)-Real.log (1/4))) ≤ σ := by
    have hl := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hLarge_i)
    have hl' : 4-Real.log (1/4) ≤ B := by linarith only [hl]
    have hB₀ : 0 ≤ B := by positivity
    have hL := Real.log_nonpos (show (0 : ℝ) ≤ 1/4 by norm_num) (by norm_num : (1/4 : ℝ) ≤ 1)
    have hF : 0 ≤ (B+1)/(1/4)-Real.log (1/4) := by linarith only [hL,hB₀]
    have hF' : (B+1)/(1/4)-Real.log (1/4) ≤ 5*B := by linarith only [hl']
    have HH := mul_le_mul hU hF' hF (show (0 : ℝ) ≤ 8/a.r by positivity)
    have H' : (8/(a.r : ℝ))*(5*B) = 40*η := by dsimp [B]; field_simp; ring
    rw [H'] at HH
    have Hq : Real.sqrt (40*η) ≤ σ/2 := (Real.sqrt_le_iff).mpr
      ⟨by positivity,by dsimp [η]; nlinarith only [sq_nonneg σ]⟩
    linarith only [Real.sqrt_le_sqrt HH,Hq]
  let y : Fin b.N := ⟨0,by omega⟩
  let Y := (rankPairOutside b hmB y).val
  let Z₀ : RowPair b.m b.N := (∅,∅)
  let U₀ := complementOutside b hmB Z₀
  let E₀ := complementAccepted b hmB Z₀ D (K i) b.g
  let S₀ := (complementInside b hmB Z₀).powersetCard (K i) ×ˢ U₀.powersetCard b.g
  have hy' : b.m ≤ Y := (complement_outside_label b hmB Z₀ Y
    (mem_map_of_mem _ (by simp [Z₀]))).1
  have hMin (z : ℕ) (hz : z ∈ U₀) : Y ≤ z := by
    obtain ⟨w,_,rfl⟩ := mem_map.mp hz
    apply Fin.le_def.mp
    exact ((initialSegment a.n b.m)ᶜ.orderEmbOfFin _).monotone (by exact Nat.zero_le w.val)
  have hKm : b.K ≤ b.m := by change K i ≤ b.m; omega
  have hAvoid := central_reference_missing_avoid b hmB D hD hKd hKm hgN y hMin
  have hTag := central_reference_missing_link b hmB D hKd hg hKm hgN.le y
  have hLink : ε ≤ rankLink b D 0 (rankPairOutside b hmB y) := hLink_i _ hy'
  have hL₀ := hErr _ (by positivity : 0 ≤ max ((K i : ℝ)/(b.m-h*k : ℕ))
    ((b.g : ℝ)/(n-h*l : ℕ))) (max_le hLeft hRight)
  have hL₁ := hErr _ (by positivity : 0 ≤ max ((K i : ℝ)/(b.m-h*k : ℕ))
    (((b.g-1 : ℕ) : ℝ)/(n-h*l : ℕ))) (max_le hLeft
      ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le b.g 1) (by positivity)).trans hRight))
  change 1-τ/4 < b.p D 0 at hDense_i
  change density (S₀.filter (fun X => Y ∉ X.2)) (· ∉ E₀) ≤ 1-b.p D 0 at hAvoid
  change density (S₀.filter (fun X => Y ∈ X.2)) (· ∉ E₀) =
    1-rankLink b D 0 (rankPairOutside b hmB y) at hTag
  have hE₀ : density (S₀.filter (fun X => Y ∉ X.2)) (· ∉ E₀) +
      2*Real.sqrt (max ((K i : ℝ)/(b.m-h*k : ℕ)) ((b.g : ℝ)/(n-h*l : ℕ))*
        ((B+1)/(1/4)-Real.log (1/4))) < τ/2 := by
    linarith only [hAvoid,hDense_i,hL₀,min_le_left (τ/4) (ε/4)]
  have hE₁ : density (S₀.filter (fun X => Y ∈ X.2)) (· ∉ E₀) +
      2*Real.sqrt (max ((K i : ℝ)/(b.m-h*k : ℕ)) (((b.g-1 : ℕ) : ℝ)/(n-h*l : ℕ))*
        ((B+1)/(1/4)-Real.log (1/4))) < 1-ε/2 := by
    linarith only [hTag,hLink,hL₁,min_le_right (τ/4) (ε/4),hε]
  exact HC a (K i) m h j R D hmB hD hAd hh hHR hK hKd hg hjg hu htrim hRR
    hCap₁ hCap₂ hku hlv hBad hRestore y B Q (by positivity) (by positivity)
    hLoss hMin hp₀ hLoss₀ hB hE₀ hE₁

end WindowRanks
