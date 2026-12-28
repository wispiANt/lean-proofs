module

public import Joined.CentralComplementLinks
public import Joined.DenseTailAbsorption
public import Joined.FirstBoundaryAcceptance

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 1400000 in
open Classical in
/-- Once the moved split has dense central rows and uniformly positive
outside links, the entire tail beyond the moved rank is negligible
relative to its central missing mass. -/
theorem dense_tail_from_shifted_links (c₁ ε : ℝ) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hεhalf : ε ≤ 1/2) (s : Sequence) (K moved : ℕ → ℕ)
    (h : BoundarySetting s K c₁)
    (hmove : LittleO (fun i => (moved i : ℝ)) (fun i => (s.params i).r))
    (hdense : Tendsto (fun i => (shiftedSplit (s.params i) (K i) (moved i)).p
      (s.family i) 0) atTop (𝓝 1))
    (hlinks : ∀ᶠ i in atTop, let b := shiftedSplit (s.params i) (K i) (moved i)
      ∀ x : Fin (s.params i).n, b.m ≤ x.val → ε ≤ rankLink b (s.family i) 0 x) :
    ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      let b := shiftedSplit (s.params i) (K i) (moved i)
      b.upper (s.family i) (moved i) ≤ q * b.lowerMissing (s.family i) 0 := by
  classical
  obtain ⟨τ,hτ,hτsmall,H⟩ := first_boundary_acceptance (ε/2) (by positivity)
    (by linarith only [hεhalf])
  let σ := min (τ/4) (ε/4)
  let c := σ^2/100
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hc : 0 < c := by positivity
  have hEventuallyDense := (tendsto_order.mp hdense).1 (1-τ/4)
    (by linarith only [hτ])
  have hR : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.2.1
  have hR₁ := (tendsto_atTop.mp hR) (8/τ)
  have hR₂ := (tendsto_atTop.mp hR) ((2-Real.log (1/2))/c)
  apply dense_tail_absorption c₁ c hc₁ hc s K moved h hmove
  filter_upwards [h.1, (tendsto_atTop.mp h.2.1) 200, shifted_rank_populations c₁ hc₁ s K moved h hmove,
    rank_window_numbers c₁ hc₁ s K moved h hmove, hlinks, hEventuallyDense, hR₁, hR₂]
    with i hBase hr200 hPop hNum hLink hDense hR₁i hR₂i
  let a := s.params i
  let m := moved i
  let b := shiftedSplit a (K i) m
  let D := s.family i
  let j := m+1
  change b.p D (j : ℕ) ≤ Real.exp (-(c*a.r))
  obtain ⟨_,hroom,hKd,hr,hpop,hout⟩ := hPop
  obtain ⟨_,hrt,hu,_,hD,hAd,_⟩ := hBase
  change 100 ≤ a.r at hr
  change a.r ≤ 100*a.t at hrt
  have hrt₂ : 2 ≤ a.t := by
    change 200 ≤ a.r at hr200
    omega
  have hm : b.m ≤ a.n := hNum.width_le
  have hK : 0 < K i := by have hK' := hNum.K_large; change 8 ≤ K i at hK'; omega
  have hg : 0 < b.g := by have hg' := hNum.g_large; change 8 ≤ b.g at hg'; omega
  have hr' : (100 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < a.r := by linarith only [hr']
  have hg₀ : (0 : ℝ) < b.g := by exact_mod_cast hg
  have hgN : b.g < b.N := by
    have H := hNum.outside_gap
    exact_mod_cast (show (b.g : ℝ) < b.N by linarith only [H,hg₀])
  by_cases hj : j ≤ b.g
  · let k := K i+j
    let l := b.g-j
    let N := b.N-1
    have hN₁ : b.N = N+1 := by dsimp [N]; omega
    have hmgeom : b.m = a.t+a.r*K i+m := rfl
    have hml : k+K i ≤ b.m := by
      dsimp [k,j]
      rw [hmgeom]
      have h := Nat.mul_le_mul_right (K i) (show 3 ≤ a.r by omega)
      omega
    have hrl : l+b.g+1 ≤ b.N := by
      have hge : (a.r : ℝ)*(b.g : ℝ) ≤ 2*b.N := hout
      have h₁ : (5 : ℝ)*b.g ≤ (a.r : ℝ)*b.g :=
        mul_le_mul_of_nonneg_right (by linarith only [hr']) hg₀.le
      have hgOne : (1 : ℝ) ≤ b.g := by exact_mod_cast hg
      have hL : 2*b.g+1 ≤ b.N := by exact_mod_cast (show 2*(b.g : ℝ)+1 ≤ b.N by
        have h₂ : (6 : ℝ)*b.g ≤ (a.r : ℝ)*b.g :=
          mul_le_mul_of_nonneg_right (by linarith only [hr']) hg₀.le
        linarith only [hge,h₂,hgOne])
      dsimp [l]
      omega
    have hLeft : (K i : ℝ)/(b.m-k : ℕ) ≤ 4/(a.r : ℝ) := by
      have hΔ : b.m-k = (a.r-1)*K i+(a.t-1) := by
        rw [show k = K i+(m+1) by rfl,hmgeom,Nat.sub_mul,one_mul]
        have h := Nat.le_mul_of_pos_left (K i) (by omega : 0 < a.r)
        have ht : 2 ≤ a.t := by omega
        omega
      have hkR : (0 : ℝ) < K i := by exact_mod_cast hK
      have hden : 0 < b.m-k := by
        rw [hΔ]
        exact lt_of_lt_of_le (Nat.mul_pos (by omega) hK) (Nat.le_add_right ..)
      apply (div_le_div_iff₀ (by exact_mod_cast hden) hr₀).mpr
      rw [hΔ,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ a.r),Nat.cast_one]
      nlinarith only [mul_nonneg (show 0 ≤ (a.r : ℝ)-2 by linarith only [hr']) hkR.le,
        hkR.le,Nat.cast_nonneg (α := ℝ) (a.t-1)]
    have hRight : (b.g : ℝ)/(N-l : ℕ) ≤ 4/(a.r : ℝ) := by
      have hNL : l ≤ N := by omega
      have hden : 0 < N-l := by omega
      apply (div_le_div_iff₀ (by exact_mod_cast hden) hr₀).mpr
      have hgOne : (1 : ℝ) ≤ b.g := by exact_mod_cast hg
      have hlR : (l : ℝ) ≤ b.g := by exact_mod_cast Nat.sub_le b.g j
      have hpopR : (a.r : ℝ)*b.g ≤ 2*b.N := hout
      have hN' : (b.N : ℝ) = (N : ℝ)+1 := by exact_mod_cast hN₁
      have hL : (8 : ℝ)*b.g ≤ (a.r : ℝ)*b.g :=
        mul_le_mul_of_nonneg_right (by linarith only [hr']) hg₀.le
      rw [Nat.cast_sub hNL]
      linarith only [hpopR,hL,hlR,hN',hgOne]
    have hRestore : (b.g : ℝ)/(b.N-l : ℕ) ≤ τ/2 := by
      have hden : (0 : ℝ) < ((N-l : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < N-l by omega)
      have hδ := div_le_div_of_nonneg_left hg₀.le hden
        (show ((N-l : ℕ) : ℝ) ≤ ((b.N-l : ℕ) : ℝ) by exact_mod_cast (show N-l ≤ b.N-l by omega))
      exact hδ.trans (hRight.trans ((div_le_iff₀ hr₀).mpr (by
        have hR' : (8 : ℝ) ≤ τ*(a.r : ℝ) := by
          have H := (div_le_iff₀ hτ).mp hR₁i
          linarith only [H]
        linarith only [hR'])))
    let y : Fin b.N := ⟨0,by omega⟩
    let Y := (rankPairOutside b hm y).val
    let Z₀ : RowPair b.m b.N := (∅,∅)
    let U := complementOutside b hm Z₀
    have hy : b.m ≤ Y := (complement_outside_label b hm Z₀ Y
      (mem_map_of_mem _ (by simp [Z₀]))).1
    have hMin (z : ℕ) (hz : z ∈ U) : Y ≤ z := by
      obtain ⟨w,_,rfl⟩ := mem_map.mp hz
      apply Fin.le_def.mp
      exact ((initialSegment a.n b.m)ᶜ.orderEmbOfFin _).monotone (by exact Nat.zero_le w.val)
    have hK₀ : b.K ≤ b.m := by
      change K i ≤ b.m
      dsimp [k,j] at hml
      omega
    have hAvoid := central_reference_missing_avoid b hm D hD hKd hK₀ hgN y hMin
    have hTag := central_reference_missing_link b hm D hKd hg hK₀ hgN.le y
    have hTagProb : ε ≤ rankLink b D 0 (rankPairOutside b hm y) := hLink _ hy
    have hsmall (u : ℝ) (hu₀ : 0 ≤ u) (hu : u ≤ 4/(a.r : ℝ)) :
        2*Real.sqrt (u*((c*(a.r : ℝ)+1)/(1/2)-Real.log (1/2))) ≤ σ := by
      have h₃ := (div_le_iff₀ hc).mp hR₂i
      have hLog : Real.log (1/2) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
      have hF : 0 ≤ (c*(a.r : ℝ)+1)/(1/2)-Real.log (1/2) := by
        linarith only [hLog,mul_nonneg hc.le hr₀.le]
      have hU : (c*(a.r : ℝ)+1)/(1/2)-Real.log (1/2) ≤ 3*c*(a.r : ℝ) := by
        linarith only [h₃]
      have hBound := mul_le_mul hu hU hF (by positivity : (0:ℝ) ≤ 4/a.r)
      have hEq : (4/(a.r : ℝ))*(3*c*(a.r : ℝ)) = 12*c := by field_simp; ring
      rw [hEq] at hBound
      have hB := Real.sqrt_le_sqrt hBound
      have hQ : Real.sqrt (12*c) ≤ σ/2 := by
        apply (Real.sqrt_le_iff).mpr
        refine ⟨by positivity,?_⟩
        dsimp [c]
        nlinarith only [sq_nonneg σ]
      linarith only [hB,hQ]
    have hE₀ := hsmall _ (by positivity : 0 ≤ max ((K i : ℝ)/(b.m-k : ℕ))
      ((b.g : ℝ)/(N-l : ℕ))) (max_le hLeft hRight)
    have hE₁ := hsmall _ (by positivity : 0 ≤ max ((K i : ℝ)/(b.m-k : ℕ))
      (((b.g-1 : ℕ) : ℝ)/(N-l : ℕ))) (max_le hLeft
        ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le b.g 1) (by positivity)).trans hRight))
    have hMain := H a (K i) m D hm hD hAd (by omega) hrt₂ hrt hu hK hKd
      (show m+1 ≤ a.d-K i from hj) hg (by exact_mod_cast hpop)
      hml hrl hRestore y (c*a.r) (by positivity) hMin
    have hσ₀ : σ ≤ τ/4 := min_le_left _ _
    have hσ₁ : σ ≤ ε/4 := min_le_right _ _
    change 1-τ/4 < b.p D 0 at hDense
    let F := complementAccepted b hm Z₀ D (K i) b.g
    let C := (complementInside b hm Z₀).powersetCard (K i) ×ˢ U.powersetCard b.g
    change density (C.filter (fun X => Y ∉ X.2)) (· ∉ F) ≤ 1-b.p D 0 at hAvoid
    change density (C.filter (fun X => Y ∈ X.2)) (· ∉ F) =
      1-rankLink b D 0 (rankPairOutside b hm y) at hTag
    apply hMain
    · change density (C.filter (fun X => Y ∉ X.2)) (· ∉ F) +
        2 * Real.sqrt (max ((K i : ℝ)/(b.m-k : ℕ)) ((b.g : ℝ)/(N-l : ℕ)) *
          ((c*(a.r : ℝ)+1)/(1/2)-Real.log (1/2))) < τ/2
      linarith only [hAvoid,hDense,hE₀,hσ₀]
    · change density (C.filter (fun X => Y ∈ X.2)) (· ∉ F) +
        2 * Real.sqrt (max ((K i : ℝ)/(b.m-k : ℕ)) (((b.g-1 : ℕ) : ℝ)/(N-l : ℕ)) *
          ((c*(a.r : ℝ)+1)/(1/2)-Real.log (1/2))) < 1-ε/2
      linarith only [hTag,hTagProb,hE₁,hσ₁,hε]
  · have hEmpty : b.rank (j : ℤ) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro hn
      have H' := (Window.rank_bounds hm hKd hn).2.2.1
      omega
    rw [Split.p,hEmpty,empty_inter,card_empty,Nat.cast_zero,zero_div]
    positivity

end WindowRanks
