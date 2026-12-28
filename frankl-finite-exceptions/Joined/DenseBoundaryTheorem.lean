module

public import Joined.BoundaryRankOneGeometry
public import Joined.BoundaryRankOneLinks
public import Joined.DenseBoundaryRankOne
public import Joined.RankOneMarkedTrial

@[expose] public section

open Filter Finset Window WindowCompare LastStretch
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 4200000 in
open Classical in
/-- A shifted admissible family with a dense central rank and the
local block size comparison eventually equals that block. -/
theorem dense_boundary : Stmt_23_1 := by
  classical
  intro seq Ks c₁ hc₁ hb hp
  obtain ⟨γ,hγ,Hrank⟩ := dense_boundary_rank_one c₁ hc₁
  obtain ⟨ε,hε,hε₁,hGuard,hLoss⟩ := rank_one_budget_constants γ hγ
  have hεhalf : ε ≤ 1/2 := by linarith only [hε₁]
  let a₀ := ε/16
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have haHalf : a₀ ≤ 1/2 := by dsimp [a₀]; linarith only [hε₁]
  obtain ⟨τ,hτ,hτsmall,Htrial⟩ := rank_one_marked_trial a₀ ha₀ haHalf
  let η := min (τ/8) a₀
  have hη : 0 < η := lt_min (by positivity) ha₀
  have hητ : η ≤ τ/8 := min_le_left _ _
  have hηa : η ≤ a₀ := min_le_right _ _
  have hη₁ : η ≤ 1 := by linarith only [hητ,hτsmall]
  let δ := min (ε/4) (min (ε^2/4) (min (ε^4/48) (ε^2*η/128)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ₁ : δ ≤ ε/4 := min_le_left _ _
  have hδ₂ : δ ≤ ε^2/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δ ≤ ε^4/48 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδη : δ ≤ ε^2*η/128 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let ρd := min (δ/2) (ε^2/12)
  have hρd : 0 < ρd := lt_min (by positivity) (by positivity)
  have hρd₀ : 2*ρd ≤ δ := by linarith only [min_le_left (δ/2) (ε^2/12)]
  have hρd₁ : 2*ρd ≤ ε^2/6 := by linarith only [min_le_right (δ/2) (ε^2/12)]
  let moved i := (badOutside (Split.pure (seq.params i) (Ks i)) (seq.family i) ε).card
  let r i := (seq.params i).r
  obtain ⟨hmove,hDense,hLinks⟩ := dense_boundary_move_links c₁ ε hc₁ hε hεhalf seq Ks hb hp
  have hr : Tendsto r atTop atTop := hb.2.1
  have hRatio := boundary_ratio_tends_zero r moved hr hmove
  have hTiny := (tendsto_order.mp hRatio).2 (1/1000) (by norm_num)
  have hDense₀ := (tendsto_order.mp hDense).1 (1-τ/8) (by linarith only [hτ])
  have hBudS := rank_one_budget_sparse r moved hr hmove γ ε η hγ hε hη hGuard hLoss
  have hBudD := rank_one_budget_dense r moved hr hmove ρd η hρd hη
  filter_upwards [Hrank ε hε hεhalf seq Ks hb hp, hDense₀,hLinks,
    dense_rank_one_inside_links c₁ ε hc₁ hε hεhalf seq Ks hb hp,
    rank_window_numbers c₁ hc₁ seq Ks moved hb hmove,
    shifted_rank_populations c₁ hc₁ seq Ks moved hb hmove,
    hb.1,(tendsto_atTop.mp hr) 128,hTiny,hBudS,hBudD]
    with i hRank hDense_i hLink_i hInside hNum hPop hBase hR hTiny_i hBS hBD
  rcases hRank with hEq | ⟨hPos,hRank⟩
  · exact hEq.2
  exfalso
  let a := seq.params i
  let K := Ks i
  let j := moved i
  let b := shiftedSplit a K j
  let D := seq.family i
  let s := (a.r : ℝ)/32
  let h := j+1
  let g := b.g
  let k := K+1
  let l := g-1
  change 128 ≤ a.r at hR
  have hgm : g = a.d-K := rfl
  have hs : 2 ≤ s := by
    have H : (128 : ℝ) ≤ a.r := by exact_mod_cast hR
    dsimp [s]
    linarith only [H]
  have hs₀ : 0 < s := by linarith only [hs]
  have hR₀ : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hh : (h : ℝ) ≤ (a.r : ℝ)/1000 := by
    have H := (div_lt_iff₀ hR₀).mp hTiny_i
    change (↑j+1 : ℝ) < 1/1000*(a.r : ℝ) at H
    dsimp [h]
    push_cast
    linarith only [H]
  have hhr : h < a.r := by exact_mod_cast (show (h : ℝ) < a.r by linarith only [hh,hR₀])
  obtain ⟨_,hRoom,hKd,_,hMhi,hNlo⟩ := hPop
  obtain ⟨hValid,hRT,hu,_,hShift,hAd,_⟩ := hBase
  have hK : 0 < K := Nat.lt_of_lt_of_le (by decide) hNum.K_large
  have hg : 8 ≤ g := hNum.g_large
  have hm : b.m ≤ a.n := hNum.width_le
  have ht : 1 ≤ a.t := hValid.2.1
  have hl : 0 < l := by dsimp [l]; omega
  have hg₀ : 0 < g := by omega
  have hkl : k+l = a.d := by change K ≤ a.d at hKd; dsimp [k,l]; omega
  have hKg : K+g = a.d := by change K ≤ a.d at hKd; omega
  let Z₀ : RowPair b.m b.N := (∅,∅)
  let V := complementInside b hm Z₀
  let U := complementOutside b hm Z₀
  have hVc : V.card = b.m := by simp [V,complement_inside_card,Z₀]
  have hUc : U.card = b.N := by simp [U,complement_outside_card,Z₀]
  have hV : (a.r : ℝ)*K ≤ V.card := by
    rw [hVc]
    exact_mod_cast (show a.r*K ≤ b.m by change _ ≤ a.t+a.r*K+j; omega)
  have hU : (a.r : ℝ)*g ≤ 2*(U.card : ℝ) := by rw [hUc]; exact hNlo
  have hUhi : U.card ≤ a.r*g := by
    change 0 ≤ (a.r : ℤ)*a.d-a.n at hu
    have hn : a.n ≤ a.r*a.d := by exact_mod_cast (sub_nonneg.mp hu)
    have hh : a.r*K+a.r*g = a.r*a.d := by rw [← Nat.mul_add,hKg]
    rw [hUc]
    change a.n-(a.t+a.r*K+j) ≤ a.r*g
    omega
  have hkV : k ≤ V.card := by
    have hR' : (2 : ℝ) ≤ a.r := by exact_mod_cast (show 2 ≤ a.r by omega)
    have H := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg (α := ℝ) K)
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact_mod_cast (show (K : ℝ)+1 ≤ V.card by linarith only [hV,H,hK'])
  have hgU : g ≤ U.card := by
    have hR' : (2 : ℝ) ≤ a.r := by exact_mod_cast (show 2 ≤ a.r by omega)
    have H := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg (α := ℝ) g)
    exact_mod_cast (show (g : ℝ) ≤ U.card by linarith only [H,hU])
  have hUp : 1 < U.card := by omega
  have hlU : l ≤ U.card := (Nat.sub_le _ _).trans hgU
  have hTrim := rank_one_trim_budget a.r a.t b.m K τ hτsmall hR hRT hMhi
  have hSum (z : ℕ) (hz : z ≤ 1) : h*(1+z) ≤ a.t+j := by
    have H := mul_le_mul_of_nonneg_left (show (1 : ℝ)+z ≤ 2 by exact_mod_cast (show 1+z ≤ 2 by omega))
      (Nat.cast_nonneg (α := ℝ) h)
    have HH : (a.r : ℝ) ≤ 100*(a.t : ℝ) := by exact_mod_cast hRT
    exact_mod_cast (show (h : ℝ)*(1+(z : ℝ)) ≤ (a.t : ℝ)+j by
      linarith only [H,HH,hh,Nat.cast_nonneg (α := ℝ) j,hR₀])
  let y₀ : Fin b.N := ⟨0,by rw [← hUc]; omega⟩
  let w := (rankPairOutside b hm y₀).val
  have hwU : w ∈ U := mem_map_of_mem _ (by simp [Z₀])
  have hwmin (y : ℕ) (hy : y ∈ U) : w ≤ y := by
    obtain ⟨u,_,rfl⟩ := mem_map.mp hy
    apply Fin.le_def.mp
    exact ((initialSegment a.n b.m)ᶜ.orderEmbOfFin _).monotone (by exact Nat.zero_le u.val)
  let C := naturalRankFamily a V U D K g
  let C₁ := naturalRankFamily a V U D k l
  let S₀ := V.powersetCard K ×ˢ U.powersetCard g
  let S₁ := V.powersetCard k ×ˢ U.powersetCard l
  let p := density S₁ (· ∈ C₁)
  have hp₁ : p = b.p D 1 := by
    have nh := natural_rank_reference_density b hm D k l hkl
    change p = b.p D ((k : ℤ)-b.K) at nh
    have H : (k : ℤ)-b.K = 1 := by change ((K+1 : ℕ) : ℤ)-(K : ℤ) = 1; push_cast; ring
    rwa [H] at nh
  have hpLo : γ*(j : ℝ)/(a.r : ℝ) ≤ p := hRank.trans_eq hp₁.symm
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hpLo
  have hCL (x : ℕ) (hx : x ∈ V) :
      density (S₁.filter (fun X => x ∈ X.1)) (· ∈ C₁) ≤ 2*ε := by
    obtain ⟨v,_,rfl⟩ := mem_map.mp hx
    have H := natural_rank_reference_tag_left b hm D k l hkl v
    have hJ : (k : ℤ)-b.K = 1 := by change ((K+1 : ℕ) : ℤ)-(K : ℤ) = 1; push_cast; ring
    rw [hJ] at H
    refine H.trans_le (hInside hPos _ ?_)
    exact complement_inside_label b hm Z₀ _ hx
  let G (X Y : Finset ℕ) : ℝ := if positionRow a.n (X ∪ Y) ∉ D then 1 else 0
  have hS₀ : S₀.Nonempty := by
    obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr ((Nat.le_succ _).trans hkV)
    obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr hgU
    exact ⟨(A,B),mem_product.mpr ⟨hA,hB⟩⟩
  have hG₀ : partitionMean V U K g G ≤ τ/8 := by
    rw [← natural_rank_missing_mean a V U D K g,partition_density_complement _ hS₀ (· ∈ C)]
    have H := natural_rank_reference_density b hm D K g hKg
    change density S₀ (· ∈ C) = b.p D ((K : ℤ)-b.K) at H
    rw [show (K : ℤ)-b.K=0 by change (K : ℤ)-K = 0; exact sub_self _] at H
    change 1-τ/8 < b.p D 0 at hDense_i
    linarith only [H,hDense_i]
  have hGw : boundaryTestMean V U K g G (.right w) ≤ 1-ε/2 := by
    rw [← natural_rank_missing_right_mean a V U D K g w hg₀ hwU,
      partition_density_complement _ (product_right_tag_nonempty V U K g w
        ((Nat.le_succ _).trans hkV) hgU hg₀ hwU) (· ∈ C)]
    have H := natural_rank_reference_tag_right b hm D K g hKg y₀
    change density (S₀.filter (fun X => w ∈ X.2)) (· ∈ C) =
      rankLink b D ((K : ℤ)-b.K) (rankPairOutside b hm y₀) at H
    rw [show (K : ℤ)-b.K=0 by change (K : ℤ)-K = 0; exact sub_self _] at H
    have Hi := hLink_i _ (complement_outside_label b hm Z₀ w hwU).1
    linarith only [H,Hi]
  have hTrial (M : Finset ℕ) (hM : M ⊆ U) (hwM : w ∉ M) (z : ℕ) (hz : z ≤ 1)
      (hMark : (M.card : ℝ)/s ≤ η) (Δ ρ : ℝ) (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1) (hρ : 0 < ρ)
      (hGuard' : 3*Δ/s ≤ ρ/4) (hErr : (h : ℝ)*markedStepError s ρ ≤ η) :
      let W := U \ M
      let E := markedProjection V U M k l z C₁
      let T := V.powersetCard k ×ˢ W.powersetCard (l-z)
      ρ+(h : ℝ)*markedStepLoss s Δ ≤ density T (· ∈ E) →
      (Δ = 1 ∨ (∀ x ∈ V, density (T.filter (fun X => x ∈ X.1)) (· ∈ E)+(h : ℝ)*markedStepError s ρ ≤ Δ) ∧
        (∀ y ∈ W, density (T.filter (fun X => y ∈ X.2)) (· ∈ E)+(h : ℝ)*markedStepError s ρ ≤ Δ)) → False := by
    intro W E T hP hCap
    have hwW : w ∈ W := mem_sdiff.mpr ⟨hwU,hwM⟩
    have hWc : (W.card : ℝ) ≥ (a.r : ℝ)*g/4 := by
      have HC : (W.card : ℝ)+(M.card : ℝ) = U.card := by
        exact_mod_cast (by rw [show W = U \ M from rfl,card_sdiff_of_subset hM]; have := card_le_card hM; omega :
          W.card+M.card=U.card)
      have HM := (div_le_iff₀ hs₀).mp (hMark.trans hη₁)
      have hrG := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ g by exact_mod_cast hg₀) hR₀.le
      change (M.card : ℝ) ≤ 1*((a.r : ℝ)/32) at HM
      linarith only [HC,HM,hrG,hU]
    obtain ⟨hVf,hWf⟩ := rank_one_population_floor a.r h K g V.card W.card z hz hR hK hg hh hV hWc
    have hUfloor : s*g+1 ≤ (U.card : ℝ) := by
      have hR' : (128 : ℝ) ≤ a.r := by exact_mod_cast hR
      have Hg := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg (α := ℝ) g)
      have hG' : (1 : ℝ) ≤ g := by exact_mod_cast hg₀
      dsimp [s]
      linarith only [hU,Hg,hG']
    obtain ⟨hG₀',hGw'⟩ := central_mark_initial_error a V U M hM D K g w s hs₀ hg₀ hwW hUfloor
    change |partitionMean V U K g G - partitionMean V W K g G| ≤ _ at hG₀'
    change |boundaryTestMean V U K g G (.right w) -
      boundaryTestMean V W K g G (.right w)| ≤ _ at hGw'
    let x := LastStretch.top V
    let y := LastStretch.top W
    have hx : x ∈ V := top_mem (card_pos.mp (by omega))
    have hy : y ∈ W := top_mem ⟨w,hwW⟩
    have hlz : 0 < l-z := by dsimp [l]; omega
    have hMarks : (M.card : ℝ)/s ≤ min (τ/2) a₀ := le_min (by linarith only [hMark,hητ,hτ]) (hMark.trans hηa)
    have hGL : partitionMean V W K g G+(h : ℝ)*markedStepError s ρ ≤ τ/2 := by
      linarith only [(neg_le_abs _).trans hG₀',hG₀,hMark,hErr,hητ,hτ]
    have hGW : boundaryTestMean V W K g G (.right w)+(h : ℝ)*markedStepError s ρ ≤ 1-2*a₀ := by
      dsimp [a₀] at *
      linarith only [(neg_le_abs _).trans hGw',hGw,hMark,hErr,hηa,hε]
    have hInit : ρ+(h : ℝ)*markedStepLoss s Δ ≤
        partitionMean V W k (l-z) (fun A B => if (A,B) ∈ E then 1 else 0) :=
      hP.trans_eq (product_slice_passing_density V W k (l-z) E)
    have hLcap : Δ = 1 ∨ boundaryTestMean V W k (l-z)
        (fun A B => if (A,B) ∈ E then 1 else 0) (.left x)+(h : ℝ)*markedStepError s ρ ≤ Δ := by
      refine hCap.imp_right (fun H => ?_)
      rw [← (boundary_tagged_event_mean V W k (l-z) (by dsimp [k]; omega) hlz E).1 x hx]
      exact H.1 x hx
    have hRcap : Δ = 1 ∨ boundaryTestMean V W k (l-z)
        (fun A B => if (A,B) ∈ E then 1 else 0) (.right y)+(h : ℝ)*markedStepError s ρ ≤ Δ := by
      refine hCap.imp_right (fun H => ?_)
      rw [← (boundary_tagged_event_mean V W k (l-z) (by dsimp [k]; omega) hlz E).2 y hy]
      exact H.2 y hy
    exact Htrial a K j z D hm hShift hAd hK (by omega) hz hhr ht hu (hSum z hz)
      M hM x y w s Δ ρ hx hy hwW (fun _ => le_top) (fun _ => le_top) hwmin
      hs hΔ hΔ₁ hρ hGuard'
      (by simpa only [h,Nat.cast_add,Nat.cast_one] using hVf)
      (by simpa only [h,Nat.cast_add,Nat.cast_one] using hWf) hMarks hTrim hInit hLcap hRcap hGL hGW
  obtain ⟨hGD,hLD,hED⟩ := hBD
  have hLD' : (h : ℝ)*markedStepLoss s 1 ≤ ρd := by simpa only [h,Nat.cast_add,Nat.cast_one] using hLD
  have hED' : (h : ℝ)*markedStepError s ρd ≤ η := by simpa only [h,Nat.cast_add,Nat.cast_one] using hED
  by_cases hLarge : δ ≤ p
  · refine hTrial ∅ (empty_subset _) (notMem_empty _) 0 (by decide) (by simpa using hη.le)
      1 ρd (by norm_num) le_rfl hρd (by simpa using hGD) hED' ?_ (Or.inl rfl)
    have hC₁ : C₁ ⊆ V.powersetCard k ×ˢ U.powersetCard l := filter_subset _ _
    simp only [empty_mark_projection V U k l C₁ hC₁,sdiff_empty,Nat.sub_zero]
    change ρd+(h : ℝ)*markedStepLoss s 1 ≤ p
    linarith only [hLD',hρd₀,hLarge]
  have hSmall : p ≤ δ := le_of_lt (not_le.mp hLarge)
  obtain ⟨hmq,z,hz,hPick⟩ := choose_boundary_mark_projection V U k l ε
    (by dsimp [k]; omega) hl hUp hlU hε C₁ hkV hp₀
    (hSmall.trans hδ₁) (hSmall.trans hδ₂) (hSmall.trans hδ₄) hCL
  let M := heavyRankMarks V U k l C₁ ε
  have hM : M ⊆ U := filter_subset _ _
  have hQ : (M.card : ℝ)*(l/U.card : ℝ) ≤ 1/2 := hmq.trans
    ((div_le_iff₀ (sq_pos_of_pos hε)).mpr (by linarith only [hSmall.trans hδ₂]))
  have hwM : w ∉ M := least_label_unmarked V U k l w C₁ ε hwU hwmin hl
    (natural_rank_right_shift b.m V U (complement_inside_label b hm Z₀) (complement_outside_label b hm Z₀)
      D hShift k l)
    (fun X Y hXY => (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hXY).1).2).2)
    hQ
  have hMark : (M.card : ℝ)/s ≤ η := by
    refine (rank_one_mark_count U M a.r g (by omega) (by omega) (by omega) hUhi).trans ?_
    have H : (M.card : ℝ)*(l/U.card : ℝ) ≤ η/64 := hmq.trans
      ((div_le_iff₀ (sq_pos_of_pos hε)).mpr (by nlinarith only [hSmall.trans hδη]))
    linarith only [H]
  rcases hPick with ⟨rfl,hDens,hL,hR⟩ | ⟨rfl,hDens⟩
  · let ρ := γ*(j : ℝ)/(12*(a.r : ℝ))
    obtain ⟨hρ,hGS,hLS,hES⟩ := hBS hPos
    have hLS' : (h : ℝ)*markedStepLoss s (8*ε) ≤ ρ := by simpa only [h,Nat.cast_add,Nat.cast_one] using hLS
    have hES' : (h : ℝ)*markedStepError s ρ ≤ η := by simpa only [h,Nat.cast_add,Nat.cast_one] using hES
    refine hTrial M hM hwM 0 (by decide) hMark (8*ε) ρ
      (by positivity) (by linarith only [hε₁]) hρ hGS hES' ?_ (Or.inr ⟨?_,?_⟩)
    · have H : 4*ρ ≤ p/3 := by
        have He : 4*ρ = (γ*(j : ℝ)/(a.r : ℝ))/3 := by dsimp [ρ]; ring
        linarith only [He,hpLo]
      linarith only [H,hDens,hLS',hρ]
    · intro x hx
      linarith only [hL x hx,hES',hηa,show a₀ = ε/16 from rfl,hε]
    · intro y hy
      linarith only [hR y hy,hES',hηa,show a₀ = ε/16 from rfl,hε]
  · exact hTrial M hM hwM 1 (by decide) hMark 1 ρd (by norm_num) le_rfl hρd
      (by simpa using hGD) hED' (by linarith only [hLD',hρd₁,hDens]) (Or.inl rfl)

end WindowRanks
