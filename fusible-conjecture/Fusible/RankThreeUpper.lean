module

public import Fusible.LowRankCaps
public import Fusible.AffineCanonicalHeight

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private theorem double_grid {x : ℚ} {k : ℕ} (gx : EnxLimit.Grid x (k+1)) :
    EnxLimit.Grid (2*x) k := by
  obtain ⟨i,eq⟩ := gx
  exact ⟨i,by rw [eq,pow_succ]; ring⟩

private theorem grid_parity_right {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x (k+1)) :
    EnxLimit.Grid x k ∨ EnxLimit.Grid (x+bit (k+1)) k := by
  obtain ⟨j,hj⟩ := g
  rcases Int.emod_two_eq_zero_or_one j with p|p
  · left
    have h : (j:ℚ)=2*((j/2:ℤ):ℚ) := by exact_mod_cast (show j=2*(j/2) by omega)
    exact ⟨j/2,by rw [hj,h,pow_succ]; ring⟩
  · right
    have h : (j:ℚ)=2*((j/2:ℤ):ℚ)+1 := by exact_mod_cast (show j=2*(j/2)+1 by omega)
    refine ⟨j/2+1,?_⟩
    rw [hj,h]
    unfold bit
    rw [pow_succ]
    push_cast
    ring

private theorem open_cell_floor {x : ℚ} {d : ℕ} (ng : ¬ EnxLimit.Grid x d) :
    ∃ a : ℚ, EnxLimit.Grid a d ∧ a<x ∧ x<a+bit d := by
  let a : ℚ := (⌊x*(2:ℚ)^d⌋:ℤ)/2^d
  have gd : (0:ℚ)<2^d := by positivity
  have ga : EnxLimit.Grid a d := ⟨_,rfl⟩
  have lo : a≤x := (div_le_iff₀ gd).mpr (Int.floor_le _)
  have hi : x<a+bit d := by
    have f := Int.lt_floor_add_one (x*(2:ℚ)^d)
    apply (lt_div_iff₀ gd).mpr at f
    simpa [a,bit,add_div] using f
  exact ⟨a,ga,lt_of_le_of_ne lo fun eq => ng (eq ▸ ga),hi⟩

private theorem rank_split_range {q F G : ℚ} (s : Split q F G) : q-1<F ∧ F<q := by
  have leg := abs_lt.mp s.valid
  constructor <;> linarith [s.value]

private theorem floor_at_least_two {d : ℕ} {A F : ℚ} (gA : EnxLimit.Grid A d)
    (F2 : 2<F) (hi : F<A+bit d) : 2≤A := by
  by_contra! small
  have grid : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
  have step := gStep gA grid small
  change A+bit d≤2 at step
  linarith

private theorem floor_hmax {A F : ℚ} {d : ℕ} (fa : IsFusible A) (f : IsFusible F)
    (lo : A<F) (hi : F<A+bit d) : d≤hmax A := by
  by_contra! bad
  have gap : bit d≤gapOf A := Theorem6.bit_le (by omega : hmax A+1≤d)
  exact (succ_eq fa).2 F f ⟨lo,by change F<A+gapOf A; linarith⟩

private theorem run_cell_pair {A B F G : ℚ} {d : ℕ}
    (fa : IsFusible A) (fb : IsFusible B) (B1 : 1≤B)
    (ff : IsFusible F) (fg : IsFusible G)
    (lo : A<F) (hi : F<A+bit d) (sum : F+G=A+B+bit d)
    (priceA : hmax A=d) (priceB : d≤hmax B) (capB : hmax B≤d+1) :
    max (hmax F) (hmax G)≤d+2 ∧ ¬ HasLeftRank 2 F ∧ ¬ HasLeftRank 2 G ∧
      (hmax B=d → max (hmax F) (hmax G)≤d+1 ∧ ¬ HasLeftRank 1 F ∧ ¬ HasLeftRank 1 G) := by
  rw [← priceA] at hi
  obtain ⟨j,e,height⟩ := run_char fa ff lo.le hi
  change F=Splits.sj A j at e
  have jpos : 0<j := by
    by_contra! jz
    have j0 : j=0 := by omega
    rw [j0,RunWords.sj_zero] at e
    linarith
  have fval : F=A+bit d-bit (d+j) := by rw [e,Splits.sj_c,Splits.two_gap,priceA]
  have gval : G=B+bit (d+j) := by linarith
  have fh : hmax F=d+j := by rwa [priceA] at height
  have jBound : d+j≤hmax B+1 := by
    by_contra! bad
    have less : bit (d+j)<gapOf B := Theorem6.bit_lt bad
    exact (succ_eq fb).2 G fg ⟨by linarith [bit_pos (d+j)],by change G<B+gapOf B; linarith⟩
  have sf : IsSucc F := by
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    exact e ▸ Theorem6.run_point_succ' fa i
  have nf : ¬ HasLeftRank 2 F := fun r => r.pred.no_succ sf
  have gh : hmax G≤d+2 ∧ ¬ HasLeftRank 2 G := by
    rcases (show d+j=hmax B+1 ∨ d+j=hmax B by omega) with succ|top
    · have ge : G=B+gapOf B := by rw [gval,succ]; rfl
      have h : hmax G=hmax B+1 := ge ▸ hmax_succ fb
      exact ⟨by omega,fun r => r.pred.no_succ ⟨B,fb,ge⟩⟩
    · have ge : G=B+2*gapOf B := by rw [gval,top,Splits.two_gap]
      have hh := (SE1.kz fb (show 0<B by linarith)).2.2.2.1
      rw [ge]
      exact ⟨by omega,run_top_not_left_rank_two fb⟩
  refine ⟨max_le (by omega) gh.1,nf,gh.2,?_⟩
  intro eB
  have j1 : j=1 := by omega
  have ge : G=B+gapOf B := by
    rw [gval,j1,← eB]
    rfl
  have hG : hmax G=hmax B+1 := ge ▸ hmax_succ fb
  exact ⟨max_le (by omega) (by omega),fun r => r.no_succ sf,fun r => r.no_succ ⟨B,fb,ge⟩⟩

private theorem reflected_open_cell_bound {q F G A B : ℚ} {m i : ℕ}
    (ih : IH q) (q3 : 3<q) (i1 : 0<i) (i3 : i≤3) (no : ¬ HasLeftRank (i+1) q) (qg : EnxLimit.Grid q (m+1))
    (qng : ¬ EnxLimit.Grid q m) (s : Split q F G)
    (ga : EnxLimit.Grid A (m+1)) (gb : EnxLimit.Grid B (m+1)) (ac : EnxLimit.Grid A m)
    (al : A<F) (au : F<A+bit (m+1)) (bl : B<G) (bu : G<B+bit (m+1))
    (sum : F+G=A+B+bit (m+1)) :
    max (hmax F) (hmax G)≤m+i ∧ ¬ HasLeftRank (i-1) F ∧ ¬ HasLeftRank (i-1) G := by
  let d := m+1
  let U := B+bit d
  have fbox := rank_split_range s
  have gbox := rank_split_range s.swap
  have ac2 : 2≤A := floor_at_least_two ga (by linarith) au
  have bc2 : 2≤B := floor_at_least_two gb (by linarith) bu
  have gu : EnxLimit.Grid U d := gAdd gb (gPow d d le_rfl)
  have total : A+U=2*q-1 := by unfold U d; linarith [s.value]
  have sg : EnxLimit.Grid (2*q-1) m := gSub (double_grid qg) (gOne m)
  have uc : EnxLimit.Grid U m := by
    convert gSub sg ac using 1
    linarith
  have gl := gSub qg (gOne d)
  have alp : q-1<A := by
    by_contra! bad
    rcases bad.eq_or_lt with e|strict
    · exact qng (by convert gAdd ac (gOne m) using 1; linarith)
    · have step := gStep ga gl strict
      change A+bit d≤q-1 at step
      linarith
  have uhi : U<q := by
    by_contra! bad
    rcases bad.eq_or_lt with e|strict
    · exact qng (e.symm ▸ uc)
    · have step := gStep qg gu strict
      change q+bit d≤U at step
      unfold U at step
      linarith
  have fa := Shape.rounded s.left ga (by linarith)
    (by change A-bit d<F; linarith [bit_pos d]) au
  have fb := Shape.rounded s.right gb (by linarith)
    (by change B-bit d<G; linarith [bit_pos d]) bu
  have fU := Shape.rounded s.right gu (by linarith [bit_pos d])
    (by change U-bit d<G; unfold U; linarith)
    (by change G<U+bit d; exact bu.trans (lt_add_of_pos_right _ (bit_pos d)))
  have hA := floor_hmax fa s.left al au
  have hB := floor_hmax fb s.right bl bu
  have limA : Limit A := ⟨fa,by linarith,RunLow32.not_succ_of_grid
    (q := hmax A-1) (by omega) (gUp ac (by omega))⟩
  have legal : |A-U|<1 := by rw [abs_lt]; constructor <;> linarith
  have rankA := Limit.hasLeftRank limA
  have rankU0 := right_grid_endpoint_left_rank ih (by linarith : 1≤B) fb gb uhi.le fU (by omega : d+0≤hmax B)
  have rankU : HasLeftRank 1 U := rankU0
  have caps := low_rank_height_lower_bound ih
  have eqQ : (A+U+1)/2=q := by linarith
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
  · exact (no (eqQ ▸ rankA.fuse rankU legal)).elim
  · have eqA : hmax A=d := by
      apply le_antisymm _ hA
      by_contra! tall
      have rA := caps A fa (by linarith) (al.trans fbox.2) m 1 ac (by decide) (by omega)
      exact no (eqQ ▸ rA.fuse rankU legal)
    have eqB : hmax B=d := by
      apply le_antisymm _ hB
      by_contra! tall
      have rU := right_grid_endpoint_left_rank ih (by linarith : 1≤B) fb gb uhi.le fU (by omega : d+1≤hmax B)
      exact no (eqQ ▸ rankA.fuse rU legal)
    exact (run_cell_pair fa fb (by linarith) s.left s.right al au sum eqA hB (by omega)).2.2.2 eqB
  · have upperA : hmax A≤d+1 := by
      by_contra! tall
      have rA := caps A fa (by linarith) (al.trans fbox.2) m 2 ac (by decide) (by omega)
      exact no (show HasLeftRank 4 q from (show (A+U+1)/2=q by linarith) ▸ rA.fuse rankU legal)
    have upperB : hmax B≤d+1 := by
      by_contra! tall
      have rU := right_grid_endpoint_left_rank ih (by linarith : 1≤B) fb gb uhi.le fU (by omega : d+2≤hmax B)
      exact no (show HasLeftRank 4 q from (show (A+U+1)/2=q by linarith) ▸ rankA.fuse rU legal)
    have le : hmax A=d ∨ hmax B=d := by
      by_contra! tall
      have rA := caps A fa (by linarith) (al.trans fbox.2) m 1 ac (by decide) (by omega)
      have rU := right_grid_endpoint_left_rank ih (by linarith : 1≤B) fb gb uhi.le fU (by omega : d+1≤hmax B)
      exact no (show HasLeftRank 4 q from (show (A+U+1)/2=q by linarith) ▸ rA.fuse rU legal)
    rcases le with eq|eq
    · obtain ⟨h,nf,ng,_⟩ := run_cell_pair fa fb (by linarith) s.left s.right al au sum eq hB upperB
      exact ⟨h,nf,ng⟩
    · have r := run_cell_pair fb fa (by linarith) s.right s.left bl bu (by linarith : G+F=B+A+bit d)
        eq hA upperA
      exact ⟨by simpa only [max_comm] using r.1,r.2.2.1,r.2.1⟩

private theorem off_grid_bound {q F G : ℚ} {m i : ℕ} (q3 : 3<q) (ih : IH q)
    (i1 : 0<i) (i3 : i≤3) (no : ¬ HasLeftRank (i+1) q) (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
    (s : Split q F G) (ng : ¬ EnxLimit.Grid F (m+1)) :
    max (hmax F) (hmax G)≤m+i ∧ ¬ HasLeftRank (i-1) F ∧ ¬ HasLeftRank (i-1) G := by
  let d := m+1
  have gg : EnxLimit.Grid (F+G) d := by
    convert gSub (gAdd qg qg) (gOne d) using 1
    linarith [s.value]
  have ngg : ¬ EnxLimit.Grid G d := by
    intro g
    apply ng
    convert gSub gg g using 1
    ring
  obtain ⟨A,ga,al,au⟩ := open_cell_floor ng
  obtain ⟨B,gb,bl,bu⟩ := open_cell_floor ngg
  have gt := gAdd ga gb
  have sum : F+G=A+B+bit d := by
    apply le_antisymm
    · by_contra! bad
      have gap := gStep (gAdd gt (gPow d d le_rfl)) gg bad
      change A+B+bit d+bit d≤F+G at gap
      linarith
    · exact gStep gt gg (by linarith)
  rcases grid_parity_right ga with ac|asc
  · exact reflected_open_cell_bound ih q3 i1 i3 no qg qng s ga gb ac al au bl bu sum
  · have sg : EnxLimit.Grid (2*q-1) m := gSub (double_grid qg) (gOne m)
    have bc : EnxLimit.Grid B m := by
      convert gSub sg asc using 1
      linarith [s.value]
    have r := reflected_open_cell_bound ih q3 i1 i3 no qg qng s.swap gb ga bc bl bu al au (by linarith)
    exact ⟨by simpa only [max_comm] using r.1,r.2.2,r.2.1⟩

private theorem ranked_split_bound {q F G : ℚ} {m i : ℕ} (q3 : 3<q) (ih : IH q)
    (i1 : 0<i) (i3 : i≤3) (no : ¬ HasLeftRank (i+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
    (s : Split q F G) : hmax F≤m+i := by
  let d := m+1
  have ff := rank_split_range s
  have fg := rank_split_range s.swap
  by_cases gf : EnxLimit.Grid F d
  · by_contra! tall
    have caps := low_rank_height_lower_bound ih
    have rF : HasLeftRank i F := by
      rw [show i=(i-1)+1 by omega]
      exact caps F s.left (by linarith) ff.2 d (i-1) gf (by omega) (by omega)
    have sg : EnxLimit.Grid (F+G) m := by
      convert gSub (double_grid qg) (gOne m) using 1
      linarith [s.value]
    have ngF : ¬ EnxLimit.Grid F m := by
      intro f
      have rF' := caps F s.left (by linarith) ff.2 m i f i3 tall
      exact no (s.value ▸ rF'.fuse (j := 0) s.right s.valid)
    have gg : EnxLimit.Grid G d := by
      convert gSub (gUp sg (by omega : m≤d)) gf using 1
      ring
    have ngG : ¬ EnxLimit.Grid G m := by
      intro g
      apply ngF
      convert gSub sg g using 1
      ring
    have sG : IsSucc G := by
      by_contra! ns
      have lG : Limit G := ⟨s.right,by linarith,ns⟩
      exact no (s.value ▸ rF.fuse (Limit.hasLeftRank lG) s.valid)
    have hG : hmax G=d := by
      apply le_antisymm
      · by_contra! large
        exact RunLow32.not_succ_of_grid (q := hmax G-1) (by omega) (gUp gg (by omega)) sG
      · by_contra! small
        exact ngG (Splits.gridF s.right (by omega))
    have lF : Limit F := ⟨s.left,by linarith,(rank_weaken i1 rF).no_succ⟩
    let a := F-bit (d+1)
    let b := G+bit (d+1)
    have fa : IsFusible a := limit_sub_grid lF.1 lF.2.1 lF.2.2 (gUp gf (Nat.le_succ _))
    have eb : b=G+gapOf G := by unfold b gapOf bit; rw [hG]
    have fb : IsFusible b := eb.symm ▸ (succ_eq s.right).1
    have ga : EnxLimit.Grid a (d+1) := gSub (gUp gf (Nat.le_succ _)) (gPow _ _ le_rfl)
    have an : ¬ EnxLimit.Grid a d := by
      intro bad
      have bgrid : EnxLimit.Grid (bit (d+1)) d := by convert gSub gf bad using 1; unfold a; ring
      exact Splits.not_grid_half d bgrid
    have fcoarse := (grid_parity_right gf).resolve_left ngF
    have gcoarse := (grid_parity_right gg).resolve_left ngG
    have diff : EnxLimit.Grid (F-G) m := by convert gSub fcoarse gcoarse using 1; ring
    have ord := abs_lt.mp s.valid
    have dl := gStep (u := -1) (v := F-G) ⟨-((2:ℤ)^m),by push_cast; field_simp⟩ diff ord.1
    have sh : bit m=2*bit (d+1)+bit d := by
      unfold d
      rw [Theorem6.bit_succ m,Theorem6.bit_succ (m+1)]
      ring
    have legal : |a-b|<1 := by
      rw [abs_lt]
      unfold a b
      change -1+bit m≤F-G at dl
      constructor
      · linarith only [dl,sh,bit_pos d]
      · linarith only [ord.2,bit_pos (d+1)]
    have sp : Split q a b := ⟨fa,fb,legal,by unfold a b; linarith [s.value]⟩
    have above : d+1≤hmax a := by
      by_contra! small
      exact an (Splits.gridF fa (by omega))
    have a2 : 15/8≤a := by
      have f2 : 2<F := by linarith
      have g2 : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
      have s2 := gStep g2 gf f2
      change 2+bit d≤F at s2
      unfold a
      linarith [Theorem6.bit_le (show d≤d+1 by omega)]
    have runEnd (h : hmax a=d+1) : F=a+2*gapOf a := by
      rw [Splits.two_gap,h]
      unfold a bit
      ring
    have rankA : HasLeftRank (i-1) a := by
      rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
      · exact fa
      · apply Limit.hasLeftRank
        refine ⟨fa,by linarith,?_⟩
        intro sc
        have cap : hmax a≤d+1 := by
          by_contra! high
          exact RunLow32.not_succ_of_grid (q := hmax a-1) (by omega) (gUp ga (by omega)) sc
        exact run_top_not_left_rank_two fa (runEnd (by omega) ▸ rF)
      · by_contra! low
        have aCap : hmax a≤d+2 := by
          by_contra! large
          exact low (caps a fa a2 (rank_split_range sp).2 (d+1) 1 ga (by decide) (by omega))
        rcases (show hmax a=d+1 ∨ hmax a=d+2 by omega) with first|second
        · exact run_top_not_left_rank_two fa (runEnd first ▸ rF.pred)
        · have lim : Limit a := ⟨fa,by linarith,RunLow32.not_succ_of_grid second ga⟩
          have e : F=a+4*gapOf a := by
            unfold a
            rw [show 4*gapOf (F-bit (d+1))=bit (d+1) by
              show 4*gapOf a=bit (d+1)
              unfold gapOf bit
              rw [second,show d+2+1=d+1+2 by omega,pow_add]
              field_simp; ring]
            ring
          exact rank_two_top_not_left_rank_three lim (e ▸ rF)
    exact (off_grid_bound q3 ih i1 i3 no qg qng sp an).2.1 rankA
  · exact (le_max_left _ _).trans (off_grid_bound q3 ih i1 i3 no qg qng s gf).1

/-- Above three, smaller Good and left rank at most i, for i≤3, bound
the height by the reduced denominator exponent plus i. -/
theorem small_rank_height_upper {q : ℚ} {m i : ℕ} (q3 : 3<q) (fq : IsFusible q)
    (ih : IH q) (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
    (i1 : 0<i) (i3 : i≤3) (no : ¬ HasLeftRank (i+1) q) : hmax q≤m+1+i := by
  obtain ⟨F,G,s,_,h⟩ := tallest' fq (by linarith)
  have hf := ranked_split_bound q3 ih i1 i3 no qg qng s
  have hg := ranked_split_bound q3 ih i1 i3 no qg qng s.swap
  omega

/-- The height upper bound specialized to left rank at most three. -/
theorem rank_three_height_upper {q : ℚ} {m : ℕ} (q3 : 3<q) (fq : IsFusible q)
    (ih : IH q) (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
    (no : ¬ HasLeftRank 4 q) : hmax q≤m+4 :=
  small_rank_height_upper q3 fq ih qg qng (by decide : 0<3) (by decide) no

abbrev parent : ℚ := 3073/1024
abbrev reference : ℚ := 6145/2048

/-- The exact height at the rank-three accumulation agrees with its
canonical reference. -/
theorem frontier_rank_three_cutoff_good (height : hmax parent=hmax reference+1) :
    Good FrontierRankThreeCutoff := by
  let Q := FrontierRankThreeCutoff
  let d := hmax parent-2
  have hp : 716≤hmax parent := by
    have hr : 715≤hmax reference := first_ref_height_lower
    omega
  have bQ : Q=parent+bit d := by
    unfold Q FrontierRankThreeCutoff
    rw [SE1.gap_two height.symm]
    unfold d gapOf bit
    rw [show hmax parent+1=(hmax parent-2)+3 by omega,pow_add]
    field_simp
    ring
  have Pgrid : EnxLimit.Grid parent (d-1) :=
    gUp (n := 10) ⟨3073,by norm_num [parent]⟩ (by unfold d; omega)
  have qgrid : EnxLimit.Grid Q ((d-1)+1) := by
    rw [show (d-1)+1=d by unfold d; omega,bQ]
    exact gAdd (gUp Pgrid (by omega)) (gPow d d le_rfl)
  have qNot : ¬ EnxLimit.Grid Q (d-1) := by
    intro grid
    have diff := gSub grid Pgrid
    rw [bQ,add_sub_cancel_left] at diff
    exact Splits.not_grid_half (d-1) (by
      rw [show (d-1)+1=d by unfold d; omega]
      exact diff)
  have above : 3<Q := by rw [bQ]; linarith [bit_pos d,show (3:ℚ)<parent by norm_num [parent]]
  have upper := rank_three_height_upper above (frontier_rank_three_cutoff_limit height).1
    (good_below_frontier_rank_three height) qgrid qNot (frontier_rank_three_not_rank_four height)
  have aff : ref Q (2049/1024) 0=reference+8*gapOf reference := by
    rw [frontier_first_strip_affine]
    unfold Q FrontierRankThreeCutoff
    change reference+2*(parent+4*gapOf reference-parent)=_
    ring
  have fh : hmax (reference+8*gapOf reference)=hmax reference+1 := frontier_reference_eight_gap.2
  have n : 15≤hmax reference+1 := by omega
  have small : gapOf reference≤bit 15 := Theorem6.bit_le n
  change gapOf reference≤1/32768 at small
  have lo : parent≤Q := by rw [bQ]; linarith [bit_pos d]
  have hi : Q<parent+1/4096 := by unfold Q FrontierRankThreeCutoff; linarith
  have iv := frontier_first_strip lo hi
  have elo : Theorem6.edge (2049/1024) 0≤Q := by
    simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.1
  have ehi : Q<Theorem6.edge (2049/1024) (0+1) := by
    simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using iv.2.2.2.2.2
  obtain ⟨legal,bv⟩ := Theorem6.window_fusion elo ehi
  have rf : IsFusible (ref Q (2049/1024) 0) := aff.symm ▸ frontier_reference_eight_gap.1
  have lbv := (Splits.fuse_lb (Splits.sj_fus iv.1 1).1 rf legal bv.symm).2.2
  change hmax (ref Q (2049/1024) 0)+1≤hmax Q at lbv
  rw [aff,fh] at lbv
  apply frontier_rank_three_cutoff_good_iff.mpr
  change hmax Q=hmax (reference+8*gapOf reference)+1
  rw [fh]
  unfold d at upper
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_three_height_upper
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_rank_three_cutoff_good
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.small_rank_height_upper
