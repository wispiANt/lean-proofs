module

public import Fusible.FineRankReflection
public import Fusible.FiniteRoofCells
public import Fusible.ExceptionalRoofCharacterization

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos)
noncomputable section

private theorem reflected_finite_rank_open_cell {q F G A B : ℚ} {m p : ℕ}
    (ih : IH q)
    (q3 : 3<q) (p4 : 4≤p) (no : ¬HasLeftRank (p+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) (s : Split q F G)
    (ga : EnxLimit.Grid A (m+1)) (gb : EnxLimit.Grid B (m+1)) (ac : EnxLimit.Grid A m)
    (al : A<F) (au : F<A+bit (m+1)) (bl : B<G) (bu : G<B+bit (m+1))
    (sum : F+G=A+B+bit (m+1)) :
    max (hmax F) (hmax G)≤m+p ∧ ¬HasLeftRank (p-1) F ∧ ¬HasLeftRank (p-1) G := by
  let d := m+1
  let U := B+bit d
  have fbox := reflection_rank_split_range s
  have gbox := reflection_rank_split_range s.swap
  have ac2 : 2≤A := reflection_floor_at_least_two ga (by linarith) au
  have bc2 : 2≤B := reflection_floor_at_least_two gb (by linarith) bu
  have gu : EnxLimit.Grid U d := gAdd gb (gPow d d le_rfl)
  have total : A+U=2*q-1 := by unfold U d; linarith [s.value]
  have sg : EnxLimit.Grid (2*q-1) m := gSub (reflection_double_grid qg) (gOne m)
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
  have hA := reflection_floor_hmax fa s.left al au
  have hB := reflection_floor_hmax fb s.right bl bu
  have legal : |A-U|<1 := by rw [abs_lt]; constructor <;> linarith
  have rankU0 := right_grid_endpoint_left_rank ih (by linarith : 1≤B) fb gb uhi.le fU (by omega : d+0≤hmax B)
  have rankU : HasLeftRank 1 U := rankU0
  let α := hmax A-d
  let β := hmax B-d
  have hAe : hmax A=d+α := by unfold α; omega
  have hBe : hmax B=d+β := by unfold β; omega
  have valued : (A+U+1)/2=q := by linarith
  have sU : Split q A U := ⟨fa,fU,legal,valued⟩
  have limitU : Limit U := ⟨fU,by linarith,rankU.no_succ⟩
  have capA (i : ℕ) (na : ¬HasLeftRank (i+1) A) : hmax A≤m+i :=
    height_cap_with_grid_limit_mate ih (by linarith) ac2 ac uc limitU sU no na
  have A_cap : α≤p-2 := by
    by_contra! over
    have r : HasLeftRank p A := by
      by_contra! na
      have e := capA (p-1) (by simpa only [show p-1+1=p by omega] using na)
      omega
    exact no (valued ▸ r.fuse rankU legal)
  have rankA : HasLeftRank (α+1) A := by
    by_contra! na
    have e := capA α na
    omega
  have budget := reflected_floor_surplus_budget ih sU (by linarith : 1≤B) fb gb hB rankA no
  change α+β+2≤p at budget
  let V := A+bit d
  have gv : EnxLimit.Grid V d := gAdd ga (gPow d d le_rfl)
  have fV : IsFusible V := Shape.rounded s.left gv (by linarith [bit_pos d])
    (by change V-bit d<F; unfold V; linarith)
    (by change F<V+bit d; exact au.trans (lt_add_of_pos_right _ (bit_pos d)))
  have bmin : q-1≤B := by
    by_contra! bad
    have step := gStep gb gl bad
    change B+bit d≤q-1 at step
    linarith
  have bflow : q-1<B := by
    apply lt_of_le_of_ne bmin
    intro eq
    have r := add_one_every_left_rank (eq.symm ▸ fb) (by linarith : 1≤q-1) (p+1)
    exact no (by simpa using r)
  have vb : (V+B+1)/2=q := by unfold V; linarith [s.value]
  have vup : V<q := by linarith
  have validVB : |V-B|<1 := by rw [abs_lt]; constructor <;> linarith
  have nV : ¬HasLeftRank (p+1) V := fun rank => no (vb ▸ rank.fuse (j := 0) fb validVB)
  have nU : ¬HasLeftRank (p+1) U := fun rank => by
    have e := valued ▸ HasLeftRank.fuse (i := 0) fa rank legal
    exact no (by simpa using e)
  obtain ⟨e,a,el,ao,_,da,wa,ha,na⟩ :=
    finite_roof_cell_operand ih ac2 fa ga vup.le hAe nV s.left al au
  obtain ⟨f,b,fl,bo,_,db,wb,hb,nb⟩ :=
    finite_roof_cell_operand ih bc2 fb gb uhi.le hBe nU s.right bl bu
  have hgA : EnxLimit.Grid (A+bit d-F) e := ⟨a,by simpa using da⟩
  have hgB : EnxLimit.Grid (B+bit d-G) f := ⟨b,by simpa using db⟩
  have add : (A+bit d-F)+(B+bit d-G)=bit d := by linarith
  have ef : e=f := by
    rcases lt_trichotomy e f with lt|eq|gt
    · have gr : EnxLimit.Grid (B+bit d-G) e := by
        convert gSub (gPow d e el.le) hgA using 1
        linarith
      exact (reflection_earlier_grid_impossible bo db lt gr).elim
    · exact eq
    · have gr : EnxLimit.Grid (A+bit d-F) f := by
        convert gSub (gPow d f fl.le) hgB using 1
        linarith
      exact (reflection_earlier_grid_impossible ao da gt gr).elim
  subst f
  have share : (a:ℚ)/2^e+(b:ℚ)/2^e=bit d := by rw [← da,← db,add]
  have heights := complementary_reflected_height_bound el.le ao share budget wa wb ha hb
  refine ⟨by simpa [d,show m+1+p-1=m+p by omega] using heights,?_,?_⟩
  · exact fun high => na (rank_weaken (by omega) high)
  · exact fun high => nb (rank_weaken (by omega) high)

theorem finite_rank_off_grid {q F G : ℚ} {m p : ℕ} (q3 : 3<q) (ih : IH q)
    (p4 : 4≤p) (no : ¬HasLeftRank (p+1) q) (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
    (s : Split q F G) (ng : ¬ EnxLimit.Grid F (m+1)) :
    max (hmax F) (hmax G)≤m+p ∧ ¬ HasLeftRank (p-1) F ∧ ¬ HasLeftRank (p-1) G := by
  let d := m+1
  have gg : EnxLimit.Grid (F+G) d := by
    convert gSub (gAdd qg qg) (gOne d) using 1
    linarith [s.value]
  have ngg : ¬ EnxLimit.Grid G d := by
    intro g
    apply ng
    convert gSub gg g using 1
    ring
  obtain ⟨A,ga,al,au⟩ := reflection_open_cell_floor ng
  obtain ⟨B,gb,bl,bu⟩ := reflection_open_cell_floor ngg
  have gt := gAdd ga gb
  have sum : F+G=A+B+bit d := by
    apply le_antisymm
    · by_contra! bad
      have gap := gStep (gAdd gt (gPow d d le_rfl)) gg bad
      change A+B+bit d+bit d≤F+G at gap
      linarith
    · exact gStep gt gg (by linarith)
  rcases reflection_grid_parity_right ga with ac|asc
  · exact reflected_finite_rank_open_cell ih q3 p4 no qg qng s ga gb ac al au bl bu sum
  · have sg : EnxLimit.Grid (2*q-1) m := gSub (reflection_double_grid qg) (gOne m)
    have bc : EnxLimit.Grid B m := by
      convert gSub sg asc using 1
      linarith [s.value]
    have r := reflected_finite_rank_open_cell ih q3 p4 no qg qng s.swap gb ga bc bl bu al au (by linarith)
    exact ⟨by simpa only [max_comm] using r.1,r.2.2,r.2.1⟩

private theorem split_child_finite_height {q A U : ℚ} {k p : ℕ} (ih : IH q)
    (q3 : 3<q) (sq : Split q A U) (grid : EnxLimit.Grid A k) (no : ¬HasLeftRank (p+1) q) :
    ∃ j e : ℕ, j≤p ∧ e+1≤k ∧ EnxLimit.Grid A (e+1) ∧ ¬EnxLimit.Grid A e ∧
      HasLeftRank j A ∧ ¬HasLeftRank (j+1) A ∧
      (hmax A=e+1+j ∨ (hmax A=e+1+j+1 ∧ 2≤j ∧ RankExceptionReach j A)) := by
  classical
  have noA : ¬HasLeftRank (p+1) A := fun rank => no (sq.value ▸ rank.fuse (j := 0) sq.right sq.valid)
  let ex : ∃ j, ¬HasLeftRank (j+1) A := ⟨p,noA⟩
  let j := Nat.find ex
  have jp : j≤p := Nat.find_min' ex noA
  have nj : ¬HasLeftRank (j+1) A := Nat.find_spec ex
  have hj : HasLeftRank j A := by
    by_cases zero : j=0
    · rw [zero]
      exact sq.left
    · have least := Nat.find_min ex (show j-1<j by omega)
      simpa only [Nat.sub_add_cancel (show 1≤j by omega),not_not] using least
  have range := reflection_rank_split_range sq
  obtain ⟨e,g,ng⟩ := finite_rank_exact_denominator sq.left (by linarith) noA
  have ek : e+1≤k := by by_contra! bad; exact ng (gUp grid (by omega))
  have price := earlier_finite_rank_height_or_exception ih A sq.left (by linarith) range.2 e g ng hj nj
  exact ⟨j,e,jp,ek,g,ng,hj,nj,price⟩

private theorem successor_exact_grid_height {x : ℚ} {m : ℕ} (fx : IsFusible x)
    (s : IsSucc x) (g : EnxLimit.Grid x (m+1)) (ng : ¬EnxLimit.Grid x m) : hmax x=m+1 := by
  apply le_antisymm
  · by_contra! large
    exact RunLow32.not_succ_of_grid (q := hmax x-1) (by omega) (gUp g (by omega)) s
  · by_contra! small
    exact ng (gridF fx (by omega))

private theorem exception_no_exact_successor_mate {q A U : ℚ} {j m p : ℕ}
    (q2 : 2≤q) (s : Split q A U) (no : ¬HasLeftRank p q)
    (ga : EnxLimit.Grid A (m+1)) (nga : ¬EnxLimit.Grid A m)
    (gu : EnxLimit.Grid U (m+1)) (ngu : ¬EnxLimit.Grid U m) (su : IsSucc U)
    (reach : RankExceptionReach j A) (j2 : 2≤j) : False := by
  let d := m+1
  let w := bit d
  have hu := successor_exact_grid_height s.right su gu ngu
  have prev : IsFusible (U-w) := by
    obtain ⟨z,fz,eq⟩ := su
    have h := hmax_succ fz
    change U=S z at eq
    change hmax (S z)=hmax z+1 at h
    rw [←eq] at h
    have zw : gapOf z=w := by unfold gapOf w bit; rw [show hmax z+1=d by omega]
    have e : U-w=z := by unfold S at eq; linarith
    exact e.symm ▸ fz
  have rank := reach.right_anchor_all_ranks j2 ga (by simpa [d] using nga) p
  have ord := abs_lt.mp s.valid
  have newVal : (A+w+(U-w)+1)/2=q := by linarith [s.value]
  by_cases room : A-U+2*w<1
  · have valid : |A+w-(U-w)|<1 := by rw [abs_lt]; constructor <;> linarith [bit_pos d]
    exact no (newVal ▸ rank.fuse (j := 0) prev valid)
  have ag := (reflection_grid_parity_right ga).resolve_left nga
  have ug := (reflection_grid_parity_right gu).resolve_left ngu
  have dg : EnxLimit.Grid (A-U) m := by convert gSub ag ug using 1; ring
  have upper := gStep dg (gOne m) ord.2
  change A-U+bit m≤1 at upper
  have rel : bit m=2*w := by unfold w d; rw [Theorem6.bit_succ]; ring
  have eq : q-1=U-w := by linarith [s.value]
  have f : IsFusible (q-1) := eq.symm ▸ prev
  exact no (by simpa using add_one_every_left_rank f (by linarith : 1≤q-1) p)

/-- When a coarse exceptional child and a coarser mate fuse to a parent,
its next finer-grid neighbor has infinite left rank. -/
theorem exceptional_split_parent_anchor {q A U : ℚ} {j m : ℕ}
    (s : Split q A U) (ga : EnxLimit.Grid A m) (nga : ¬EnxLimit.Grid A (m-1))
    (gu : EnxLimit.Grid U m) (reach : RankExceptionReach j A) (j2 : 2≤j) :
    InfiniteLeftRank (q+bit (m+1)) := by
  intro p
  have rank := reach.right_anchor_all_ranks j2 ga nga p
  have ord := abs_lt.mp s.valid
  have h : bit m=2*bit (m+1) := by rw [Theorem6.bit_succ]; ring
  by_cases room : A-U+bit m<1
  · have valid : |A+bit m-U|<1 := by rw [abs_lt]; constructor <;> linarith [bit_pos m]
    have value : (A+bit m+U+1)/2=q+bit (m+1) := by linarith [s.value]
    exact value ▸ rank.fuse (j := 0) s.right valid
  have bound := gStep (gSub ga gu) (gOne m) ord.2
  change A-U+bit m≤1 at bound
  have eq : q+bit (m+1)=A+bit m := by linarith [s.value]
  exact eq.symm ▸ rank


private theorem regular_exact_grid_arm_priced {q F G : ℚ} {m p : ℕ}
    (ih : IH q) (q3 : 3<q) (p4 : 4≤p) (no : ¬HasLeftRank (p+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) (s : Split q F G)
    (gf : EnxLimit.Grid F (m+1)) (ngF : ¬EnxLimit.Grid F m)
    (gg : EnxLimit.Grid G (m+1)) (ngG : ¬EnxLimit.Grid G m) (rF : HasLeftRank p F) : False := by
  let d := m+1
  have ff := reflection_rank_split_range s
  have fg := reflection_rank_split_range s.swap
  have sG : IsSucc G := by
    by_contra! ns
    have lG : Limit G := ⟨s.right,by linarith,ns⟩
    exact no (s.value ▸ rF.fuse (Limit.hasLeftRank lG) s.valid)
  have hG := successor_exact_grid_height s.right sG gg ngG
  have lF : Limit F := ⟨s.left,by linarith,(rank_weaken (by omega : 1≤p) rF).no_succ⟩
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
  have fcoarse := (reflection_grid_parity_right gf).resolve_left ngF
  have gcoarse := (reflection_grid_parity_right gg).resolve_left ngG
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
  have rA : HasLeftRank (p-1) a := by
    by_contra! low
    have a2 : 2≤a := by
      have f2 : 2<F := by linarith
      have g2 : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
      have s2 := gStep g2 gf f2
      change 2+bit d≤F at s2
      unfold a
      linarith [Theorem6.bit_le (show d≤d+1 by omega)]
    have loH : d+1≤hmax a := by
      by_contra! small
      exact an (Splits.gridF fa (by omega))
    obtain ⟨j,e,_,ed,ge,_,rj,_,price⟩ := split_child_finite_height ih q3 sp ga no
    have eEq : e=d := by
      by_contra! neq
      exact an (gUp ge (by omega))
    have je : j≤p-2 := by
      by_contra! h
      exact low (rank_weaken (by omega) rj)
    have roof : a+bit (d+1)=F := by unfold a; ring
    have nF : ¬HasLeftRank (p+1) F := fun r => no (s.value ▸ r.fuse (j := 0) s.right s.valid)
    have high : hmax a≤d+1+(p-2) := by
      rcases price with h|⟨_,j2,re⟩
      · omega
      · exact (nF (roof ▸ re.right_anchor_all_ranks j2 ga (by simpa using an) (p+1))).elim
    let α := hmax a-(d+1)
    have hEq : hmax a=d+1+α := by unfold α; omega
    have cap := (finite_roof_cell_roof_rank ih a2 fa ga (by rw [roof]; exact ff.2.le)
      hEq (roof.symm ▸ nF) (roof.symm ▸ s.left)).2
    exact cap (roof.symm ▸ rank_weaken (by omega : α+2≤p) rF)
  exact (finite_rank_off_grid q3 ih p4 no qg qng sp an).2.1 rA

/-- The coarse split that can still use one exceptional height level. -/
structure ExceptionalFiniteRankSplit (q F G : ℚ) (m p : ℕ) : Prop where
  split : Split q F G
  grid : EnxLimit.Grid F m
  exact : ¬EnxLimit.Grid F (m-1)
  rank : HasLeftRank p F
  height : hmax F=m+p+1
  exception : RankExceptionReach p F
  mateGrid : EnxLimit.Grid G (m-1)
  mateSuccessor : IsSucc G

/-- Every split arm has the ordinary rank price, except for a coarse
exception paired with a still coarser successor. -/
theorem finite_rank_arm_price_or_coarse_exception {q F G : ℚ} {m p : ℕ}
    (ih : IH q) (q3 : 3<q) (m1 : 1≤m) (p4 : 4≤p) (no : ¬HasLeftRank (p+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) (s : Split q F G) :
    hmax F≤m+p ∨ ExceptionalFiniteRankSplit q F G m p := by
  by_cases gf : EnxLimit.Grid F (m+1)
  · by_cases priced : hmax F≤m+p
    · exact Or.inl priced
    have sg : EnxLimit.Grid (F+G) m := by
      convert gSub (reflection_double_grid qg) (gOne m) using 1
      linarith [s.value]
    have sn : ¬EnxLimit.Grid (F+G) (m-1) := by
      intro g
      have g0 : EnxLimit.Grid (0:ℚ) (m-1) := ⟨0,by norm_num⟩
      have v := gFuse g g0
      rw [add_zero,s.value,Nat.sub_add_cancel m1] at v
      exact qng v
    have gg : EnxLimit.Grid G (m+1) := by
      convert gSub (gUp sg (by omega : m≤m+1)) gf using 1
      ring
    have ngMate (ngF : ¬EnxLimit.Grid F m) : ¬EnxLimit.Grid G m := by
      intro g
      apply ngF
      convert gSub sg g using 1
      ring
    have rMate (rF : HasLeftRank p F) : IsSucc G := by
      by_contra! ns
      have lG : Limit G := ⟨s.right,by linarith [(reflection_rank_split_range s.swap).1],ns⟩
      exact no (s.value ▸ rF.fuse (Limit.hasLeftRank lG) s.valid)
    obtain ⟨j,e,jp,ek,g,ng,rj,_,price⟩ := split_child_finite_height ih q3 s gf no
    rcases price with h|⟨h,j2,re⟩
    · have ej : e=m ∧ j=p := by omega
      obtain ⟨rfl,rfl⟩ := ej
      exact (regular_exact_grid_arm_priced ih q3 p4 no qg qng s gf ng gg (ngMate ng) rj).elim
    by_cases em : e=m
    · subst e
      by_cases succG : IsSucc G
      · exact (exception_no_exact_successor_mate (by linarith) s no gf ng gg (ngMate ng) succG re j2).elim
      · have lG : Limit G := ⟨s.right,by linarith [(reflection_rank_split_range s.swap).1],succG⟩
        exact (re.no_limit_mate j2 gf (by simpa using ng) gg lG s (by linarith) no).elim
    have ej : e+1=m ∧ j=p := by omega
    have fg : EnxLimit.Grid F m := ej.1 ▸ g
    have fn : ¬EnxLimit.Grid F (m-1) := by
      rw [←ej.1,Nat.add_sub_cancel]
      exact ng
    have gm : EnxLimit.Grid G m := by
      convert gSub sg fg using 1
      ring
    have gc : EnxLimit.Grid G (m-1) := by
      have gd : m-1+1=m := Nat.sub_add_cancel m1
      by_contra! notCoarse
      have Fg := (reflection_grid_parity_right (gd.symm ▸ fg)).resolve_left fn
      have Gg := (reflection_grid_parity_right (gd.symm ▸ gm)).resolve_left notCoarse
      have ss := gSub (gAdd Fg Gg) (gPow (m-1) (m-1) le_rfl)
      apply sn
      have half : 2*bit (m-1+1)=bit (m-1) := by rw [Theorem6.bit_succ]; ring
      convert ss using 1
      linarith
    exact Or.inr ⟨s,fg,fn,ej.2 ▸ rj,by omega,ej.2 ▸ re,gc,rMate (ej.2 ▸ rj)⟩
  · exact Or.inl ((le_max_left _ _).trans (finite_rank_off_grid q3 ih p4 no qg qng s gf).1)

/-- A height bound valid at every exact finite rank and exponent. -/
theorem finite_rank_global_height_bound {q : ℚ} {m p : ℕ} (ih : IH q) (q3 : 3<q)
    (p4 : 4≤p) (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) : hmax q≤m+p+3 := by
  have arm {A U : ℚ} (s : Split q A U) : hmax A≤m+p+2 := by
    by_cases g : EnxLimit.Grid A (m+1)
    · obtain ⟨j,e,jp,ek,_,_,_,_,price⟩ := split_child_finite_height ih q3 s g no
      rcases price with h|⟨h,_,_⟩ <;> omega
    · exact (le_max_left _ _).trans ((finite_rank_off_grid q3 ih p4 no qg qng s g).1.trans (by omega))
  obtain ⟨a,b,s,_,h⟩ := tallest' rank.fusible (by linarith)
  have ha := arm s
  have hb := arm s.swap
  omega

/-- At a finite-rank first obstruction, the entire height discrepancy is
one extra level from a coarse exceptional arm paired with a successor. -/
theorem finite_rank_failure_requires_coarse_exception {q : ℚ} {m p : ℕ}
    (ih : IH q) (q3 : 3<q) (m1 : 1≤m) (p4 : 4≤p)
    (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q) (bad : ¬Good q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) :
    hmax q=m+p+2 ∧ hmax (T q)=m+p ∧
      InfiniteLeftRank (q+bit (m+1)) ∧
      q+bit (m+1)<Theorem6.edge (base q) (idx q+1) ∧
      ¬InfiniteLeftRank (T q+bit m) ∧
      ∃ F G, ExceptionalFiniteRankSplit q F G m p := by
  obtain ⟨r2,rq,rg,rng,rr,rnr⟩ := finite_rank_reference_geometry ih q3 rank no qg qng
  have rg' : EnxLimit.Grid (T q) (m-1+1) := (Nat.sub_add_cancel m1).symm ▸ rg
  have hr : m+p≤hmax (T q) := by
    rcases earlier_finite_rank_height_or_exception ih (T q) rr.fusible (by linarith) rq
      (m-1) rg' rng rr rnr with h|⟨h,_,_⟩ <;> omega
  have fail : hmax (T q)+1<hmax q := by
    by_contra! cap
    exact bad (good_of_upper rank.fusible (by linarith) ih cap)
  obtain ⟨F,G,sp,_,heq⟩ := tallest' rank.fusible (by linarith)
  have arm {A U : ℚ} (s : Split q A U) : hmax A≤m+p+1 := by
    rcases finite_rank_arm_price_or_coarse_exception ih q3 m1 p4 no qg qng s with h|exc
    · omega
    · rw [exc.height]
  have armF := arm sp
  have armG := arm sp.swap
  have hq : hmax q=m+p+2 := by omega
  have refh : hmax (T q)=m+p := by omega
  have runs {A U : ℚ} (s : ExceptionalFiniteRankSplit q A U m p) :
      InfiniteLeftRank (q+bit (m+1)) :=
    exceptional_split_parent_anchor s.split s.grid s.exact (gUp s.mateGrid (by omega))
      s.exception (by omega)
  obtain ⟨A,U,exc⟩ : ∃ A U, ExceptionalFiniteRankSplit q A U m p := by
    rcases finite_rank_arm_price_or_coarse_exception ih q3 m1 p4 no qg qng sp with hp|ex
    · rcases finite_rank_arm_price_or_coarse_exception ih q3 m1 p4 no qg qng sp.swap with hp'|ex
      · omega
      · exact ⟨G,F,ex⟩
    · exact ⟨F,G,ex⟩
  have nt : q+bit (m+1)≠Theorem6.edge (base q) (idx q+1) := by
    intro eq
    have extra := finite_rank_reference_height_at_upper_edge ih (by linarith : 2≤q) qg qng rank no eq
    omega
  have q2 : 2≤q := by linarith
  obtain ⟨fv,_,lo,hi⟩ := strict_canonical_edges q2 (finite_rank_not_bottom q2 no)
  have iv := Theorem6.iv_of_edges fv lo.le hi
  have refEq : T q=ref q (base q) (idx q) := T_eq iv
  have roo := strict_reference_roof fv lo hi (refEq ▸ rg)
  have below : T q+bit m<q+bit (m+1) := by rw [refEq]; exact roo.2.2.1
  have rroof : EnxLimit.Grid (T q+bit m) m := gAdd rg (gPow _ _ le_rfl)
  have qroof : EnxLimit.Grid (q+bit (m+1)) m := (reflection_grid_parity_right qg).resolve_left qng
  have rro := gStep rroof qroof below
  change T q+bit m+bit m≤q+bit (m+1) at rro
  have cap : T q+bit m≤q := by
    rw [Theorem6.bit_succ] at rro
    linarith [bit_pos m]
  have refFinite : ¬InfiniteLeftRank (T q+bit m) := by
    intro orn
    have eq := Nat.sub_add_cancel m1
    obtain ⟨hh,_,_⟩ := finite_rank_of_infinite_exact_right_anchor ih (T q) (by linarith)
      (m-1) rg' rng rr rnr (by rwa [eq]) (by rwa [eq])
    omega
  exact ⟨hq,refh,runs exc,lt_of_le_of_ne roo.1 nt,refFinite,A,U,exc⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_off_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_global_height_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_failure_requires_coarse_exception
