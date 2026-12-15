module

public import Fusible.RankFiveAssembly
public import Fusible.CellRankWeights
public import Fusible.RankFiveReference

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- Earlier height surplus detects finite left rank on fine grids. -/
def EarlierFineRankCapsThrough (P : ℚ) (threshold through : ℕ) : Prop :=
  ∀ x : ℚ, 2≤x → x<P → IsFusible x → ∀ k i : ℕ,
    threshold≤k → i≤through → EnxLimit.Grid x k → k+i<hmax x → HasLeftRank (i+1) x

theorem reflection_double_grid {x : ℚ} {k : ℕ} (gx : EnxLimit.Grid x (k+1)) :
    EnxLimit.Grid (2*x) k := by
  obtain ⟨i,eq⟩ := gx
  exact ⟨i,by rw [eq,pow_succ]; ring⟩

theorem reflection_grid_parity_right {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x (k+1)) :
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

theorem reflection_open_cell_floor {x : ℚ} {d : ℕ} (ng : ¬ EnxLimit.Grid x d) :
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

theorem reflection_rank_split_range {q F G : ℚ} (s : Split q F G) : q-1<F ∧ F<q := by
  have leg := abs_lt.mp s.valid
  constructor <;> linarith [s.value]

theorem reflection_floor_at_least_two {d : ℕ} {A F : ℚ} (gA : EnxLimit.Grid A d)
    (F2 : 2<F) (hi : F<A+bit d) : 2≤A := by
  by_contra! small
  have grid : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
  have step := gStep gA grid small
  change A+bit d≤2 at step
  linarith

theorem reflection_floor_hmax {A F : ℚ} {d : ℕ} (fa : IsFusible A) (f : IsFusible F)
    (lo : A<F) (hi : F<A+bit d) : d≤hmax A := by
  by_contra! bad
  have gap : bit d≤gapOf A := Theorem6.bit_le (by omega : hmax A+1≤d)
  exact (succ_eq fa).2 F f ⟨lo,by change F<A+gapOf A; linarith⟩

theorem reflection_odd_grid_exact {x : ℚ} {j l : ℕ} (odd : j%2=1)
    (eq : x=(j:ℚ)/2^(l+1)) : ¬EnxLimit.Grid x l := by
  rintro ⟨i,hi⟩
  rw [eq,pow_succ] at hi
  have e : (j:ℚ)=2*i := by
    have p : (2:ℚ)^l ≠ 0 := by positivity
    field_simp at hi
    linarith
  have h : (j:ℤ)=2*i := by exact_mod_cast e
  have parity : (j:ℤ)%2=1 := by exact_mod_cast odd
  omega

theorem reflection_earlier_grid_impossible {x : ℚ} {j d k : ℕ} (odd : j%2=1)
    (eq : x=(j:ℚ)/2^d) (klt : k<d) : ¬EnxLimit.Grid x k := by
  intro g
  have z : d=d-1+1 := by omega
  have ee : x=(j:ℚ)/2^((d-1)+1) := by rwa [← z]
  have nongrid : ¬EnxLimit.Grid x (d-1) := reflection_odd_grid_exact odd ee
  exact nongrid (gUp g (by omega))

private theorem reflected_fine_rank_open_cell {q F G A B : ℚ} {threshold m p : ℕ}
    (ih : IH q) (caps : EarlierFineRankCapsThrough q threshold p) (body : CellRankHeightProfileThrough q threshold (p-2))
    (q3 : 3<q) (fine : threshold≤m) (p4 : 4≤p) (no : ¬HasLeftRank (p+1) q)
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
  have A_cap : α≤p-2 := by
    by_contra! over
    have r := caps A ac2 (al.trans fbox.2) fa m (p-1) fine (by omega) ac (by omega)
    have goal : HasLeftRank ((p-1+1)+1) q := valued ▸ r.fuse rankU legal
    exact no (by simpa [show p-1+1=p by omega] using goal)
  have rankA := caps A ac2 (al.trans fbox.2) fa m α fine (by omega) ac (by omega)
  have budget := reflected_floor_surplus_budget ih ⟨fa,fU,legal,valued⟩ (by linarith : 1≤B)
    fb gb hB rankA no
  change α+β+2≤p at budget
  have Aup : A+bit d≤q := by
    by_contra! bad
    have t := gStep qg (gAdd ga (gPow d d le_rfl)) bad
    change q+bit d≤A+bit d at t
    linarith
  obtain ⟨e,a,el,ao,_,da,wa,ha,na⟩ :=
    cell_operand_of_rank_profile body (by omega : α≤p-2) (by omega : threshold≤d)
      ac2 fa ga Aup hAe s.left al au
  obtain ⟨f,b,fl,bo,_,db,wb,hb,nb⟩ :=
    cell_operand_of_rank_profile body (by omega : β≤p-2) (by omega : threshold≤d)
      bc2 fb gb uhi.le hBe s.right bl bu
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

private theorem fine_rank_off_grid {q F G : ℚ} {threshold m p : ℕ} (q3 : 3<q) (ih : IH q)
    (caps : EarlierFineRankCapsThrough q threshold p) (body : CellRankHeightProfileThrough q threshold (p-2)) (fine : threshold≤m)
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
  · exact reflected_fine_rank_open_cell ih caps body q3 fine p4 no qg qng s ga gb ac al au bl bu sum
  · have sg : EnxLimit.Grid (2*q-1) m := gSub (reflection_double_grid qg) (gOne m)
    have bc : EnxLimit.Grid B m := by
      convert gSub sg asc using 1
      linarith [s.value]
    have r := reflected_fine_rank_open_cell ih caps body q3 fine p4 no qg qng s.swap gb ga bc bl bu al au (by linarith)
    exact ⟨by simpa only [max_comm] using r.1,r.2.2,r.2.1⟩

private theorem fine_rank_split_bound {q F G : ℚ} {threshold m p : ℕ} (q3 : 3<q) (ih : IH q)
    (caps : EarlierFineRankCapsThrough q threshold p) (body : CellRankHeightProfileThrough q threshold (p-2)) (fine : threshold≤m)
    (p4 : 4≤p) (no : ¬HasLeftRank (p+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
    (s : Split q F G) : hmax F≤m+p := by
  let d := m+1
  have ff := reflection_rank_split_range s
  have fg := reflection_rank_split_range s.swap
  by_cases gf : EnxLimit.Grid F d
  · by_contra! tall
    have rF : HasLeftRank p F := by
      rw [show p=(p-1)+1 by omega]
      exact caps F (by linarith) ff.2 s.left d (p-1) (by omega) (by omega) gf (by omega)
    have sg : EnxLimit.Grid (F+G) m := by
      convert gSub (reflection_double_grid qg) (gOne m) using 1
      linarith [s.value]
    have ngF : ¬ EnxLimit.Grid F m := by
      intro f
      have rF' := caps F (by linarith) ff.2 s.left m p fine le_rfl f tall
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
      have high : hmax a≤d+1+(p-2) := by
        by_contra! over
        have r := caps a a2 (reflection_rank_split_range sp).2 fa (d+1) (p-2) (by omega) (by omega) ga over
        exact low (by simpa [show p-2+1=p-1 by omega] using r)
      let α := hmax a-(d+1)
      have hEq : hmax a=d+1+α := by unfold α; omega
      have roof : a+bit (d+1)=F := by unfold a; ring
      have cap := (cell_roof_rank_of_rank_profile body (by omega : α≤p-2)
        (by omega : threshold≤d+1) a2 fa ga (by rw [roof]; exact ff.2.le) hEq
        (roof.symm ▸ s.left)).2
      exact cap (roof.symm ▸ rank_weaken (by omega : α+2≤p) rF)
    exact (fine_rank_off_grid q3 ih caps body fine p4 no qg qng sp an).2.1 rA
  · exact (le_max_left _ _).trans (fine_rank_off_grid q3 ih caps body fine p4 no qg qng s gf).1

/-- A rank bound and the fine-grid height profile bound every split,
including grid splits after a half-step shift. -/
theorem fine_rank_height_upper {q : ℚ} {threshold m p : ℕ}
    (fq : IsFusible q) (ih : IH q) (caps : EarlierFineRankCapsThrough q threshold p)
    (body : CellRankHeightProfileThrough q threshold (p-2)) (q3 : 3<q) (fine : threshold≤m) (p4 : 4≤p)
    (no : ¬HasLeftRank (p+1) q) (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) :
    hmax q≤m+1+p := by
  obtain ⟨F,G,s,_,h⟩ := tallest' fq (by linarith)
  have a := fine_rank_split_bound q3 ih caps body fine p4 no qg qng s
  have b := fine_rank_split_bound q3 ih caps body fine p4 no qg qng s.swap
  omega

/-- At a finite-rank parent above three, the canonical reference retains
the rank and has a denominator exponent one smaller. -/
theorem finite_rank_reference_geometry {q : ℚ} {m p : ℕ} (ih : IH q) (q3 : 3<q)
    (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q)
    (grid : EnxLimit.Grid q (m+1)) (ng : ¬EnxLimit.Grid q m) :
    2≤T q ∧ T q<q ∧ EnxLimit.Grid (T q) m ∧ ¬EnxLimit.Grid (T q) (m-1) ∧
      HasLeftRank p (T q) ∧ ¬HasLeftRank (p+1) (T q) := by
  have q2 : 2≤q := by linarith
  obtain ⟨fv,_,lo,hi⟩ := strict_canonical_edges q2 (finite_rank_not_bottom q2 no)
  have iv := Theorem6.iv_of_edges fv lo.le hi
  let r := ref q (base q) (idx q)
  have rankR : HasLeftRank p r := rank_push_reference fv ih p lo hi le_rfl rank
  have noR : ¬HasLeftRank (p+1) r := fun h => no (rank_pull_reference fv (p+1) lo hi h)
  have rlt : r<q := (Theorem6.Interior.step fv (by linarith) lo hi).descends
  have least : LeastGrid q (m+1) := ⟨grid,fun _ lt gg => ng (gUp gg (by omega))⟩
  have rg := (interior_grid_step q2 (finite_rank_not_canonical_bottom q2 no) least).2
  have gr : LeastGrid r m := by simpa only [T_eq iv,Nat.add_sub_cancel] using rg
  obtain ⟨mp,_⟩ := ref_scale_and_lower fv (by
    exact (strict_canonical_edges q2 (finite_rank_not_bottom q2 no)).2.1) lo hi gr.1
  have win := Theorem6.window_fusion lo.le hi
  have r2 : 2≤r := by linarith [(abs_lt.mp win.1).2,win.2]
  rw [T_eq iv]
  exact ⟨r2,rlt,gr.1,gr.2 _ (by omega),rankR,noR⟩

/-- The earlier height formula beyond a fixed threshold suffices for any
finite-rank parent whose reference exponent also exceeds that threshold. -/
theorem good_of_exact_left_rank_on_fine_grid {q : ℚ} {threshold m p : ℕ}
    (ih : IH q) (q3 : 3<q) (p4 : 4≤p) (fine : threshold+1≤m)
    (caps : EarlierFineRankCapsThrough q (threshold+1) p)
    (profile : CellRankHeightProfileThrough q threshold p)
    (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q)
    (grid : EnxLimit.Grid q (m+1)) (ng : ¬EnxLimit.Grid q m) : Good q := by
  have body : CellRankHeightProfileThrough q (threshold+1) (p-2) := by
    intro x k i x2 xq fine iBound g n r nr
    exact profile x2 xq (by omega) (by omega) g n r nr
  obtain ⟨r2,rq,rg,rng,rr,rnr⟩ := finite_rank_reference_geometry ih q3 rank no grid ng
  have height := profile r2 rq (by omega : threshold<m) (le_rfl : p≤p) rg rng rr rnr
  have up := fine_rank_height_upper rank.fusible ih caps body q3 fine p4 no grid ng
  exact good_of_upper rank.fusible (by linarith) ih (by omega)

/-- An exact-rank candidate on a bounded denominator grid has a bounded
nonnegative numerator. -/
theorem finite_rank_grid_numerator_bound {q : ℚ} {m n : ℕ}
    (grid : EnxLimit.Grid q (m+1)) (q2 : 2≤q) (no : ¬HasLeftRank n q) :
    ∃ j : ℕ, j<(m+2)*2^m ∧ q=(j:ℚ)/2^(m+1) := by
  obtain ⟨i,eq⟩ := grid
  have bound := finite_left_rank_coarse_bound ⟨i,eq⟩ q2 no
  have xp : (0:ℚ)<2^(m+1) := by positivity
  have ep : q*2^(m+1)=(i:ℚ) := (eq_div_iff xp.ne').mp eq
  have ip : 0≤i := by
    exact_mod_cast (show (0:ℚ)≤(i:ℚ) from ep ▸ mul_nonneg (by linarith) xp.le)
  have j : ((i.toNat:ℕ):ℤ)=i := Int.toNat_of_nonneg ip
  have jj : (i.toNat:ℚ)=(i:ℚ) := by exact_mod_cast j
  refine ⟨i.toNat,?_,?_⟩
  · have small := mul_lt_mul_of_pos_right bound xp
    rw [ep,pow_succ] at small
    have final : (i.toNat:ℚ) < ((m:ℚ)+2)*2^m := by rw [jj]; nlinarith only [small]
    exact_mod_cast final
  · rwa [jj]

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.fine_rank_height_upper
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_left_rank_on_fine_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_grid_numerator_bound
