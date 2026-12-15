module

public import Fusible.ComplementaryDeficits

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- Earlier height surplus detects finite left rank on fine grids. -/
def EarlierFineRankCaps (P : ℚ) : Prop :=
  ∀ x : ℚ, 2≤x → x<P → IsFusible x → ∀ k i : ℕ,
    7≤k → i≤5 → EnxLimit.Grid x k → k+i<hmax x → HasLeftRank (i+1) x

/-- The local deficit and rank laws for cells of surplus at most three. -/
def FineRankCellLaw (P : ℚ) : Prop :=
  ∀ (X : ℚ) (d α : ℕ), 2≤X → IsFusible X → EnxLimit.Grid X d →
    X+bit d≤P → 8≤d → α≤3 → hmax X=d+α →
    (∀ x : ℚ, IsFusible x → X<x → x<X+bit d →
      ∃ m N : ℕ, d<m ∧ N%2=1 ∧
        X+bit d-x=(N:ℚ)/2^m ∧ pc N≤α+1 ∧ hmax x+pc N=m+α+1 ∧
        ¬HasLeftRank (α+1) x) ∧
      (IsFusible (X+bit d) → ¬HasLeftRank (α+2) (X+bit d))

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

private theorem odd_grid_exact {x : ℚ} {j l : ℕ} (odd : j%2=1)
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

private theorem earlier_grid_impossible {x : ℚ} {j d k : ℕ} (odd : j%2=1)
    (eq : x=(j:ℚ)/2^d) (klt : k<d) : ¬EnxLimit.Grid x k := by
  intro g
  have z : d=d-1+1 := by omega
  have ee : x=(j:ℚ)/2^((d-1)+1) := by rwa [← z]
  have nongrid : ¬EnxLimit.Grid x (d-1) := odd_grid_exact odd ee
  exact nongrid (gUp g (by omega))

private theorem reflected_rank_five_open_cell {q F G A B : ℚ} {m p : ℕ}
    (ih : IH q) (caps : EarlierFineRankCaps q) (body : FineRankCellLaw q)
    (q3 : 3<q) (m7 : 7≤m) (p4 : 4≤p) (p5 : p≤5) (no : ¬HasLeftRank (p+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) (s : Split q F G)
    (ga : EnxLimit.Grid A (m+1)) (gb : EnxLimit.Grid B (m+1)) (ac : EnxLimit.Grid A m)
    (al : A<F) (au : F<A+bit (m+1)) (bl : B<G) (bu : G<B+bit (m+1))
    (sum : F+G=A+B+bit (m+1)) :
    max (hmax F) (hmax G)≤m+p ∧ ¬HasLeftRank (p-1) F ∧ ¬HasLeftRank (p-1) G := by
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
    have r := caps A ac2 (al.trans fbox.2) fa m (p-1) m7 (by omega) ac (by omega)
    have goal : HasLeftRank ((p-1+1)+1) q := valued ▸ r.fuse rankU legal
    exact no (by simpa [show p-1+1=p by omega] using goal)
  have rankA := caps A ac2 (al.trans fbox.2) fa m α m7 (by omega) ac (by omega)
  have budget := reflected_floor_surplus_budget ih ⟨fa,fU,legal,valued⟩ (by linarith : 1≤B)
    fb gb hB rankA no
  change α+β+2≤p at budget
  have Aup : A+bit d≤q := by
    by_contra! bad
    have t := gStep qg (gAdd ga (gPow d d le_rfl)) bad
    change q+bit d≤A+bit d at t
    linarith
  obtain ⟨e,a,el,ao,da,wa,ha,na⟩ :=
    (body A d α ac2 fa ga Aup (by omega) (by omega) hAe).1 F s.left al au
  obtain ⟨f,b,fl,bo,db,wb,hb,nb⟩ :=
    (body B d β bc2 fb gb uhi.le (by omega) (by omega) hBe).1 G s.right bl bu
  have hgA : EnxLimit.Grid (A+bit d-F) e := ⟨a,by simpa using da⟩
  have hgB : EnxLimit.Grid (B+bit d-G) f := ⟨b,by simpa using db⟩
  have add : (A+bit d-F)+(B+bit d-G)=bit d := by linarith
  have ef : e=f := by
    rcases lt_trichotomy e f with lt|eq|gt
    · have gr : EnxLimit.Grid (B+bit d-G) e := by
        convert gSub (gPow d e el.le) hgA using 1
        linarith
      exact (earlier_grid_impossible bo db lt gr).elim
    · exact eq
    · have gr : EnxLimit.Grid (A+bit d-F) f := by
        convert gSub (gPow d f fl.le) hgB using 1
        linarith
      exact (earlier_grid_impossible ao da gt gr).elim
  subst f
  have share : (a:ℚ)/2^e+(b:ℚ)/2^e=bit d := by rw [← da,← db,add]
  have heights := complementary_reflected_height_bound el.le ao share budget wa wb ha hb
  refine ⟨by simpa [d,show m+1+p-1=m+p by omega] using heights,?_,?_⟩
  · exact fun high => na (rank_weaken (by omega) high)
  · exact fun high => nb (rank_weaken (by omega) high)

private theorem rank_five_off_grid {q F G : ℚ} {m p : ℕ} (q3 : 3<q) (ih : IH q)
    (caps : EarlierFineRankCaps q) (body : FineRankCellLaw q) (m7 : 7≤m)
    (p4 : 4≤p) (p5 : p≤5) (no : ¬HasLeftRank (p+1) q) (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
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
  · exact reflected_rank_five_open_cell ih caps body q3 m7 p4 p5 no qg qng s ga gb ac al au bl bu sum
  · have sg : EnxLimit.Grid (2*q-1) m := gSub (double_grid qg) (gOne m)
    have bc : EnxLimit.Grid B m := by
      convert gSub sg asc using 1
      linarith [s.value]
    have r := reflected_rank_five_open_cell ih caps body q3 m7 p4 p5 no qg qng s.swap gb ga bc bl bu al au (by linarith)
    exact ⟨by simpa only [max_comm] using r.1,r.2.2,r.2.1⟩

private theorem rank_five_split_bound {q F G : ℚ} {m p : ℕ} (q3 : 3<q) (ih : IH q)
    (caps : EarlierFineRankCaps q) (body : FineRankCellLaw q) (m7 : 7≤m)
    (p4 : 4≤p) (p5 : p≤5) (no : ¬HasLeftRank (p+1) q)
    (qg : EnxLimit.Grid q (m+1)) (qng : ¬ EnxLimit.Grid q m)
    (s : Split q F G) : hmax F≤m+p := by
  let d := m+1
  have ff := rank_split_range s
  have fg := rank_split_range s.swap
  by_cases gf : EnxLimit.Grid F d
  · by_contra! tall
    have rF : HasLeftRank p F := by
      rw [show p=(p-1)+1 by omega]
      exact caps F (by linarith) ff.2 s.left d (p-1) (by omega) (by omega) gf (by omega)
    have sg : EnxLimit.Grid (F+G) m := by
      convert gSub (double_grid qg) (gOne m) using 1
      linarith [s.value]
    have ngF : ¬ EnxLimit.Grid F m := by
      intro f
      have rF' := caps F (by linarith) ff.2 s.left m p m7 p5 f tall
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
        have r := caps a a2 (rank_split_range sp).2 fa (d+1) (p-2) (by omega) (by omega) ga over
        exact low (by simpa [show p-2+1=p-1 by omega] using r)
      let α := hmax a-(d+1)
      have hEq : hmax a=d+1+α := by unfold α; omega
      have roof : a+bit (d+1)=F := by unfold a; ring
      have cap := (body a (d+1) α a2 fa ga (by rw [roof]; exact ff.2.le)
        (by omega) (by omega) hEq).2 (roof.symm ▸ s.left)
      exact cap (roof.symm ▸ rank_weaken (by omega : α+2≤p) rF)
    exact (rank_five_off_grid q3 ih caps body m7 p4 p5 no qg qng sp an).2.1 rA
  · exact (le_max_left _ _).trans (rank_five_off_grid q3 ih caps body m7 p4 p5 no qg qng s gf).1

/-- Reflection reduces exact ranks four and five to earlier height
caps and the local cell law. The half-grid shift handles the on-grid
splits without a separate split census. -/
theorem rank_four_five_height_upper {q : ℚ} {m p : ℕ}
    (fq : IsFusible q) (ih : IH q) (caps : EarlierFineRankCaps q)
    (body : FineRankCellLaw q) (q3 : 3<q) (m7 : 7≤m) (p4 : 4≤p) (p5 : p≤5)
    (no : ¬HasLeftRank (p+1) q) (qg : EnxLimit.Grid q (m+1)) (qng : ¬EnxLimit.Grid q m) :
    hmax q≤m+1+p := by
  obtain ⟨F,G,s,_,h⟩ := tallest' fq (by linarith)
  have a := rank_five_split_bound q3 ih caps body m7 p4 p5 no qg qng s
  have b := rank_five_split_bound q3 ih caps body m7 p4 p5 no qg qng s.swap
  omega

/-- A finite-rank first failure has a reduced denominator exponent at
least twelve, by the proved coarse-grid saturation. -/
theorem finite_rank_failure_exact_fine_grid {q : ℚ} {j : ℕ} (fq : IsFusible q)
    (bad : ¬Good q) (no : ¬HasLeftRank j q) :
    ∃ m, 11≤m ∧ EnxLimit.Grid q (m+1) ∧ ¬EnxLimit.Grid q m := by
  classical
  have ex : ∃ k, EnxLimit.Grid q k := ⟨hmax q,Splits.gridF fq le_rfl⟩
  let k := Nat.find ex
  have g : EnxLimit.Grid q k := Nat.find_spec ex
  have lower : 11<k := by
    by_contra! high
    exact finite_rank_failure_not_on_eleven_grid fq bad no (gUp g high)
  refine ⟨k-1,by omega,by simpa only [show k-1+1=k by omega] using g,?_⟩
  apply Nat.find_min ex
  change k-1<k
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_four_five_height_upper
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_failure_exact_fine_grid
