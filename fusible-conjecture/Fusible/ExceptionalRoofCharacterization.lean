module

public import Fusible.InfiniteRankGridRoof
public import Fusible.RankExceptionAnchor

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

theorem strict_reference_roof {v x : ℚ} {n d : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (rg : EnxLimit.Grid (ref x v n) d) :
    x+bit (d+1)≤Theorem6.edge v (n+1) ∧
    ref (x+bit (d+1)) v n=ref x v n+bit d ∧
    ref x v n+bit d<x+bit (d+1) ∧
    (x+bit (d+1)=Theorem6.edge v (n+1) → ref x v n+bit d=v+1) := by
  let r := ref x v n
  let M := hmax v+1+n
  let c := sj v (n+1)
  let z := x+bit (d+1)
  change z≤_ ∧ ref z v n=r+bit d ∧ r+bit d<z ∧ (z=_ → r+bit d=v+1)
  have geo := interior_deficit_geometry lo hi
  change 0<v+1-r ∧ v+1-r<bit M ∧ S v+1-x=(bit M+(v+1-r))/2 at geo
  have mc : M<d := by
    by_contra! bad
    have gv : EnxLimit.Grid (v+1) M := gAdd (gridF fv (by dsimp [M]; omega)) (gOne _)
    have step := gStep (gUp rg bad) gv (by linarith [geo.1] : r<v+1)
    change r+bit M≤v+1 at step
    linarith [geo.2.1]
  have vgrid : EnxLimit.Grid (v+1) d := gAdd (gridF fv (by dsimp [M] at mc; omega)) (gOne _)
  have rs : r+bit d≤v+1 := gStep rg vgrid (by linarith [geo.1] : r<v+1)
  have cr : c=v+2*gapOf v-bit M := by
    dsimp only [c,M]
    rw [Theorem6.sj_bit,show hmax v+(n+1)=hmax v+1+n by omega]
  have eq := (Theorem6.window_fusion lo.le hi).2
  change (c+r+1)/2=x at eq
  have zdef : z=(c+(r+bit d)+1)/2 := by dsimp only [z]; rw [bit_succ d]; linarith
  have small := Theorem6.bit_le (by dsimp [M]; omega : hmax v+1≤M)
  change bit M≤gapOf v at small
  have edgeRight : Theorem6.edge v (n+1)=(c+(v+1)+1)/2 := by
    rw [Theorem6.edge_eq,show hmax v+1+(n+1)=M+1 by dsimp [M]; omega,bit_succ M]
    unfold Theorem6.Z
    change v+2*gapOf v+1-gapOf v-bit M/2=(c+(v+1)+1)/2
    linarith
  refine ⟨by linarith,?_,by linarith [gapOf_pos v],fun e => by linarith⟩
  change ref (x+bit (d+1)) v n=ref x v n+bit d
  unfold ref partner
  rw [bit_succ]
  ring

private theorem one_deficit_height {x : ℚ} {d i : ℕ}
    (no : ¬HasLeftRank (i+1) x)
    (rank : HasLeftRank i x) (two : x+bit (d+1)=2) :
    hmax x=d+1+i+1 ∧ 2≤i ∧ RankExceptionReach i x := by
  have word : Theorem6.Digits [d+1] := ⟨by simp [Theorem6.Ordered],by simp⟩
  have eq : Theorem6.Point 1 [d+1]=x := by
    change (1:ℚ)+1-(bit (d+1)+0)=x
    linarith
  have data := exact_digit_rank word (eq.symm ▸ rank.fusible) (eq.symm ▸ rank) (eq.symm ▸ no)
  have ii : i=d+2 := by simp at data; omega
  have hh := (Theorem6.level_one_height word).2.2 (eq.symm ▸ rank.fusible)
  rw [eq] at hh
  have seed : x=2-bit (i-1) := by rw [show i-1=d+1 by omega]; linarith
  simp [Theorem6.endBit] at hh
  exact ⟨by omega,by omega,seed.symm ▸ RankExceptionReach.seed⟩

/-- Within the induction range an infinite-rank exact right neighbor
characterizes the extra height of a finite-rank point. -/
theorem finite_rank_of_infinite_exact_right_anchor {P : ℚ} (ih : IH P) {i : ℕ} :
    ∀ x : ℚ, 15/8≤x → ∀ d, EnxLimit.Grid x (d+1) → ¬EnxLimit.Grid x d →
      HasLeftRank i x → ¬HasLeftRank (i+1) x →
      x+bit (d+1)≤P → InfiniteLeftRank (x+bit (d+1)) →
      hmax x=d+1+i+1 ∧ 2≤i ∧ RankExceptionReach i x := by
  suffices key : ∀ s : {z : ℚ // IsFusible z}, 15/8≤s.val → ∀ d,
      EnxLimit.Grid s.val (d+1) → ¬EnxLimit.Grid s.val d → HasLeftRank i s.val →
      ¬HasLeftRank (i+1) s.val → s.val+bit (d+1)≤P →
      InfiniteLeftRank (s.val+bit (d+1)) →
      hmax s.val=d+1+i+1 ∧ 2≤i ∧ RankExceptionReach i s.val from
    fun x xlo d g ng rank no => key ⟨x,rank.fusible⟩ xlo d g ng rank no
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro xlo d g ng rank no top om
    let x := s.val
    let z := x+bit (d+1)
    change z≤P at top
    change InfiniteLeftRank z at om
    by_cases x2 : x<2
    · have gz : EnxLimit.Grid (2:ℚ) (d+1) := by
        simpa only [one_add_one_eq_two] using gAdd (gOne (d+1)) (gOne (d+1))
      have upper : z≤2 := gStep g gz x2
      exact one_deficit_height no rank (upper.antisymm (infinite_left_rank_ge_two om))
    have xp : x<P := lt_of_lt_of_le (by dsimp only [z]; linarith [bit_pos (d+1)]) top
    have x2 := le_of_not_gt x2
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2 (finite_rank_not_bottom x2 no)
    let v := base x
    let n := idx x
    let r := ref x v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have gd := ih x s.property xp _ _ _ iv
    change IsFusible r ∧ hmax x=hmax r+1 at gd
    have rr : HasLeftRank i r := rank_push_reference fv ih i lo hi xp.le rank
    have nr : ¬HasLeftRank (i+1) r := fun h => no (rank_pull_reference fv (i+1) lo hi h)
    have lt : r<x := (Theorem6.Interior.step fv (by linarith) lo hi).descends
    have least : LeastGrid x (d+1) := ⟨g,fun j hj gj => ng (gUp gj (by omega))⟩
    have gr : LeastGrid r d := by
      have t := (interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) least).2
      simpa only [T_eq iv,Nat.add_sub_cancel] using t
    obtain ⟨dp,rlo⟩ := ref_scale_and_lower fv v1 lo hi gr.1
    have gr' : EnxLimit.Grid r (d-1+1) := by simpa only [Nat.sub_add_cancel dp] using gr.1
    have nr' : ¬EnxLimit.Grid r (d-1) := gr.2 _ (by omega)
    obtain ⟨upper,eq,behind,edge⟩ := strict_reference_roof fv lo hi gr.1
    have orr : InfiniteLeftRank (r+bit d) := by
      rcases upper.eq_or_lt with atTop|inside
      · rw [edge atTop]
        exact add_one_every_left_rank fv v1
      · intro j
        rw [←eq]
        have below : Theorem6.edge v n<z := lo.trans (by dsimp only [z]; linarith [bit_pos (d+1)])
        exact rank_push_reference fv ih j below inside top (om j)
    obtain ⟨height,i2,path⟩ := rec ⟨r,gd.1⟩ lt rlo (d-1) gr' nr' rr nr
      (by rw [Nat.sub_add_cancel dp]; exact behind.le.trans top)
      (by rw [Nat.sub_add_cancel dp]; exact orr)
    exact ⟨by rw [gd.2,height]; omega,i2,.image path ⟨v,n,fv,v1,lo,hi,rfl⟩⟩

/-- At the upper edge of its chart, a finite-rank comparison point
already has an infinite-rank reference anchor below the point. -/
theorem finite_rank_reference_height_at_upper_edge {q : ℚ} {d p : ℕ}
    (ih : IH q) (q2 : 2≤q) (qg : EnxLimit.Grid q (d+1)) (qng : ¬EnxLimit.Grid q d)
    (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q)
    (atTop : q+bit (d+1)=Theorem6.edge (base q) (idx q+1)) :
    hmax (T q)=d+p+1 := by
  obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges q2 (finite_rank_not_bottom q2 no)
  let v := base q
  let n := idx q
  let r := ref q v n
  have iv := Theorem6.iv_of_edges fv lo.le hi
  have least : LeastGrid q (d+1) := ⟨qg,fun j hj gj => qng (gUp gj (by omega))⟩
  have gr : LeastGrid r d := by
    have t := (interior_grid_step q2 (finite_rank_not_canonical_bottom q2 no) least).2
    simpa only [T_eq iv,Nat.add_sub_cancel] using t
  obtain ⟨dp,rlo⟩ := ref_scale_and_lower fv v1 lo hi gr.1
  have gr' : EnxLimit.Grid r (d-1+1) := by simpa only [Nat.sub_add_cancel dp] using gr.1
  have nr' : ¬EnxLimit.Grid r (d-1) := gr.2 _ (by omega)
  have rr : HasLeftRank p r := rank_push_reference fv ih p lo hi le_rfl rank
  have nr : ¬HasLeftRank (p+1) r := fun h => no (rank_pull_reference fv (p+1) lo hi h)
  obtain ⟨_,_,_,roof⟩ := strict_reference_roof fv lo hi gr.1
  have edge : r+bit d=v+1 := roof atTop
  have top : r+bit d≤q := by
    have e := Theorem6.edge_eq v n
    have hs : bit (hmax v+1+n)≤gapOf v := Theorem6.bit_le (by omega : hmax v+1≤hmax v+1+n)
    change Theorem6.edge v n=Theorem6.Z v+1-gapOf v-bit (hmax v+1+n) at e
    unfold Theorem6.Z at e
    linarith
  have om : InfiniteLeftRank (r+bit d) := by rw [edge]; exact add_one_every_left_rank fv v1
  obtain ⟨h,_,_⟩ := finite_rank_of_infinite_exact_right_anchor ih r rlo (d-1) gr' nr' rr nr
    (by rw [Nat.sub_add_cancel dp]; exact top) (by rw [Nat.sub_add_cancel dp]; exact om)
  rw [T_eq iv]
  change hmax r=d+p+1
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_of_infinite_exact_right_anchor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_reference_height_at_upper_edge
