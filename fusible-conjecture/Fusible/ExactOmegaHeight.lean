module

public import Fusible.InfiniteLeftRank
public import Fusible.AllFiniteRankProfile
public import Fusible.FiniteRoofCells
public import Fusible.FineRankReflection

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos Digits Ordered Point value)
noncomputable section
set_option maxHeartbeats 1200000

/-- The point has every finite left rank and is isolated from the left in
that class. -/
def ExactOmega (x : ℚ) : Prop := InfiniteLeftRank x ∧ ¬InfiniteLeftAccumulation x

/-- Exact left rank omega occurs above every rational cut. -/
theorem exact_omega_unbounded (cut : ℚ) : ∃ q>cut, ExactOmega q := by
  classical
  suffices descend : ∀ x : {t : ℚ // IsFusible t}, cut<x.val → InfiniteLeftRank x.val →
      ∃ q>cut, ExactOmega q by
    obtain ⟨n,hn⟩ := exists_nat_gt (max cut 1)
    have big := (le_max_left cut 1).trans_lt hn
    have n1 := (le_max_right cut 1).trans_lt hn
    have fn := Theorem6.integer_fusible n
    exact descend ⟨(n:ℚ)+1,add_one fn⟩ (by linarith) (add_one_every_left_rank fn n1.le)
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro cx rx
    by_cases near : ∃ a, cut<a ∧ a<x.val ∧ InfiniteLeftRank a
    · obtain ⟨a,ca,ax,ra⟩ := near
      exact rec ⟨a,ra 0⟩ ax ca ra
    · exact ⟨x.val,cx,rx,fun acc => near (acc.2 cut cx)⟩

theorem translate_accumulates {v : ℚ} (fv : IsFusible v) (v1 : 1<v) :
    InfiniteLeftAccumulation (v+1) := by
  by_cases s : IsSucc v
  · obtain ⟨a,fa,e⟩ := s
    have a1 : 1≤a := by
      have lim : Limit (1:ℚ) := by simpa using Theorem6.add_one_limit IsFusible.zero
      exact Theorem6.limit_le_pred lim fa (by linarith)
    have fl : Limit (Z a) := (SE1.runlim_ns fa)
    have g : gapOf a≤1/2 := Splits.inv_pow_le_half (by omega)
    have leg : |Z a-(a+1)|<1 := by
      rw [abs_lt]
      unfold Z
      constructor <;> linarith [gapOf_pos a]
    have sp : Split (v+1) (Z a) (a+1) := ⟨fl.1,add_one fa,leg,by unfold Z; linarith⟩
    exact infinite_left_accumulation_of_split sp fl (add_one_every_left_rank fa a1)
  · exact add_one_infinite_left_accumulation ⟨fv,by linarith,s⟩ v1

private theorem every_bottom_over_one_accumulates {v : ℚ} (fv : IsFusible v) (v1 : 1<v) (n : ℕ) :
    InfiniteLeftAccumulation (Theorem6.edge v n) := by
  rcases Nat.eq_zero_or_pos n with rfl|np
  · rw [Theorem6.edge_zero]
    exact translate_accumulates fv v1
  have g : gapOf v≤1/2 := Splits.inv_pow_le_half (by omega)
  have e : bit (hmax v+n)=2*bit (hmax v+1+n) := by
    rw [show hmax v+1+n=(hmax v+n)+1 by omega,Theorem6.bit_succ]
    ring
  have val : ((v+1)+Splits.sj v n+1)/2=Theorem6.edge v n := by
    rw [Theorem6.edge_eq,Theorem6.sj_bit,e]
    unfold Theorem6.Z gapOf bit
    ring
  have leg : |(v+1)-Splits.sj v n|<1 := by
    rw [Theorem6.sj_bit,abs_lt]
    unfold Theorem6.Z
    have cap : bit (hmax v+n)<2*gapOf v := (Theorem6.bit_lt (by omega)).trans_eq (Splits.two_gap v).symm
    constructor <;> linarith [bit_pos (hmax v+n)]
  exact (translate_accumulates fv v1).fuse ⟨add_one fv,(Splits.sj_fus fv n).1,leg,val⟩

theorem edge_one_value (n : ℕ) : Theorem6.edge 1 n=17/8-bit (3+n) := by
  rw [Theorem6.edge_eq,R2.hmax_one_eq]
  unfold Theorem6.Z
  norm_num [R2.gapOf_one,bit]

theorem edge_one_grid (n : ℕ) (np : 0<n) : LeastGrid (Theorem6.edge 1 n) (3+n) := by
  have g3 : EnxLimit.Grid (17/8:ℚ) 3 := ⟨17,by norm_num⟩
  rw [edge_one_value]
  refine ⟨gSub (gUp g3 (by omega)) (gPow _ _ le_rfl),?_⟩
  intro j jn gj
  have hh := gSub (gUp g3 (show 3≤3+n-1 by omega)) (gUp gj (show j≤3+n-1 by omega))
  have gg : EnxLimit.Grid (bit (3+n)) (3+n-1) := by convert hh using 1; ring
  exact Splits.not_grid_half (3+n-1) (by simpa only [show 3+n-1+1=3+n by omega,bit] using gg)

private theorem singleton_height (k : ℕ) (kp : 0<k) :
    IsFusible (2-bit k) ∧ hmax (2-bit k)=2*k+2 := by
  have w : Digits [k] := ⟨by simp [Ordered],by simpa using kp⟩
  have eq : Point 1 [k]=2-bit k := by norm_num [Point,value]
  have f : IsFusible (Point 1 [k]) := (Theorem6.level_one_height w).1.mpr (by simp)
  have h := (Theorem6.level_one_height w).2.2 f
  exact ⟨eq ▸ f,by simpa [eq,Theorem6.endBit] using h⟩

private theorem finite_exact_rank {x : ℚ} (fx : IsFusible x) (notInf : ¬InfiniteLeftRank x) :
    ∃ p, HasLeftRank p x ∧ ¬HasLeftRank (p+1) x := by
  classical
  have ex : ∃ p, ¬HasLeftRank (p+1) x := by
    obtain ⟨k,h⟩ := not_forall.mp notInf
    cases k with
    | zero => exact (h fx).elim
    | succ p => exact ⟨p,h⟩
  let p := Nat.find ex
  refine ⟨p,?_,Nat.find_spec ex⟩
  by_cases z : p=0
  · rw [z]
    exact fx
  · have h := Nat.find_min ex (show p-1<p by omega)
    simpa only [Nat.sub_add_cancel (show 1≤p by omega),not_not] using h

private theorem singleton_rank (k : ℕ) (kp : 0<k) :
    HasLeftRank (k+1) (2-bit k) ∧ ¬HasLeftRank (k+2) (2-bit k) := by
  have f := (singleton_height k kp).1
  have small : 2-bit k<2 := by linarith [bit_pos k]
  obtain ⟨p,h,no⟩ := finite_exact_rank f (fun inf => (not_le_of_gt small) (infinite_left_rank_ge_two inf))
  have eq : Point 1 [k]=2-bit k := by norm_num [Point,value]
  have w : Digits [k] := ⟨by simp [Ordered],by simpa using kp⟩
  have rank := exact_digit_rank w (eq.symm ▸ f) (eq.symm ▸ h) (eq.symm ▸ no)
  have ep : p=k+1 := by simp only [List.length_cons,List.length_nil] at rank; omega
  subst p
  exact ⟨h,no⟩

theorem exact_omega_reference {P v x : ℚ} {n : ℕ} (ih : IH P) (fv : IsFusible v) (v1 : 1≤v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1)) (xP : x≤P)
    (rx : ExactOmega x) : ExactOmega (ref x v n) ∧ 2<ref x v n := by
  have ra : InfiniteLeftRank (ref x v n) := fun i => rank_push_reference fv ih i lo hi xP (rx.1 i)
  have h2 := infinite_left_rank_ge_two ra
  have gt : 2<ref x v n := by
    rcases h2.eq_or_lt with e|gt
    · have g0 : EnxLimit.Grid (ref x v n) 0 := e ▸ ⟨2,by norm_num⟩
      have := (ref_scale_and_lower fv v1 lo hi g0).1
      omega
    · exact gt
  refine ⟨⟨ra,?_⟩,gt⟩
  intro pr
  apply rx.2
  refine ⟨rx.1 0,?_⟩
  intro t tx
  let t0 := max t (Theorem6.edge v n)
  have l : t0<x := max_lt tx lo
  have aff (a : ℚ) : ref a v n=ref x v n+2*(a-x) := by unfold ref partner; ring
  obtain ⟨y,yl,yu,ry⟩ := pr.2 (ref t0 v n) (by rw [aff]; linarith)
  let w := x+(y-ref x v n)/2
  have eq : ref w v n=y := by rw [aff]; unfold w; ring
  have wt : t0<w := by rw [aff] at yl; unfold w; linarith
  have wx : w<x := by unfold w; linarith
  have wl := (le_max_right t (Theorem6.edge v n)).trans_lt wt
  exact ⟨w,(le_max_left t (Theorem6.edge v n)).trans_lt wt,wx,
    fun i => rank_pull_reference fv i wl (wx.trans hi) (eq.symm ▸ ry i)⟩

theorem strict_left_tick {v x : ℚ} {n d m : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1)) (gx : EnxLimit.Grid x (d+1))
    (gr : EnxLimit.Grid (ref x v n) d) (fine : d+1<m) :
    Theorem6.edge v n<x-bit m ∧ x-bit m<Theorem6.edge v (n+1) ∧
      ref (x-bit m) v n=ref x v n-bit (m-1) := by
  have hd : hmax v+1+n<d := by
    have geom := interior_deficit_geometry lo hi
    by_contra! le
    have g0 : EnxLimit.Grid (v+1) (hmax v+1+n) :=
      gAdd (Splits.gridF fv (by omega)) (gOne _)
    change 0<v+1-ref x v n ∧ v+1-ref x v n<bit (hmax v+1+n) ∧ _ at geom
    have step := gStep (gUp gr le) g0 (by linarith [geom.1] : ref x v n<v+1)
    change ref x v n+bit (hmax v+1+n)≤v+1 at step
    linarith [geom.2.1]
  have ge : EnxLimit.Grid (Theorem6.edge v n) (d+1) := by
    rw [Theorem6.edge_eq]
    unfold Theorem6.Z
    rw [Splits.two_gap]
    exact gSub (gSub (gAdd (gAdd (Splits.gridF fv (by omega)) (gPow _ _ (by omega))) (gOne _))
      (gPow _ _ (by omega))) (gPow _ _ (by omega))
  have gap := gStep ge gx lo
  change Theorem6.edge v n+bit (d+1)≤x at gap
  have bs := Theorem6.bit_lt fine
  refine ⟨by linarith,by linarith [bit_pos m],?_⟩
  have eq : bit m=bit (m-1)/2 := by conv_lhs => rw [show m=(m-1)+1 by omega,Theorem6.bit_succ]
  unfold ref partner
  rw [eq]
  ring

private def OmegaTailHeight (x : ℚ) (d : ℕ) (s : ℤ) : Prop :=
  (hmax x:ℤ)=2*(d:ℤ)+s+2 ∧
  ∀ m>d, IsFusible (x-bit m) ∧ ¬InfiniteLeftRank (x-bit m) ∧ (hmax (x-bit m):ℤ)=2*(m:ℤ)+s ∧
    ∃ p, HasLeftRank p (x-bit m) ∧ ¬HasLeftRank (p+1) (x-bit m) ∧ (p:ℤ)=(m:ℤ)+s-1

private theorem edge_one_tail {P : ℚ} (ih : IH P) {n d : ℕ} (np : 0<n)
    (lt : Theorem6.edge 1 n<P) (gd : LeastGrid (Theorem6.edge 1 n) d) :
    OmegaTailHeight (Theorem6.edge 1 n) d 1 := by
  have dd : d=3+n := by
    have ge := edge_one_grid n np
    rcases lt_trichotomy d (3+n) with l|e|l
    · exact (ge.2 _ l gd.1).elim
    · exact e
    · exact (gd.2 _ l ge.1).elim
  subst d
  let x := Theorem6.edge 1 n
  have fx := (Theorem6.edge_limit R2.one_fus (by norm_num) n).1
  have h := (ih x fx lt _ _ _ (Theorem6.iv_of_edges R2.one_fus le_rfl
    (Theorem6.edge_strict 1 (Nat.lt_succ_self n)))).2
  have refeq : ref x 1 n=2-bit (3+n) := by
    change partner 1 (Theorem6.S 1) x n=_
    rw [Theorem6.partner_eq,R2.hmax_one_eq]
    dsimp only [x]
    rw [edge_one_value]
    unfold Theorem6.Z
    norm_num [R2.gapOf_one]
    ring
  change hmax x=hmax (ref x 1 n)+1 at h
  rw [refeq,(singleton_height _ (by omega)).2] at h
  refine ⟨by exact_mod_cast h,?_⟩
  intro m hm
  let y := x-bit m
  have pred : n-1+1=n := Nat.sub_add_cancel np
  have low : Theorem6.edge 1 (n-1)<y := by
    dsimp only [y,x]
    rw [edge_one_value,edge_one_value]
    have b : bit (3+(n-1))=2*bit (3+n) := by
      rw [show 3+n=3+(n-1)+1 by omega,Theorem6.bit_succ]
      ring
    rw [b]
    linarith [Theorem6.bit_lt hm]
  have yx : y<x := by dsimp [y]; linarith [bit_pos m]
  have hi : y<Theorem6.edge 1 ((n-1)+1) := by rwa [pred]
  have er : ref y 1 (n-1)=2-bit (m-1) := by
    change partner 1 (Theorem6.S 1) y (n-1)=_
    rw [Theorem6.partner_eq,R2.hmax_one_eq]
    dsimp only [y,x]
    rw [edge_one_value]
    have b : bit (3+(n-1))=2*bit (3+n) := by
      rw [show 3+n=3+(n-1)+1 by omega,Theorem6.bit_succ]
      ring
    rw [b,show bit m=bit (m-1)/2 by conv_lhs => rw [show m=m-1+1 by omega,Theorem6.bit_succ]]
    unfold Theorem6.Z
    norm_num [R2.gapOf_one]
    ring
  have ht := singleton_height (m-1) (by omega)
  have fr : IsFusible (ref y 1 (n-1)) := er.symm ▸ ht.1
  have fy := Theorem6.inverse_window R2.one_fus low.le hi fr
  have hg := (ih y fy (yx.trans lt) _ _ _ (Theorem6.iv_of_edges R2.one_fus low.le hi)).2
  change hmax y=hmax (ref y 1 (n-1))+1 at hg
  rw [er,ht.2] at hg
  refine ⟨fy,?_ ,?_,?_⟩
  · intro yr
    have rr : InfiniteLeftRank (ref y 1 (n-1)) :=
      fun i => rank_push_reference R2.one_fus ih i low hi (yx.trans lt).le (yr i)
    have two := infinite_left_rank_ge_two (er ▸ rr)
    linarith [bit_pos (m-1)]
  · have he : hmax y=2*m+1 := by rw [hg]; omega
    exact_mod_cast he
  · have rank := singleton_rank (m-1) (by omega)
    have em : m-1+1=m := Nat.sub_add_cancel (by omega)
    rw [em,show m-1+2=m+1 by omega] at rank
    refine ⟨m,rank_pull_reference R2.one_fus m low hi (er.symm ▸ rank.1),?_,by omega⟩
    intro bad
    exact rank.2 (er ▸ rank_push_reference R2.one_fus ih (m+1) low hi (yx.trans lt).le bad)

theorem bottom_one_of_exact_omega {x v : ℚ} {n : ℕ} (fx : ExactOmega x) (x2 : 2<x)
    (fv : IsFusible v) (eq : x=Theorem6.edge v n) : v=1 := by
  rcases lt_trichotomy v 1 with small|e|large
  · have hs : S v≤1 := by
      by_contra! bad
      exact (succ_eq fv).2 1 R2.one_fus ⟨small,bad⟩
    have val : x=S v+1-gapOf v/2^n := eq
    linarith [div_pos (gapOf_pos v) (show (0:ℚ)<2^n by positivity)]
  · exact e
  · exact (fx.2 (eq.symm ▸ every_bottom_over_one_accumulates fv large n)).elim

private theorem omega_exact_tail_height {P : ℚ} (ih : IH P) : ∀ {x d},
    2<x → x<P → ExactOmega x → LeastGrid x d → ∃ s, OmegaTailHeight x d s := by
  suffices aux : ∀ x : {v : ℚ // IsFusible v}, ∀ d,
      2<x.val → x.val<P → ExactOmega x.val → LeastGrid x.val d → ∃ s, OmegaTailHeight x.val d s by
    intro x d x2 xP rank grid
    exact aux ⟨x,rank.1 0⟩ d x2 xP rank grid
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro d x2 xP rx gd
    by_cases bot : Theorem6.Bottom x.val
    · obtain ⟨v,n,fv,e⟩ := bot
      have one := bottom_one_of_exact_omega rx x2 fv e
      subst v
      have np : 0<n := by
        by_contra! small
        rw [show n=0 by omega,Theorem6.edge_zero] at e
        linarith
      exact ⟨1,e.symm ▸ edge_one_tail ih np (e ▸ xP) (e ▸ gd)⟩
    have other : ¬Bottom x.val := by
      rintro ⟨v,w,n,iv,e⟩
      have eq : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
      subst w
      exact bot ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using e⟩
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2.le bot
    let v := base x.val
    let n := idx x.val
    let r := ref x.val v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have rlt : r<x.val := (descent_value iv).2.2.2.2
    obtain ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi xP.le rx
    have step := interior_grid_step x2.le other gd
    have gp : LeastGrid r (d-1) := by simpa only [T_eq iv] using step.2
    obtain ⟨s,o⟩ := rec ⟨r,rr.1 0⟩ rlt (d-1) r2 (rlt.trans xP) rr gp
    change OmegaTailHeight r (d-1) s at o
    have hd : d-1+1=d := Nat.sub_add_cancel step.1
    have head := (ih x.val x.property xP _ _ _ iv).2
    change hmax x.val=hmax r+1 at head
    have endh : (hmax x.val:ℤ)=2*(d:ℤ)+(s-1)+2 := by
      have hrs : (hmax r:ℤ)=2*((d-1:ℕ):ℤ)+s+2 := o.1
      omega
    refine ⟨s-1,endh,?_⟩
    intro m md
    have gx : EnxLimit.Grid x.val (d-1+1) := hd.symm ▸ gd.1
    have mf : d-1+1<m := hd.symm ▸ md
    obtain ⟨yl,yh,ey⟩ := strict_left_tick fv lo hi gx gp.1 mf
    have tail := o.2 (m-1) (by omega)
    have rf : IsFusible (ref (x.val-bit m) v n) := ey.symm ▸ tail.1
    have yf := Theorem6.inverse_window fv yl.le yh rf
    have yp : x.val-bit m<P := by linarith [bit_pos m]
    have hh := (ih (x.val-bit m) yf yp _ _ _ (Theorem6.iv_of_edges fv yl.le yh)).2
    change hmax (x.val-bit m)=hmax (ref (x.val-bit m) v n)+1 at hh
    rw [ey] at hh
    refine ⟨yf,?_ ,?_,?_⟩
    · intro rq
      have rref : InfiniteLeftRank (ref (x.val-bit m) v n) :=
        fun i => rank_push_reference fv ih i yl yh yp.le (rq i)
      exact tail.2.1 (ey ▸ rref)
    · change hmax (x.val-bit m)=hmax (r-bit (m-1))+1 at hh
      have t : (hmax (r-bit (m-1)):ℤ)=2*((m-1:ℕ):ℤ)+s := tail.2.2.1
      omega
    · obtain ⟨i,ri,ni,eq⟩ := tail.2.2.2
      refine ⟨i,rank_pull_reference fv i yl yh (ey.symm ▸ ri),?_,by omega⟩
      intro bad
      exact ni (ey ▸ rank_push_reference fv ih (i+1) yl yh yp.le bad)

/-- The nearest finer dyadic predecessor of an earlier exact-omega point
supplies a finite rank budget for its roof height. -/
theorem earlier_exact_omega_closest_tick_rank {P x : ℚ} {d : ℕ} (ih : IH P)
    (x2 : 2<x) (xp : x<P) (rank : ExactOmega x) (gd : LeastGrid x d) :
    ∃ p, ¬HasLeftRank (p+1) (x-bit (d+1)) ∧ hmax x=d+p+2 := by
  obtain ⟨s,tail⟩ := omega_exact_tail_height ih x2 xp rank gd
  obtain ⟨p,_,no,e⟩ := (tail.2 (d+1) (Nat.lt_succ_self d)).2.2.2
  have h : (hmax x:ℤ)=2*(d:ℤ)+s+2 := tail.1
  exact ⟨p,no,by omega⟩

/-- The finite rank at every finer dyadic predecessor of an earlier
exact-omega point is determined by its height and least exponent. -/
theorem earlier_exact_omega_finer_tick_rank {P x : ℚ} {d m : ℕ} (ih : IH P)
    (x2 : 2<x) (xp : x<P) (rank : ExactOmega x) (gd : LeastGrid x d) (fine : d<m) :
    ∃ p, HasLeftRank p (x-bit m) ∧ ¬HasLeftRank (p+1) (x-bit m) ∧
      (p:ℤ)=(hmax x:ℤ)+(m:ℤ)-2*(d:ℤ)-3 := by
  obtain ⟨s,tail⟩ := omega_exact_tail_height ih x2 xp rank gd
  obtain ⟨p,pr,no,e⟩ := (tail.2 m fine).2.2.2
  have h : (hmax x:ℤ)=2*(d:ℤ)+s+2 := tail.1
  exact ⟨p,pr,no,by omega⟩

/-- The single-digit height at a finer predecessor of an earlier
exact-omega point. -/
theorem earlier_exact_omega_one_tick_height {P x : ℚ} {d m : ℕ} (ih : IH P)
    (x2 : 2<x) (xp : x<P) (rank : ExactOmega x) (gd : LeastGrid x d) (fine : d<m) :
    IsFusible (x-bit m) ∧ hmax (x-bit m)+2=hmax x+2*(m-d) := by
  obtain ⟨s,tail⟩ := omega_exact_tail_height ih x2 xp rank gd
  have head : (hmax x:ℤ)=2*(d:ℤ)+s+2 := tail.1
  have tick := tail.2 m fine
  refine ⟨tick.1,?_⟩
  have ht : (hmax (x-bit m):ℤ)=2*(m:ℤ)+s := tick.2.2.1
  omega

/-- The height of a nonzero window bottom over one. -/
theorem edge_one_height {P : ℚ} {n d : ℕ} (ih : IH P) (np : 0<n)
    (lt : Theorem6.edge 1 n<P) (g : LeastGrid (Theorem6.edge 1 n) d) :
    hmax (Theorem6.edge 1 n)=2*d+3 := by
  have ht : (hmax (Theorem6.edge 1 n):ℤ)=2*(d:ℤ)+1+2 := (edge_one_tail ih np lt g).1
  omega

private theorem two_block_height {k m : ℕ} (km : k<m) (fx : IsFusible (2-(bit k-bit m))) :
    hmax (2-(bit k-bit m))≤2*k+4 := by
  by_cases small : m=k+1
  · subst m
    have e : 2-(bit k-bit (k+1))=2-bit (k+1) := by rw [Theorem6.bit_succ]; ring
    rw [e,(singleton_height _ (by omega)).2]
    omega
  let j := m-k
  have jp : 2≤j := by dsimp [j]; omega
  let N := 2^j-1
  have odd : N%2=1 := by
    have e : 2^j=2*2^(j-1) := by rw [← pow_succ',show j-1+1=j by omega]
    unfold N
    have pos := Nat.one_le_two_pow (n := j-1)
    omega
  have big : 3≤N := by
    have := Nat.pow_le_pow_right (by norm_num : 1≤2) jp
    change 4≤2^j at this
    unfold N
    omega
  have lg : Nat.log 2 N=j-1 := by
    have e : (2:ℕ)^j=2*2^(j-1) := by rw [← pow_succ',show j-1+1=j by omega]
    have pos := Nat.one_le_two_pow (n := j-1)
    exact log_eq _ _ (by unfold N; omega) (by unfold N; omega)
  have rat : 2-(2-(bit k-bit m))=(N:ℚ)/2^m := by
    have e : (2:ℚ)^m=2^k*2^j := by rw [←pow_add,show k+j=m by dsimp [j]; omega]
    have nj : (N:ℚ)=(2:ℚ)^j-1 := by norm_num [N,Nat.cast_sub Nat.one_le_two_pow]
    rw [nj]
    unfold bit
    rw [e]
    field_simp
    ring
  have h := lemmaH fx m N odd big rat
  rw [show pc N=j from pc_pow_sub_one j,lg] at h
  dsimp [j] at h
  omega

theorem strict_left_cell {v x : ℚ} {n d : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1)) (gx : EnxLimit.Grid x (d+1))
    (gr : EnxLimit.Grid (ref x v n) d) {δ : ℚ} (δp : 0<δ) (δh : δ<bit (d+1)) :
    Theorem6.edge v n<x-δ ∧ x-δ<Theorem6.edge v (n+1) ∧ ref (x-δ) v n=ref x v n-2*δ := by
  have hd : hmax v+1+n<d := by
    have geom := interior_deficit_geometry lo hi
    by_contra! le
    have g0 : EnxLimit.Grid (v+1) (hmax v+1+n) :=
      gAdd (Splits.gridF fv (by omega)) (gOne _)
    change 0<v+1-ref x v n ∧ v+1-ref x v n<bit (hmax v+1+n) ∧ _ at geom
    have step := gStep (gUp gr le) g0 (by linarith [geom.1] : ref x v n<v+1)
    change ref x v n+bit (hmax v+1+n)≤v+1 at step
    linarith [geom.2.1]
  have ge : EnxLimit.Grid (Theorem6.edge v n) (d+1) := by
    rw [Theorem6.edge_eq]
    unfold Theorem6.Z
    rw [Splits.two_gap]
    exact gSub (gSub (gAdd (gAdd (Splits.gridF fv (by omega)) (gPow _ _ (by omega))) (gOne _))
      (gPow _ _ (by omega))) (gPow _ _ (by omega))
  have gap := gStep ge gx lo
  change Theorem6.edge v n+bit (d+1)≤x at gap
  refine ⟨by linarith,by linarith,?_⟩
  unfold ref partner
  ring

private theorem omega_block_price {P : ℚ} (ih : IH P) : ∀ {x d},
    2<x → x<P → ExactOmega x → LeastGrid x d → ∀ m>d,
      IsFusible (x-(bit d-bit m)) → hmax (x-(bit d-bit m))≤hmax x := by
  suffices aux : ∀ x : {v : ℚ // IsFusible v}, ∀ d,
      2<x.val → x.val<P → ExactOmega x.val → LeastGrid x.val d → ∀ m>d,
        IsFusible (x.val-(bit d-bit m)) → hmax (x.val-(bit d-bit m))≤hmax x.val by
    intro x d x2 xP rank grid
    exact aux ⟨x,rank.1 0⟩ d x2 xP rank grid
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro d x2 xP rx gd m md fy
    by_cases bot : Theorem6.Bottom x.val
    · obtain ⟨v,n,fv,e⟩ := bot
      have one := bottom_one_of_exact_omega rx x2 fv e
      subst v
      have np : 0<n := by
        by_contra! small
        rw [show n=0 by omega,Theorem6.edge_zero] at e
        linarith
      have dd : d=3+n := by
        have ge := edge_one_grid n np
        rcases lt_trichotomy d (3+n) with h|h|h
        · exact (ge.2 _ h (e ▸ gd.1)).elim
        · exact h
        · exact (gd.2 _ h (e.symm ▸ ge.1)).elim
      have hx : hmax x.val=2*d+3 := by
        have h := (edge_one_tail ih np (e ▸ xP) (e ▸ gd)).1
        rw [←e] at h
        omega
      let y := x.val-(bit d-bit m)
      have yx : y<x.val := by dsimp [y]; linarith [Theorem6.bit_lt md]
      have pred : n-1+1=n := Nat.sub_add_cancel np
      have low : Theorem6.edge 1 (n-1)<y := by
        dsimp [y]
        rw [e,edge_one_value,edge_one_value,dd]
        have b : bit (3+(n-1))=2*bit (3+n) := by
          rw [show 3+n=3+(n-1)+1 by omega,Theorem6.bit_succ]
          ring
        rw [b]
        linarith [bit_pos m]
      have hi : y<Theorem6.edge 1 (n-1+1) := by rwa [pred,←e]
      have er : ref y 1 (n-1)=2-(bit (d-1)-bit (m-1)) := by
        change partner 1 (Theorem6.S 1) y (n-1)=_
        rw [Theorem6.partner_eq,R2.hmax_one_eq]
        dsimp [y]
        rw [e,edge_one_value,←dd,show 2+1+(n-1)=d-1 by omega]
        have b (k : ℕ) (kp : 0<k) : bit k=bit (k-1)/2 := by
          conv_lhs => rw [show k=k-1+1 by omega,Theorem6.bit_succ]
        rw [b d (by omega),b m (by omega)]
        unfold Theorem6.Z
        norm_num [R2.gapOf_one]
        ring
      have gy := ih y fy (yx.trans xP) _ _ _ (Theorem6.iv_of_edges R2.one_fus low.le hi)
      change IsFusible (ref y 1 (n-1)) ∧ hmax y=hmax (ref y 1 (n-1))+1 at gy
      rw [er] at gy
      have cap := two_block_height (show d-1<m-1 by omega) gy.1
      change hmax y≤hmax x.val
      omega
    have other : ¬Bottom x.val := by
      rintro ⟨v,w,n,iv,e⟩
      have eq : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
      subst w
      exact bot ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using e⟩
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2.le bot
    let r := ref x.val (base x.val) (idx x.val)
    let y := x.val-(bit d-bit m)
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have rlt : r<x.val := (descent_value iv).2.2.2.2
    obtain ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi xP.le rx
    have step := interior_grid_step x2.le other gd
    have gp : LeastGrid r (d-1) := by simpa only [T_eq iv] using step.2
    have hd : d-1+1=d := Nat.sub_add_cancel step.1
    have positive := sub_pos.mpr (Theorem6.bit_lt md)
    have small : bit d-bit m<bit (d-1+1) := by rw [hd]; linarith [bit_pos m]
    obtain ⟨yl,yh,ey⟩ := strict_left_cell fv lo hi (hd.symm ▸ gd.1) gp.1 positive small
    have yP : y<P := by dsimp [y]; linarith
    have ee : ref y (base x.val) (idx x.val)=r-(bit (d-1)-bit (m-1)) := by
      rw [ey]
      have b (k : ℕ) (kp : 0<k) : bit k=bit (k-1)/2 := by
        conv_lhs => rw [show k=k-1+1 by omega,Theorem6.bit_succ]
      rw [b d step.1,b m (by omega)]
      ring
    have hy := ih y fy yP _ _ _ (Theorem6.iv_of_edges fv yl.le yh)
    change IsFusible (ref y (base x.val) (idx x.val)) ∧ hmax y=hmax (ref y (base x.val) (idx x.val))+1 at hy
    rw [ee] at hy
    have hx := (ih x.val x.property xP _ _ _ iv).2
    change hmax x.val=hmax r+1 at hx
    have cap := rec ⟨r,rr.1 0⟩ rlt (d-1) r2 (rlt.trans xP) rr gp (m-1) (by omega) hy.1
    change hmax (r-(bit (d-1)-bit (m-1)))≤hmax r at cap
    change hmax y≤hmax x.val
    omega

private theorem least_grid_exists {x : ℚ} (fx : IsFusible x) : ∃ d, LeastGrid x d := by
  classical
  have ex : ∃ d, EnxLimit.Grid x d := ⟨hmax x,Splits.gridF fx le_rfl⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ lt => Nat.find_min ex lt⟩

private theorem grid_twice {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x (k+1)) : EnxLimit.Grid (2*x) k := by
  obtain ⟨j,e⟩ := g
  exact ⟨j,by rw [e,pow_succ]; ring⟩

private theorem earlier_exact_omega_split_prices {P v a b : ℚ} {n d : ℕ}
    (ih : IH P) (P3 : 3<P) (fv : IsFusible v) (v1 : 1≤v)
    (lo : Theorem6.edge v n<P) (hi : P<Theorem6.edge v (n+1))
    (rp : ExactOmega P) (rd : LeastGrid (ref P v n) d)
    (dp : EnxLimit.Grid P (d+1)) (sp : Split P a b) (ra : InfiniteLeftRank a) :
    max (hmax a) (hmax b)≤hmax (ref P v n) := by
  let r := ref P v n
  have iv := Theorem6.iv_of_edges fv lo.le hi
  obtain ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi le_rfl rp
  have rP : r<P := (descent_value iv).2.2.2.2
  obtain ⟨sr,tr⟩ := omega_exact_tail_height ih r2 rP rr rd
  have ap := (sp.operand (Or.inl rfl)).2
  have bp := (sp.operand (Or.inr rfl)).2
  have a2 : 2<a := by linarith [sp.value,(abs_lt.mp sp.valid).1]
  have b2 : 2<b := by linarith [sp.value,(abs_lt.mp sp.valid).2]
  have aa : ExactOmega a := ⟨ra,fun acc => rp.2 (acc.fuse sp)⟩
  have sb : IsSucc b := by
    by_contra no
    exact rp.2 (infinite_left_accumulation_of_split sp.swap ⟨sp.right,by linarith,no⟩ ra)
  obtain ⟨m,gd⟩ := least_grid_exists sp.left
  have sum : EnxLimit.Grid (a+b) d := by
    convert gSub (grid_twice dp) (gOne d) using 1
    linarith [sp.value]
  have dm : m≤d := by
    by_contra! fine
    have bm : EnxLimit.Grid b m := by
      convert gSub (gUp sum fine.le) gd.1 using 1
      ring
    have bn : ¬EnxLimit.Grid b (m-1) := by
      intro grid
      have aa : EnxLimit.Grid a (m-1) := by
        convert gSub (gUp sum (show d≤m-1 by omega)) grid using 1
        ring
      exact gd.2 _ (by omega) aa
    have hb : hmax b=m := by
      apply le_antisymm
      · by_contra! big
        exact RunLow32.not_succ_of_grid (show hmax b=(hmax b-1)+1 by omega) (gUp bm (by omega)) sb
      · by_contra! small
        exact bn (Splits.gridF sp.right (by omega))
    have fm : IsFusible (b-bit m) := by
      obtain ⟨w,fw,e⟩ := sb
      have hh : hmax b=hmax w+1 := by rw [e]; exact hmax_succ fw
      have gap : gapOf w=bit m := by unfold gapOf bit; rw [←hh,hb]
      have ex : b-bit m=w := by linarith
      exact ex.symm ▸ fw
    have dbl : EnxLimit.Grid (2*a) (m-1) :=
      grid_twice (show EnxLimit.Grid a (m-1+1) by simpa only [Nat.sub_add_cancel (show 1≤m by omega)] using gd.1)
    have diff : EnxLimit.Grid (a-b) (m-1) := by
      convert gSub dbl (gUp sum (show d≤m-1 by omega)) using 1
      ring
    have g1 := gStep diff (gOne (m-1)) (abs_lt.mp sp.valid).2
    change a-b+bit (m-1)≤1 at g1
    have bs : bit (m-1)=2*bit m := by
      rw [show m=(m-1)+1 by omega,Theorem6.bit_succ,Nat.add_sub_cancel]
      ring
    have legal : |a-(b-bit m)|<1 := by
      rw [abs_lt]
      constructor <;> linarith [(abs_lt.mp sp.valid).1,bit_pos m]
    let y := P-bit (m+1)
    have eq : (a+(b-bit m)+1)/2=y := by
      unfold y
      rw [Theorem6.bit_succ]
      linarith [sp.value]
    have ry := ra.fuse (show Split y a (b-bit m) from ⟨sp.left,fm,legal,eq⟩)
    obtain ⟨yl,yh,ey⟩ := strict_left_tick fv lo hi dp rd.1 (show d+1<m+1 by omega)
    have yp : y≤P := by dsimp [y]; linarith [bit_pos (m+1)]
    have rho : InfiniteLeftRank (ref y v n) := fun i => rank_push_reference fv ih i yl yh yp (ry i)
    have er : ref y v n=r-bit m := by simpa only [Nat.add_sub_cancel] using ey
    exact (tr.2 m fine).2.1 (er ▸ rho)
  obtain ⟨sa,ta⟩ := omega_exact_tail_height ih a2 ap aa gd
  let k := d+m+2
  have kD : d+1<k+1 := by dsimp [k]; omega
  have kM : m<k := by dsimp [k]; omega
  obtain ⟨yl,yh,ey⟩ := strict_left_tick fv lo hi dp rd.1 kD
  let y := P-bit (k+1)
  have el : ref y v n=r-bit k := by simpa only [Nat.add_sub_cancel] using ey
  have fa := (ta.2 k kM).1
  have hleg : |a-bit k-b|<1 := by
    have ab : EnxLimit.Grid (a-b) d := by
      have ga := gUp gd.1 dm
      have gb : EnxLimit.Grid b d := by convert gSub sum ga using 1; ring
      exact gSub ga gb
    have gm : EnxLimit.Grid (-1:ℚ) d := by convert gSub (show EnxLimit.Grid (0:ℚ) d from ⟨0,by simp⟩) (gOne d) using 1; norm_num
    have margin := gStep gm ab (abs_lt.mp sp.valid).1
    change -1+bit d≤a-b at margin
    rw [abs_lt]
    constructor <;> linarith [Theorem6.bit_lt (show d<k by dsimp [k]; omega),(abs_lt.mp sp.valid).2,bit_pos k]
  have val : y=(a-bit k+b+1)/2 := by dsimp [y]; rw [Theorem6.bit_succ]; linarith [sp.value]
  have fy := (Splits.fuse_lb fa sp.right hleg val)
  have yp : y<P := by dsimp [y]; linarith [bit_pos (k+1)]
  have gy := (ih y fy.1 yp _ _ _ (Theorem6.iv_of_edges fv yl.le yh)).2
  change hmax y=hmax (ref y v n)+1 at gy
  rw [el] at gy
  have sl : sa≤sr := by
    have ha : (hmax (a-bit k):ℤ)=2*(k:ℤ)+sa := (ta.2 k kM).2.2.1
    have hr : (hmax (r-bit k):ℤ)=2*(k:ℤ)+sr := (tr.2 k (show d<k by dsimp [k]; omega)).2.2.1
    have lb : hmax (a-bit k)+1≤hmax y := fy.2.1
    have cmp : (hmax (a-bit k):ℤ)≤(hmax (r-bit k):ℤ) := by
      exact_mod_cast (show hmax (a-bit k)≤hmax (r-bit k) by omega)
    linarith only [ha,hr,cmp]
  have hb : hmax b≤d := by
    have bg : EnxLimit.Grid b d := by convert gSub sum (gUp gd.1 dm) using 1; ring
    by_contra! tall
    exact RunLow32.not_succ_of_grid (show hmax b=(hmax b-1)+1 by omega) (gUp bg (by omega)) sb
  have ds : d≤hmax r := by
    by_contra! small
    exact rd.2 _ small (Splits.gridF (rr.1 0) le_rfl)
  exact max_le (by have := ta.1; have := tr.1; omega) (hb.trans ds)

private theorem no_bottom_of_exact_omega_above_three {P : ℚ} (P3 : 3<P) (rp : ExactOmega P) :
    ¬Theorem6.Bottom P := by
  rintro ⟨v,n,fv,e⟩
  have v1 := bottom_one_of_exact_omega rp (by linarith) fv e
  rw [v1,edge_one_value] at e
  linarith [bit_pos (3+n)]

/-- Both operands of a split at exact left rank omega are paid by the
canonical reference if one operand has infinite left rank. -/
theorem exact_omega_split_priced {P a b : ℚ} (ih : IH P) (P3 : 3<P) (rp : ExactOmega P)
    (sp : Split P a b) (ra : InfiniteLeftRank a) : max (hmax a) (hmax b)≤hmax (T P) := by
  have bot := no_bottom_of_exact_omega_above_three P3 rp
  obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges (by linarith : 2≤P) bot
  have iv := Theorem6.iv_of_edges fv lo.le hi
  have other : ¬Bottom P := by
    rintro ⟨v,w,n,iv,e⟩
    have eq : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
    subst w
    exact bot ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using e⟩
  obtain ⟨k,g⟩ := least_grid_exists (rp.1 0)
  have step := interior_grid_step (by linarith : 2≤P) other g
  have sg : LeastGrid (ref P (base P) (idx P)) (k-1) := by simpa only [T_eq iv] using step.2
  have pg : EnxLimit.Grid P (k-1+1) := Nat.sub_add_cancel step.1 ▸ g.1
  rw [T_eq iv]
  exact earlier_exact_omega_split_prices ih P3 fv v1 lo hi rp sg pg sp ra

/-- At exact left rank omega, a height-maximizing split with an
infinite-rank operand is equivalent to the canonical height law. -/
theorem exact_omega_good_iff_tallest_infinite {P : ℚ} (ih : IH P) (P3 : 3<P) (rp : ExactOmega P) :
    Good P ↔ ∃ a b : ℚ, Split P a b ∧ InfiniteLeftRank a ∧ hmax P=max (hmax a) (hmax b)+1 := by
  constructor
  · intro good
    have bot := no_bottom_of_exact_omega_above_three P3 rp
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges (by linarith : 2≤P) bot
    have iv := Theorem6.iv_of_edges fv lo.le hi
    obtain ⟨rr,_⟩ := exact_omega_reference ih fv v1 lo hi le_rfl rp
    obtain ⟨leg,eq⟩ := Theorem6.window_fusion lo.le hi
    let r := ref P (base P) (idx P)
    let c := Splits.sj (base P) (idx P+1)
    have sp : Split P c r := ⟨(Splits.sj_fus fv _).1,rr.1 0,leg,eq⟩
    have hh := (good _ _ _ iv).2
    change hmax P=hmax r+1 at hh
    have cb := (Splits.fuse_lb sp.left sp.right sp.valid sp.value.symm).2.1
    exact ⟨r,c,sp.swap,rr.1,by rw [max_eq_left (by omega : hmax c≤hmax r),hh]⟩
  · rintro ⟨a,b,sp,ra,att⟩
    have cap := exact_omega_split_priced ih P3 rp sp ra
    exact good_of_upper (rp.1 0) (by linarith) ih (by omega)

private theorem occupied_coarse_predecessor {x : ℚ} {d : ℕ} (fx : IsFusible x) (xp : 0<x)
    (gx : EnxLimit.Grid x (d+1)) (nx : ¬EnxLimit.Grid x d) : IsFusible (x-bit (d+1)) := by
  by_cases sx : IsSucc x
  · have h : hmax x=d+1 := by
      apply le_antisymm
      · by_contra! big
        exact RunLow32.not_succ_of_grid (show hmax x=(hmax x-1)+1 by omega) (gUp gx (by omega)) sx
      · by_contra! small
        exact nx (Splits.gridF fx (by omega))
    obtain ⟨u,fu,e⟩ := sx
    have hu : hmax x=hmax u+1 := by rw [e]; exact hmax_succ fu
    have gu : gapOf u=bit (d+1) := by unfold gapOf bit; rw [←hu,h]
    have eq : x-bit (d+1)=u := by linarith
    exact eq.symm ▸ fu
  · exact limit_sub_grid fx xp sx gx

private theorem finite_rank_tick_seed {x : ℚ} {d i m : ℕ} (fx : IsFusible x) (lo : 15/8≤x) (hi : x<2)
    (gd : LeastGrid x d) (rank : HasLeftRank (i+1) x) (no : ¬HasLeftRank (i+2) x) (md : d<m) :
    HasLeftRank i (x-bit m) := by
  have g2 : EnxLimit.Grid (2:ℚ) d := by simpa only [one_add_one_eq_two] using gAdd (gOne d) (gOne d)
  obtain ⟨w,ord,eq,bits⟩ := Theorem6.digits_of_grid d 0 (2-x) (by simpa using gSub g2 gd.1)
    (by linarith) (by norm_num [bit]; linarith)
  cases w with
  | nil => rw [Theorem6.value_nil] at eq; linarith
  | cons a t =>
    have wd : Digits (a::t) := ⟨ord,fun i z => (bits _ z).1⟩
    have ex : Point 1 (a::t)=x := by change (1:ℚ)+1-value (a::t)=x; linarith
    have length := exact_digit_rank wd (ex.symm ▸ fx) (ex.symm ▸ rank) (ex.symm ▸ no)
    have word : Digits (a::(t++[m])) := by
      change Digits ((a::t)++[m])
      refine ⟨List.pairwise_append.mpr ⟨ord,by simp,?_⟩,?_⟩
      · intro j jj h hh
        have eq : h=m := by simpa using hh
        subst h
        exact (show j≤d by simpa only [Nat.zero_add] using (bits j jj).2).trans_lt md
      · intro j jj
        rcases List.mem_append.mp jj with old|new
        · exact wd.2 j old
        · have eq : j=m := by simpa using new
          omega
    have len : (a::(t++[m])).length+i=a+2 := by
      simp only [List.length_cons,List.length_append,List.length_nil] at length ⊢
      omega
    have fy : IsFusible (Point 1 (a::(t++[m]))) :=
      (Theorem6.level_one_height word).1.mpr (by omega)
    have val : Point 1 (a::(t++[m]))=x-bit m := by
      change Point 1 ((a::t)++[m])=x-bit m
      unfold Point
      rw [Theorem6.value_append]
      simp only [Theorem6.value_cons,Theorem6.value_nil,add_zero]
      change bit a+value t=2-x at eq
      push_cast
      linarith
    have yt : Point 1 (a::(t++[m]))<2 := by rw [val]; linarith [bit_pos m]
    obtain ⟨j,rj,nj⟩ := finite_exact_rank fy (fun rr => (not_le_of_gt yt) (infinite_left_rank_ge_two rr))
    have eq := exact_digit_rank word fy rj nj
    have ij : j=i := by omega
    exact val ▸ (ij ▸ rj)

theorem finite_rank_left_tick {P : ℚ} (ih : IH P) : ∀ {x d i},
    15/8≤x → x<P → LeastGrid x d → HasLeftRank (i+1) x → ¬HasLeftRank (i+2) x →
      ∀ m>d, HasLeftRank i (x-bit m) := by
  suffices aux : ∀ x : {t : ℚ // IsFusible t}, ∀ d i, 15/8≤x.val → x.val<P → LeastGrid x.val d →
      HasLeftRank (i+1) x.val → ¬HasLeftRank (i+2) x.val → ∀ m>d, HasLeftRank i (x.val-bit m) by
    intro x d i x2 xP gd rank no
    exact aux ⟨x,rank.fusible⟩ d i x2 xP gd rank no
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro d i xlo xP gd rank no m md
    by_cases hi : x.val<2
    · exact finite_rank_tick_seed x.property xlo hi gd rank no md
    have x2 := le_of_not_gt hi
    obtain ⟨fv,v1,l,h⟩ := strict_canonical_edges x2 (finite_rank_not_bottom x2 no)
    have iv := Theorem6.iv_of_edges fv l.le h
    let r := ref x.val (base x.val) (idx x.val)
    have rlt : r<x.val := (descent_value iv).2.2.2.2
    have rr : HasLeftRank (i+1) r := rank_push_reference fv ih (i+1) l h xP.le rank
    have nr : ¬HasLeftRank (i+2) r := fun bad => no (rank_pull_reference fv (i+2) l h bad)
    have step := interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) gd
    have gdR : LeastGrid r (d-1) := by simpa only [T_eq iv] using step.2
    have rlo := (ref_scale_and_lower fv v1 l h gdR.1).2
    have dp : d-1+1=d := Nat.sub_add_cancel step.1
    have recRank := rec ⟨r,rr.fusible⟩ rlt (d-1) i rlo (rlt.trans xP) gdR rr nr (m-1) (by omega)
    obtain ⟨yl,yh,ey⟩ := strict_left_tick fv l h (dp.symm ▸ gd.1) gdR.1 (dp.symm ▸ md)
    exact rank_pull_reference fv i yl yh (ey.symm ▸ recRank)

/-- An exact-omega parent also prices all splits whose two operands have
denominator exponent exactly one above that of the reference. -/
theorem exact_omega_first_fine_split_priced {P a b : ℚ} {d : ℕ} (ih : IH P) (P3 : 3<P)
    (rp : ExactOmega P) (rg : LeastGrid (T P) d) (sp : Split P a b)
    (ga : EnxLimit.Grid a (d+1)) (na : ¬EnxLimit.Grid a d) :
    max (hmax a) (hmax b)≤hmax (T P) := by
  have bot := no_bottom_of_exact_omega_above_three P3 rp
  obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges (by linarith : 2≤P) bot
  have iv := Theorem6.iv_of_edges fv lo.le hi
  let v := base P
  let n := idx P
  let r := ref P v n
  have rd : LeastGrid r d := by simpa only [T_eq iv] using rg
  obtain ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi le_rfl rp
  have rP : r<P := (descent_value iv).2.2.2.2
  obtain ⟨s,tail⟩ := omega_exact_tail_height ih r2 rP rr rd
  have other : ¬Bottom P := by
    rintro ⟨v,w,n,iv,e⟩
    have eq : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
    subst w
    exact bot ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using e⟩
  obtain ⟨k,g⟩ := least_grid_exists (rp.1 0)
  have step := interior_grid_step (by linarith : 2≤P) other g
  have e : k-1=d := by
    rcases lt_trichotomy (k-1) d with l|e|l
    · exact (rg.2 _ l step.2.1).elim
    · exact e
    · exact (step.2.2 _ l rg.1).elim
  have pg : EnxLimit.Grid P (d+1) := by rw [show d+1=k by omega]; exact g.1
  have gs : EnxLimit.Grid (a+b) d := by
    convert gSub (grid_twice pg) (gOne d) using 1
    linarith [sp.value]
  let y := P-bit (d+2)
  obtain ⟨yl,yh,ey⟩ := strict_left_tick fv lo hi pg rd.1 (show d+1<d+2 by omega)
  have er : ref y v n=r-bit (d+1) := by simpa only [show d+2-1=d+1 by omega] using ey
  have yp : y<P := by dsimp [y]; linarith [bit_pos (d+2)]
  have val : y=(a+b-bit (d+1)+1)/2 := by dsimp [y]; rw [Theorem6.bit_succ]; linarith [sp.value]
  have gb : EnxLimit.Grid b (d+1) := by convert gSub (gUp gs (Nat.le_succ _)) ga using 1; ring
  have nb : ¬EnxLimit.Grid b d := by intro bd; apply na; convert gSub gs bd using 1; ring
  have fa := occupied_coarse_predecessor sp.left (by linarith [sp.value,(abs_lt.mp sp.valid).1]) ga na
  have fb := occupied_coarse_predecessor sp.right (by linarith [sp.value,(abs_lt.mp sp.valid).2]) gb nb
  have dif : EnxLimit.Grid (a-b) d := by convert gSub (grid_twice ga) gs using 1; ring
  have gn : EnxLimit.Grid (-1:ℚ) d := by
    convert gSub (show EnxLimit.Grid (0:ℚ) d from ⟨0,by simp⟩) (gOne d) using 1
    norm_num
  have gLo := gStep gn dif (abs_lt.mp sp.valid).1
  have gHi := gStep dif (gOne d) (abs_lt.mp sp.valid).2
  change -1+bit d≤a-b at gLo
  change a-b+bit d≤1 at gHi
  have bw : bit (d+1)<bit d := Theorem6.bit_lt (Nat.lt_succ_self d)
  have pos := bit_pos (d+1)
  have la : |a-bit (d+1)-b|<1 := by rw [abs_lt]; constructor <;> linarith
  have lb : |a-(b-bit (d+1))|<1 := by rw [abs_lt]; constructor <;> linarith
  have ha := Splits.fuse_lb sp.left fb lb (show y=(a+(b-bit (d+1))+1)/2 by linarith)
  have hb := Splits.fuse_lb fa sp.right la (show y=((a-bit (d+1))+b+1)/2 by linarith)
  have gy := (ih y ha.1 yp _ _ _ (Theorem6.iv_of_edges fv yl.le yh)).2
  change hmax y=hmax (ref y v n)+1 at gy
  rw [er] at gy
  have hy : hmax (r-bit (d+1))=hmax r := by
    have g1 : (hmax (r-bit (d+1)):ℤ)=2*((d+1:ℕ):ℤ)+s :=
      (tail.2 (d+1) (Nat.lt_succ_self d)).2.2.1
    have g2 : (hmax r:ℤ)=2*(d:ℤ)+s+2 := tail.1
    omega
  rw [T_eq iv]
  change max (hmax a) (hmax b)≤hmax r
  exact max_le (by have := ha.2.1; omega) (by have := hb.2.2; omega)

/-- The exact-omega parent prices every split on the first finer grid
above the reference's denominator, including finite-rank splits. -/
theorem exact_omega_grid_split_priced {P a b : ℚ} {d : ℕ} (ih : IH P) (P3 : 3<P)
    (rp : ExactOmega P) (rg : LeastGrid (T P) d) (sp : Split P a b)
    (ga : EnxLimit.Grid a (d+1)) : max (hmax a) (hmax b)≤hmax (T P) := by
  by_cases coarse : EnxLimit.Grid a d
  · have bot := no_bottom_of_exact_omega_above_three P3 rp
    obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges (by linarith : 2≤P) bot
    have iv := Theorem6.iv_of_edges fv lo.le hi
    let v := base P
    let n := idx P
    let r := ref P v n
    have rd : LeastGrid r d := by simpa only [T_eq iv] using rg
    obtain ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi le_rfl rp
    have rP : r<P := (descent_value iv).2.2.2.2
    obtain ⟨s,tail⟩ := omega_exact_tail_height ih r2 rP rr rd
    have other : ¬Bottom P := by
      rintro ⟨v,w,n,iv,e⟩
      have eq : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
      subst w
      exact bot ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using e⟩
    obtain ⟨k,g⟩ := least_grid_exists (rp.1 0)
    have step := interior_grid_step (by linarith : 2≤P) other g
    have e : k-1=d := by
      rcases lt_trichotomy (k-1) d with l|e|l
      · exact (rg.2 _ l step.2.1).elim
      · exact e
      · exact (step.2.2 _ l rg.1).elim
    have pg : EnxLimit.Grid P (d+1) := by rw [show d+1=k by omega]; exact g.1
    have gs : EnxLimit.Grid (a+b) d := by
      convert gSub (grid_twice pg) (gOne d) using 1
      linarith [sp.value]
    have cg : EnxLimit.Grid b d := by convert gSub gs coarse using 1; ring
    let y := P-bit (d+2)
    obtain ⟨yl,yh,ey⟩ := strict_left_tick fv lo hi pg rd.1 (show d+1<d+2 by omega)
    have er : ref y v n=r-bit (d+1) := by simpa only [show d+2-1=d+1 by omega] using ey
    obtain ⟨p,pr,pn,pe⟩ := (tail.2 (d+1) (Nat.lt_succ_self d)).2.2.2
    have no : ¬HasLeftRank (p+1) y := by
      intro bad
      exact pn (er ▸ rank_push_reference fv ih (p+1) yl yh (by dsimp [y]; linarith [bit_pos (d+2)]) bad)
    have rankHeight : hmax r=d+p+2 := by
      have hr : (hmax r:ℤ)=2*(d:ℤ)+s+2 := tail.1
      omega
    have pay {A B : ℚ} (sAB : Split P A B) (gA : EnxLimit.Grid A d) (gB : EnxLimit.Grid B d) :
        hmax A≤hmax (T P) := by
      by_cases inf : InfiniteLeftRank A
      · exact (le_max_left _ _).trans (exact_omega_split_priced ih P3 rp sAB inf)
      rw [T_eq iv]
      change hmax A≤hmax r
      by_cases suc : IsSucc A
      · by_contra! tall
        exact RunLow32.not_succ_of_grid (show hmax A=(hmax A-1)+1 by omega) (gUp gA (by omega)) suc
      have A2 : 2<A := by linarith [sAB.value,(abs_lt.mp sAB.valid).1]
      have AP := (sAB.operand (Or.inl rfl)).2
      obtain ⟨i,ri,ni⟩ := finite_exact_rank sAB.left inf
      have ip : 0<i := by
        by_contra! bad
        have r1 := Limit.hasLeftRank (show Limit A from ⟨sAB.left,by linarith,suc⟩)
        exact ni (by simpa only [show i=0 by omega] using r1)
      obtain ⟨j,jg⟩ := least_grid_exists sAB.left
      have jd : j≤d := by by_contra! bad; exact jg.2 _ bad gA
      have jp : 0<j := by
        by_contra! bad
        have g1 : EnxLimit.Grid A (0+1) := gUp jg.1 (by omega)
        have := finite_left_rank_coarse_bound g1 A2.le ni
        norm_num at this
        linarith
      have hp := earlier_finite_rank_height_or_exception ih A sAB.left (by linarith) AP (j-1)
        ((Nat.sub_add_cancel jp).symm ▸ jg.1) (jg.2 _ (by omega)) ri ni
      have hcap : hmax A≤d+i+1 := by rcases hp with h|⟨h,_,_⟩ <;> omega
      have tickRank : HasLeftRank (i-1) (A-bit (d+1)) :=
        finite_rank_left_tick ih (by linarith) AP jg ((Nat.sub_add_cancel ip).symm ▸ ri)
          (show ¬HasLeftRank (i-1+2) A by simpa only [show i-1+2=i+1 by omega] using ni)
          (d+1) (by omega)
      have gdif := gSub gA gB
      have gm : EnxLimit.Grid (-1:ℚ) d := by
        convert gSub (show EnxLimit.Grid (0:ℚ) d from ⟨0,by simp⟩) (gOne d) using 1
        norm_num
      have dlow := gStep gm gdif (abs_lt.mp sAB.valid).1
      change -1+bit d≤A-B at dlow
      have leg : |A-bit (d+1)-B|<1 := by
        rw [abs_lt]
        have bw : bit (d+1)<bit d := Theorem6.bit_lt (Nat.lt_succ_self d)
        constructor <;> linarith [bit_pos (d+1),(abs_lt.mp sAB.valid).2]
      have val : (A-bit (d+1)+B+1)/2=y := by
        dsimp [y]
        rw [show bit (d+2)=bit (d+1)/2 from Theorem6.bit_succ (d+1)]
        linarith [sAB.value]
      have ry : HasLeftRank (i-1) y := by
        simpa only [Nat.add_zero,val] using tickRank.fuse (j := 0) sAB.right leg
      have lim : i-1≤p := by
        by_contra! bad
        exact no (rank_weaken (by omega) ry)
      omega
    exact max_le (pay sp coarse cg) (pay sp.swap cg coarse)
  · exact exact_omega_first_fine_split_priced ih P3 rp rg sp ga coarse

private theorem exact_omega_shift_rank {P : ℚ} {d : ℕ} (ih : IH P) (P3 : 3<P)
    (rp : ExactOmega P) (rg : LeastGrid (T P) d) :
    ∃ p, ¬HasLeftRank (p+1) (P-bit (d+2)) ∧ hmax (T P)=d+p+2 := by
  have bot := no_bottom_of_exact_omega_above_three P3 rp
  obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges (by linarith : 2≤P) bot
  have iv := Theorem6.iv_of_edges fv lo.le hi
  let r := ref P (base P) (idx P)
  have rd : LeastGrid r d := by simpa only [T_eq iv] using rg
  obtain ⟨rr,r2⟩ := exact_omega_reference ih fv v1 lo hi le_rfl rp
  have rP : r<P := (descent_value iv).2.2.2.2
  obtain ⟨s,tail⟩ := omega_exact_tail_height ih r2 rP rr rd
  have other : ¬Bottom P := by
    rintro ⟨v,w,n,iv,e⟩
    have eq : w=S v := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
    subst w
    exact bot ⟨v,n,iv.1,by simpa [Theorem6.edge,TheoremC.edge,S] using e⟩
  obtain ⟨k,g⟩ := least_grid_exists (rp.1 0)
  have step := interior_grid_step (by linarith : 2≤P) other g
  have e : k-1=d := by
    rcases lt_trichotomy (k-1) d with l|e|l
    · exact (rg.2 _ l step.2.1).elim
    · exact e
    · exact (step.2.2 _ l rg.1).elim
  have pg : EnxLimit.Grid P (d+1) := by rw [show d+1=k by omega]; exact g.1
  obtain ⟨yl,yh,ey⟩ := strict_left_tick fv lo hi pg rd.1 (show d+1<d+2 by omega)
  have er : ref (P-bit (d+2)) (base P) (idx P)=r-bit (d+1) := by
    simpa only [show d+2-1=d+1 by omega] using ey
  obtain ⟨p,_,pn,pe⟩ := (tail.2 (d+1) (Nat.lt_succ_self d)).2.2.2
  refine ⟨p,?_ ,?_⟩
  · intro bad
    exact pn (er ▸ rank_push_reference fv ih (p+1) yl yh (by linarith [bit_pos (d+2)]) bad)
  · rw [T_eq iv]
    have hr : (hmax r:ℤ)=2*(d:ℤ)+s+2 := tail.1
    change hmax r=d+p+2
    omega

private theorem finite_height_on_grid {P x : ℚ} {d i : ℕ} (ih : IH P) (x2 : 2≤x) (xp : x<P)
    (gx : EnxLimit.Grid x d) (rx : HasLeftRank i x) (nx : ¬HasLeftRank (i+1) x) :
    hmax x≤d+i+1 := by
  obtain ⟨k,gg⟩ := least_grid_exists rx.fusible
  have kd : k≤d := by by_contra! bad; exact gg.2 _ bad gx
  have kp : 0<k := by
    by_contra! bad
    have g1 : EnxLimit.Grid x (0+1) := gUp gg.1 (by omega)
    have bound := finite_left_rank_coarse_bound g1 x2 nx
    norm_num at bound
    linarith
  have hh := earlier_finite_rank_height_or_exception ih x rx.fusible (by linarith) xp (k-1)
    ((Nat.sub_add_cancel kp).symm ▸ gg.1) (gg.2 _ (by omega)) rx nx
  rcases hh with h|⟨h,_,_⟩ <;> omega

private theorem exact_omega_even_floor_price {P F G A B : ℚ} {d p : ℕ}
    (ih : IH P) (P3 : 3<P) (rank : ExactOmega P) (sp : Split P F G)
    (gA : EnxLimit.Grid A d) (gB : EnxLimit.Grid B (d+1)) (ngB : ¬EnxLimit.Grid B d)
    (A2 : 2≤A) (B2 : 2≤B)
    (Al : A<F) (Au : F<A+bit (d+1)) (Bl : B<G) (Bu : G<B+bit (d+1))
    (floors : Split (P-bit (d+2)) A B)
    (sA : Split P A (B+bit (d+1))) (sB : Split P (A+bit (d+1)) B)
    (no : ¬HasLeftRank (p+1) (P-bit (d+2))) (hh : hmax (T P)=d+p+2) :
    max (hmax F) (hmax G)≤hmax (T P) := by
  let w := d+1
  let U := B+bit w
  let V := A+bit w
  have Ap : A<P := (sA.operand (Or.inl rfl)).2
  have Bp : B<P := (sB.operand (Or.inr rfl)).2
  have Up : U<P := (sA.operand (Or.inr rfl)).2
  have Vp : V<P := (sB.operand (Or.inl rfl)).2
  have fa := floors.left
  have fb := floors.right
  have Aa : ¬InfiniteLeftRank A := by intro h; exact no (h.fuse floors (p+1))
  have Ba : ¬InfiniteLeftRank B := by intro h; exact no (h.fuse floors.swap (p+1))
  obtain ⟨i,ri,ni⟩ := finite_exact_rank fa Aa
  obtain ⟨j,rj,nj⟩ := finite_exact_rank fb Ba
  have budget : i+j≤p := by
    by_contra! over
    exact no (rank_weaken (by omega) (floors.value ▸ ri.fuse rj floors.valid))
  have aFloor := reflection_floor_hmax fa sp.left Al Au
  have bFloor := reflection_floor_hmax fb sp.right Bl Bu
  have la : Limit A := by
    refine ⟨fa,by linarith,?_⟩
    intro succ
    exact RunLow32.not_succ_of_grid (show hmax A=(hmax A-1)+1 by omega)
      (gUp gA (by omega)) succ
  have uFinite : ¬InfiniteLeftRank U := fun h => rank.2 (infinite_left_accumulation_of_split sA la h)
  obtain ⟨nu,noU⟩ := not_forall.mp uFinite
  have heightA := finite_height_on_grid ih A2 Ap gA ri ni
  have heightB : hmax B≤w+j := by
    rcases earlier_finite_rank_height_or_exception ih B fb (by linarith) Bp d gB ngB rj nj with ordinary|⟨h,j2,reach⟩
    · exact ordinary.le
    · exact (uFinite (fun n => reach.right_anchor_all_ranks j2 gB (by simpa only [Nat.add_sub_cancel]) n)).elim
  let α := hmax A-w
  let β := hmax B-w
  have heA : hmax A=w+α := by dsimp [w] at *; unfold α w; omega
  have heB : hmax B=w+β := by unfold β; omega
  have money : α+β≤p := by dsimp only [w] at *; omega
  obtain ⟨m,b,mp,oddB,bp,db,wb,hb,_⟩ :=
    finite_roof_cell_operand ih B2 fb gB Up.le heB noU sp.right Bl Bu
  have total : (V-F)+(U-G)=bit w := by
    dsimp only [U,V,w]
    rw [show bit (d+2)=bit (d+1)/2 from Theorem6.bit_succ (d+1)] at floors
    linarith [sp.value,floors.value]
  by_cases vInf : InfiniteLeftRank V
  · have vExact : ExactOmega V := ⟨vInf,fun acc => rank.2 (acc.fuse sB)⟩
    have bSucc : IsSucc B := by
      by_contra no
      exact rank.2 (infinite_left_accumulation_of_split sB.swap ⟨fb,by linarith,no⟩ vInf)
    have bHeight : hmax B=w := by
      apply le_antisymm
      · by_contra! big
        exact RunLow32.not_succ_of_grid (show hmax B=(hmax B-1)+1 by omega)
          (gUp gB (by omega)) bSucc
      · exact bFloor
    have b1 : b=1 := by
      have pop := pc_rec b
      rw [oddB] at pop
      have zero : pc (b/2)=0 := by unfold β at wb; omega
      have small : b/2=0 := by by_contra! h; exact (Nat.ne_of_gt (pc_pos _ (by omega))) zero
      omega
    have bdef : U-G=bit m := by rw [db,b1]; norm_num [bit]
    have Fval : F=V-(bit w-bit m) := by linarith
    have vGrid : LeastGrid V w := by
      refine ⟨gAdd (gUp gA (by dsimp [w]; omega)) (gPow _ _ le_rfl),?_⟩
      intro k kw vk
      have hg := gSub (gUp vk (by dsimp [w] at kw; omega : k≤d)) gA
      have bad : EnxLimit.Grid (bit (d+1)) d := by convert hg using 1; unfold V w; ring
      exact Splits.not_grid_half d bad
    have v2 : 2<V := by dsimp [V]; linarith [bit_pos w]
    have hpF : hmax F≤hmax V := by
      rw [Fval]
      exact omega_block_price ih v2 Vp vExact vGrid m mp (Fval ▸ sp.left)
    have paid := exact_omega_split_priced ih P3 rank sB vInf
    have capF := hpF.trans ((le_max_left _ _).trans paid)
    have capG : hmax G≤hmax (T P) := by
      have fdef : F=A+bit m := by unfold V at Fval; linarith
      have mm : m≤hmax A+1 := by
        by_contra! big
        have gs : bit m<gapOf A := Theorem6.bit_lt (by omega)
        refine (succ_eq fa).2 F sp.left ⟨Al,?_⟩
        change F<A+gapOf A
        rw [fdef]
        linarith
      have hG : hmax G=m := by rw [b1,pc_one] at hb; unfold β at hb; omega
      dsimp only [w] at *
      omega
    exact max_le capF capG
  · obtain ⟨nv,noV⟩ := not_forall.mp vInf
    obtain ⟨k,a,kp,oddA,ap,da,wa,ha,_⟩ :=
      finite_roof_cell_operand ih A2 fa (gUp gA (Nat.le_succ _)) Vp.le heA noV sp.left Al Au
    have same : k=m := by
      have g1 : EnxLimit.Grid (V-F) k := ⟨a,by simpa only [Int.cast_natCast] using (show V-F=(a:ℚ)/2^k from da)⟩
      have g2 : EnxLimit.Grid (U-G) m := ⟨b,by simpa only [Int.cast_natCast] using (show U-G=(b:ℚ)/2^m from db)⟩
      rcases lt_trichotomy k m with lt|eq|gt
      · exfalso
        have gr : EnxLimit.Grid (U-G) k := by convert gSub (gPow w k kp.le) g1 using 1; linarith
        exact (reflection_earlier_grid_impossible oddB db lt) gr
      · exact eq
      · exfalso
        have gr : EnxLimit.Grid (V-F) m := by convert gSub (gPow w m mp.le) g2 using 1; linarith
        exact (reflection_earlier_grid_impossible oddA da gt) gr
    subst k
    have share : (a:ℚ)/2^m+(b:ℚ)/2^m=bit w := by rw [←da,←db]; exact total
    have cap := complementary_reflected_height_bound mp.le oddA share
      (show α+β+2≤p+2 from by omega) wa wb ha hb
    dsimp only [w] at *
    omega
private theorem exact_omega_high_finer_split {P F G : ℚ} {d : ℕ} (ih : IH P)
    (P3 : 3<P) (rank : ExactOmega P) (rg : LeastGrid (T P) d) (sp : Split P F G)
    (ngF : ¬EnxLimit.Grid F (d+1)) (zF : Z (base P)≤F) (zG : Z (base P)≤G) :
    max (hmax F) (hmax G)≤hmax (T P) := by
  have bot := no_bottom_of_exact_omega_above_three P3 rank
  obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges (by linarith : 2≤P) bot
  have iv := Theorem6.iv_of_edges fv lo.le hi
  let v := base P
  let n := idx P
  let r := ref P v n
  let M := hmax v+1+n
  let w := d+1
  let t := bit w
  change IsFusible v at fv
  have Hv : hmax v≤M := by dsimp only [M]; omega
  have gBase : EnxLimit.Grid v M := Splits.gridF fv Hv
  have rt : r=T P := (T_eq iv).symm
  have gr : EnxLimit.Grid r d := rt.symm ▸ rg.1
  have geo := interior_deficit_geometry lo hi
  change 0<v+1-r ∧ v+1-r<bit M ∧ _ at geo
  have Md : M<d := by
    by_contra! hd
    have gg : EnxLimit.Grid (v+1) M := gAdd gBase (gOne _)
    have step := gStep (gUp gr hd) gg (by linarith [geo.1] : r<v+1)
    change r+bit M≤v+1 at step
    linarith [geo.2.1]
  have Ce : Splits.sj v (n+1)=Z v-bit M := by
    rw [Theorem6.sj_bit,show hmax v+(n+1)=M by dsimp only [M]; omega]
  have gC : EnxLimit.Grid (Splits.sj v (n+1)) d := by
    rw [Ce]
    unfold Z
    rw [Splits.two_gap]
    exact gSub (gAdd (gUp gBase Md.le) (gPow _ _ (Hv.trans Md.le)))
      (gPow _ _ Md.le)
  have eq := (Theorem6.window_fusion lo.le hi).2
  change (Splits.sj v (n+1)+r+1)/2=P at eq
  have sumG : EnxLimit.Grid (F+G) d := by convert gAdd gC gr using 1; linarith [sp.value]
  have sum : F+G=Z v-bit M+r := by rw [Ce] at eq; linarith [sp.value]
  have zF' : Z v≤F := zF
  have zG' : Z v≤G := zG
  have FF : F≤r-bit M := by linarith
  have GG : G≤r-bit M := by linarith
  have tp : 0<t := bit_pos w
  have tg : t≤gapOf v := by
    have mV : hmax v+1≤M := by dsimp only [M]; omega
    exact Theorem6.bit_le (show hmax v+1≤w by dsimp [w]; omega)
  have leg (A B : ℚ) (Al : F-t≤A) (Au : A≤F+t) (Bl : G-t≤B) (Bu : B≤G+t) : |A-B|<1 := by
    unfold Z at zF' zG'
    rw [abs_lt]
    constructor <;> linarith [geo.1,bit_pos M]
  have ngG : ¬EnxLimit.Grid G w := by
    intro gg
    apply ngF
    convert gSub (gUp sumG (by dsimp [w]; omega)) gg using 1
    ring
  obtain ⟨A,gA,Al,Au⟩ := reflection_open_cell_floor ngF
  obtain ⟨B,gB,Bl,Bu⟩ := reflection_open_cell_floor ngG
  change F<A+t at Au
  change G<B+t at Bu
  have A2 : 2≤A := reflection_floor_at_least_two gA (by linarith [(reflection_rank_split_range sp).1]) Au
  have B2 : 2≤B := reflection_floor_at_least_two gB (by linarith [(reflection_rank_split_range sp.swap).1]) Bu
  have fa := Shape.rounded sp.left gA (by linarith)
    (by change A-t<F; linarith) Au
  have fb := Shape.rounded sp.right gB (by linarith)
    (by change B-t<G; linarith) Bu
  have fV := Shape.rounded sp.left (gAdd gA (gPow w w le_rfl)) (by linarith)
    (by change A+t-t<F; linarith) (by change F<A+t+t; linarith)
  have fU := Shape.rounded sp.right (gAdd gB (gPow w w le_rfl)) (by linarith)
    (by change B+t-t<G; linarith) (by change G<B+t+t; linarith)
  have sf := gAdd gA gB
  have sm := gUp sumG (by dsimp [w]; omega : d≤w)
  have bal : F+G=A+B+t := by
    have ll := gStep sf sm (by linarith : A+B<F+G)
    change A+B+t≤F+G at ll
    refine le_antisymm ?_ ll
    by_contra! too
    have suf := gStep (gAdd sf (gPow w w le_rfl)) sm too
    change A+B+t+t≤F+G at suf
    linarith
  have splitA : Split P A (B+t) := ⟨fa,fU,leg _ _ (by linarith) (by linarith)
    (by linarith) (by linarith),by linarith [sp.value]⟩
  have splitB : Split P (A+t) B := ⟨fV,fb,leg _ _ (by linarith) (by linarith)
    (by linarith) (by linarith),by linarith [sp.value]⟩
  have floorPair : Split (P-bit (d+2)) A B := by
    refine ⟨fa,fb,leg _ _ (by linarith) (by linarith) (by linarith) (by linarith),?_⟩
    have et : bit (d+2)=t/2 := Theorem6.bit_succ (d+1)
    linarith [sp.value]
  obtain ⟨p,no,hh⟩ := exact_omega_shift_rank ih P3 rank rg
  rcases reflection_grid_parity_right (show EnxLimit.Grid A (d+1) from gA) with evenA|evenRoofA
  · have oddB : ¬EnxLimit.Grid B d := by
      intro evenB
      have impossible := gSub sumG (gAdd evenA evenB)
      have s : EnxLimit.Grid (bit (d+1)) d := by convert impossible using 1; dsimp [t,w] at bal; linarith
      exact Splits.not_grid_half d s
    exact exact_omega_even_floor_price ih P3 rank sp evenA gB oddB A2 B2 Al Au Bl Bu floorPair splitA splitB no hh
  · have evenB : EnxLimit.Grid B d := by
      convert gSub sumG evenRoofA using 1
      dsimp [t,w] at bal
      linarith
    have oddA : ¬EnxLimit.Grid A d := by
      intro evenA
      have impossible := gSub sumG (gAdd evenA evenB)
      have s : EnxLimit.Grid (bit (d+1)) d := by convert impossible using 1; dsimp [t,w] at bal; linarith
      exact Splits.not_grid_half d s
    simpa only [max_comm] using exact_omega_even_floor_price ih P3 rank sp.swap evenB gA oddA B2 A2
      Bl Bu Al Au floorPair.swap splitB.swap splitA.swap no hh

/-- Only finer splits with two finite-rank operands can obstruct the
canonical height at an exact-omega parent above three. -/
theorem exact_omega_good_iff_fine_finite {P : ℚ} {d : ℕ} (ih : IH P) (P3 : 3<P) (rp : ExactOmega P)
    (rg : LeastGrid (T P) d) : Good P ↔ ∀ a b : ℚ, Split P a b →
      (¬InfiniteLeftRank a) → (¬InfiniteLeftRank b) → (¬EnxLimit.Grid a (d+1)) →
      Z (base P)≤a → Z (base P)≤b → max (hmax a) (hmax b)≤hmax (T P) := by
  constructor
  · intro good a b sp _ _ _ _ _
    have eq := (good _ _ _ (strip_spec (by linarith : 1≤P))).2
    change hmax P=hmax (T P)+1 at eq
    have bound := (Splits.fuse_lb sp.left sp.right sp.valid sp.value.symm).2
    exact max_le (by omega) (by omega)
  · intro fine
    obtain ⟨a,b,sp,_,att⟩ := tallest' (rp.1 0) (by linarith)
    have cap : max (hmax a) (hmax b)≤hmax (T P) := by
      by_cases ra : InfiniteLeftRank a
      · exact exact_omega_split_priced ih P3 rp sp ra
      by_cases rb : InfiniteLeftRank b
      · simpa only [max_comm] using exact_omega_split_priced ih P3 rp sp.swap rb
      by_cases ga : EnxLimit.Grid a (d+1)
      · exact exact_omega_grid_split_priced ih P3 rp rg sp ga
      by_cases za : Z (base P)≤a
      · by_cases zb : Z (base P)≤b
        · exact fine a b sp ra rb ga za zb
        · have low : b<z P := lt_of_not_ge zb
          obtain ⟨hb,ha⟩ := nonHighBounds (rp.1 0) ih (by linarith) sp.swap low
          exact max_le ha hb
      · have low : a<z P := lt_of_not_ge za
        obtain ⟨ha,hb⟩ := nonHighBounds (rp.1 0) ih (by linarith) sp low
        exact max_le ha hb
    exact good_of_upper (rp.1 0) (by linarith) ih (by omega)

/-- The induction step at exact left rank omega above three. -/
theorem good_of_exact_omega {P : ℚ} (ih : IH P) (P3 : 3<P) (rank : ExactOmega P) : Good P := by
  have rt : IsFusible (T P) := membership (rank.1 0) (strip_spec (by linarith : 1≤P)) ih
  obtain ⟨d,rg⟩ := least_grid_exists rt
  exact (exact_omega_good_iff_fine_finite ih P3 rank rg).mpr
    (fun _ _ sp _ _ ng za zb => exact_omega_high_finer_split ih P3 rank rg sp ng za zb)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_split_priced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_good_iff_tallest_infinite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_unbounded
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_first_fine_split_priced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_grid_split_priced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_good_iff_fine_finite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_omega
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_exact_omega_closest_tick_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_exact_omega_finer_tick_rank
