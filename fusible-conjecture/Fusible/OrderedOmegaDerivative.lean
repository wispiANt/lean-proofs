module

public import Fusible.FiniteOmegaDerivative

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section

/-- The occupied bases at or above one, ordered by their rational values. -/
abbrev OmegaBase := {v : ℚ // IsFusible v ∧ 1≤v}

theorem omegaBase_wellFounded : WellFounded (fun (a b : OmegaBase) => a.val<b.val) :=
  InvImage.wf (fun b : OmegaBase => (⟨b.val,b.property.1⟩ : {x : ℚ // IsFusible x})) wellFounded_lt

local instance : WellFoundedRelation OmegaBase where
  rel := fun a b => a.val<b.val
  wf := omegaBase_wellFounded

def omegaBaseOne : OmegaBase := ⟨1,R2.one_fus,le_rfl⟩

/-- The immediate successor of a base in the occupied order. -/
def omegaBaseSucc (b : OmegaBase) : OmegaBase :=
  ⟨S b.val,(succ_eq b.2.1).1,b.2.2.trans (le_add_of_nonneg_right (gapOf_pos _).le)⟩

private theorem omegaBase_lt_succ (b : OmegaBase) : b.val<(omegaBaseSucc b).val :=
  lt_add_of_pos_right _ (gapOf_pos _)

/-- At stage b the point belongs to Ω and is approached from below by
points of every earlier stage in the occupied base order. -/
def OrderedOmegaDerivative (b : OmegaBase) (x : ℚ) : Prop :=
  InfiniteLeftRank x ∧
    ∀ a : OmegaBase, a.val<b.val → ∀ t<x,
      ∃ y, t<y ∧ y<x ∧ OrderedOmegaDerivative a y
termination_by b
decreasing_by assumption

theorem orderedOmegaDerivative_spec (b : OmegaBase) (x : ℚ) :
    OrderedOmegaDerivative b x ↔ InfiniteLeftRank x ∧
      ∀ a : OmegaBase, a.val<b.val → ∀ t<x,
        ∃ y, t<y ∧ y<x ∧ OrderedOmegaDerivative a y := by
  rw [OrderedOmegaDerivative]

theorem OrderedOmegaDerivative.infinite {b : OmegaBase} {x : ℚ} (r : OrderedOmegaDerivative b x) :
    InfiniteLeftRank x := ((orderedOmegaDerivative_spec b x).mp r).1

theorem OrderedOmegaDerivative.cofinal {b : OmegaBase} {x : ℚ} (r : OrderedOmegaDerivative b x)
    {a : OmegaBase} (lt : a.val<b.val) : ∀ t<x,
    ∃ y, t<y ∧ y<x ∧ OrderedOmegaDerivative a y :=
  ((orderedOmegaDerivative_spec b x).mp r).2 a lt

theorem OrderedOmegaDerivative.mono {a b : OmegaBase} {x : ℚ} (r : OrderedOmegaDerivative b x)
    (ab : a.val≤b.val) : OrderedOmegaDerivative a x :=
  (orderedOmegaDerivative_spec a x).mpr ⟨r.infinite,fun _ h => r.cofinal (h.trans_le ab)⟩

theorem orderedOmegaDerivative_one_iff (x : ℚ) :
    OrderedOmegaDerivative omegaBaseOne x ↔ InfiniteLeftRank x := by
  refine ⟨OrderedOmegaDerivative.infinite,fun r => (orderedOmegaDerivative_spec _ _).mpr ⟨r,?_⟩⟩
  intro a alt
  exact (not_lt_of_ge a.2.2 alt).elim

private theorem omega_left_limit {x : ℚ} (fx : IsFusible x)
    (near : ∀ t<x, ∃ y, t<y ∧ y<x ∧ InfiniteLeftRank y) : InfiniteLeftRank x := by
  intro i
  cases i with
  | zero => exact fx
  | succ i =>
    refine ⟨fx,?_⟩
    intro t tx
    obtain ⟨y,lo,hi,ry⟩ := near t tx
    exact ⟨y,lo,hi,ry i⟩

/-- The stage at the immediate next occupied base is the ordinary left
derivative of the preceding stage, relative to occupied points. -/
theorem orderedOmegaDerivative_succ_iff (b : OmegaBase) (x : ℚ) :
    OrderedOmegaDerivative (omegaBaseSucc b) x ↔
      IsFusible x ∧ ∀ t<x, ∃ y, t<y ∧ y<x ∧ OrderedOmegaDerivative b y := by
  constructor
  · intro r
    exact ⟨r.infinite 0,r.cofinal (omegaBase_lt_succ b)⟩
  · rintro ⟨fx,near⟩
    refine (orderedOmegaDerivative_spec _ _).mpr ⟨omega_left_limit fx ?_,?_⟩
    · intro t tx
      obtain ⟨y,lo,hi,ry⟩ := near t tx
      exact ⟨y,lo,hi,ry.infinite⟩
    · intro a al t tx
      have ab : a.val≤b.val := le_of_not_gt (fun ba => (succ_eq b.2.1).2 a.val a.2.1 ⟨ba,al⟩)
      obtain ⟨y,lo,hi,ry⟩ := near t tx
      exact ⟨y,lo,hi,ry.mono ab⟩

/-- Above the first base, a limit base gives the intersection of its
earlier stages. -/
theorem orderedOmegaDerivative_limit_iff (b : OmegaBase) (b1 : 1<b.val) (lim : Limit b.val)
    (x : ℚ) : OrderedOmegaDerivative b x ↔
      ∀ a : OmegaBase, a.val<b.val → OrderedOmegaDerivative a x := by
  constructor
  · exact fun r _ a => r.mono a.le
  · intro r
    refine (orderedOmegaDerivative_spec _ _).mpr ⟨(r omegaBaseOne b1).infinite,?_⟩
    intro a ab
    have upper : (omegaBaseSucc a).val≤b.val :=
      le_of_not_gt (fun lt => (succ_eq a.2.1).2 b.val b.2.1 ⟨ab,lt⟩)
    have strict := lt_of_le_of_ne upper (fun eq => lim.2.2 ⟨a.val,a.2.1,eq.symm⟩)
    exact (r (omegaBaseSucc a) strict).cofinal (omegaBase_lt_succ a)

/-- Legal fusion with an occupied mate preserves each ordered stage. -/
theorem OrderedOmegaDerivative.fuse {b : OmegaBase} {x a c : ℚ}
    (r : OrderedOmegaDerivative b a) (sp : Split x a c) : OrderedOmegaDerivative b x := by
  induction b using omegaBase_wellFounded.induction generalizing x a c with
  | h b rec =>
    refine (orderedOmegaDerivative_spec b x).mpr ⟨r.infinite.fuse sp,?_⟩
    intro j jb t tx
    have near (u : ℚ) (ua : u<a) : ∃ z, u<z ∧ z<a ∧ IsFusible z ∧ OrderedOmegaDerivative j z := by
      obtain ⟨z,lo,hi,rz⟩ := r.cofinal jb u ua
      exact ⟨z,lo,hi,rz.infinite 0,rz⟩
    obtain ⟨z,y,lo,hi,sy,rz⟩ := omega_fuse_left_approximation sp tx near
    exact ⟨y,lo,hi,rec j jb rz sy⟩

/-- Every occupied base at or above b gives stage b at its translate by one. -/
theorem orderedOmegaDerivative_translate (b : OmegaBase) {v : ℚ} (fv : IsFusible v)
    (bv : b.val≤v) : OrderedOmegaDerivative b (v+1) := by
  induction b using omegaBase_wellFounded.induction generalizing v with
  | h b rec =>
    refine (orderedOmegaDerivative_spec b (v+1)).mpr
      ⟨add_one_every_left_rank fv (b.2.2.trans bv),?_⟩
    intro a ab
    have av := lt_of_lt_of_le ab bv
    by_cases sv : IsSucc v
    · obtain ⟨p,fp,e⟩ := sv
      have ap : a.val≤p := le_of_not_gt (fun pa =>
        (succ_eq fp).2 a.val a.2.1 ⟨pa,e ▸ av⟩)
      have rp := rec a ab fp ap
      obtain ⟨sp,lim⟩ := omega_translate_as_limit_fusion fp
      rw [e]
      intro t tx
      have near (u : ℚ) (ua : u<Z p) : ∃ z, u<z ∧ z<Z p ∧ IsFusible z ∧ True := by
        obtain ⟨z,lo,hi,fz⟩ := (Limit.hasLeftRank lim).2 u ua
        exact ⟨z,lo,hi,fz,trivial⟩
      obtain ⟨_,y,lo,hi,sy,_⟩ := omega_fuse_left_approximation sp tx near
      exact ⟨y,lo,hi,rp.fuse sy.swap⟩
    · intro t tx
      have lv : Limit v := ⟨fv,by linarith [b.2.2],sv⟩
      obtain ⟨p,lo,hi,fp⟩ := (Limit.hasLeftRank lv).2 (max a.val (t-1)) (max_lt av (by linarith))
      have ap := (le_max_left a.val (t-1)).trans_lt lo
      have tp := (le_max_right a.val (t-1)).trans_lt lo
      exact ⟨p+1,by linarith,by linarith,rec a ab fp ap.le⟩

/-- Every window bottom over an occupied base at or above b belongs to b. -/
theorem orderedOmegaDerivative_bottom (b : OmegaBase) (n : ℕ) {v : ℚ} (fv : IsFusible v)
    (bv : b.val≤v) : OrderedOmegaDerivative b (Theorem6.edge v n) := by
  have rank := orderedOmegaDerivative_translate b fv bv
  cases n with
  | zero => simpa only [Theorem6.edge_zero] using rank
  | succ n => exact rank.fuse (omega_bottom_translate_split fv n)

private theorem ordered_omega_reference_affine (v x y : ℚ) (n : ℕ) :
    ref y v n=ref x v n+2*(y-x) := by unfold ref partner; ring

/-- Every ordered stage transports across a strict chart under smaller
Good. Reverse transport uses only the inverse window. -/
theorem orderedOmegaDerivative_window_iff (b : OmegaBase) {P v x : ℚ} {n : ℕ}
    (ih : IH P) (fv : IsFusible v) (lo : Theorem6.edge v n<x)
    (hi : x<Theorem6.edge v (n+1)) (xp : x≤P) :
    OrderedOmegaDerivative b x ↔ OrderedOmegaDerivative b (ref x v n) := by
  induction b using omegaBase_wellFounded.induction generalizing x with
  | h b rec =>
    constructor
    · intro r
      refine (orderedOmegaDerivative_spec _ _).mpr
        ⟨fun i => rank_push_reference fv ih i lo hi xp (r.infinite i),?_⟩
      intro a ab t tr
      let cut := max (Theorem6.edge v n) (x+(t-ref x v n)/2)
      obtain ⟨y,yl,yh,ry⟩ := r.cofinal ab cut (max_lt lo (by linarith))
      have wy := (le_max_left (Theorem6.edge v n) (x+(t-ref x v n)/2)).trans_lt yl
      have sy := (le_max_right (Theorem6.edge v n) (x+(t-ref x v n)/2)).trans_lt yl
      have eq := ordered_omega_reference_affine v x y n
      exact ⟨ref y v n,by linarith,by linarith,(rec a ab wy (yh.trans hi) (yh.le.trans xp)).mp ry⟩
    · intro r
      refine (orderedOmegaDerivative_spec _ _).mpr
        ⟨fun i => rank_pull_reference fv i lo hi (r.infinite i),?_⟩
      intro a ab t tx
      let cutoff := max t (Theorem6.edge v n)
      have aff := ordered_omega_reference_affine v x cutoff n
      have cu : cutoff<x := max_lt tx lo
      obtain ⟨y,yl,yh,ry⟩ := r.cofinal ab (ref cutoff v n) (by linarith)
      let z := x+(y-ref x v n)/2
      have eq : ref z v n=y := by rw [ordered_omega_reference_affine v x z n]; dsimp [z]; ring
      have cz : cutoff<z := by dsimp [z]; linarith
      have zx : z<x := by dsimp [z]; linarith
      have zl := (le_max_right t (Theorem6.edge v n)).trans_lt cz
      exact ⟨z,(le_max_left t (Theorem6.edge v n)).trans_lt cz,zx,
        (rec a ab zl (zx.trans hi) (zx.le.trans xp)).mpr (eq.symm ▸ ry)⟩

private theorem chart_approaching_in_gap {v x : ℚ} (fv : IsFusible v)
    (left : v+1<x) (right : x<S v+1) :
    ∃ n, Theorem6.edge v n<x ∧ x≤Theorem6.edge v (n+1) := by
  have x1 : 1≤x := by linarith [fv.nonneg]
  have bs : base x=v := by
    have spec := base_spec x1
    apply le_antisymm _ (spec.2.2 v fv (by linarith))
    by_contra! above
    change x<v+gapOf v+1 at right
    exact (succ_eq fv).2 _ spec.1 ⟨above,by
      change base x<v+gapOf v
      linarith [spec.2.1]⟩
  have iv : InIv v (S v) x (idx x) := by simpa only [bs] using strip_spec x1
  have lo : Theorem6.edge v (idx x)≤x := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : x<Theorem6.edge v (idx x+1) := by
    simpa [Theorem6.edge,Theorem6.S,add_sub_cancel_left] using iv.2.2.2.2.2
  rcases lo.eq_or_lt with atEdge|inside
  · cases i : idx x with
    | zero =>
      rw [i,Theorem6.edge_zero] at atEdge
      exact ((ne_of_lt left) atEdge).elim
    | succ n =>
      rw [i] at atEdge
      exact ⟨n,atEdge ▸ Theorem6.edge_strict v (Nat.lt_succ_self n),atEdge.ge⟩
  · exact ⟨idx x,inside,hi.le⟩

/-- Under smaller Good, the translate of index b is the first point of b. -/
theorem orderedOmegaDerivative_first (b : OmegaBase) {x : ℚ} (ih : IH x)
    (r : OrderedOmegaDerivative b x) : b.val+1≤x := by
  induction b using omegaBase_wellFounded.induction generalizing x with
  | h b rec =>
    by_cases first : b.val=1
    · rw [first]
      simpa only [one_add_one_eq_two] using infinite_left_rank_ge_two r.infinite
    by_contra! short
    have bgt : 1<b.val := lt_of_le_of_ne b.2.2 (Ne.symm first)
    by_cases sb : IsSucc b.val
    · obtain ⟨p,fp,e⟩ := sb
      have l1 : Limit (1:ℚ) := by simpa using Theorem6.add_one_limit IsFusible.zero
      have p1 : 1≤p := Theorem6.limit_le_pred l1 fp (by
        change 1≤p+gapOf p
        rw [←e]
        exact b.2.2)
      let a : OmegaBase := ⟨p,fp,p1⟩
      have ab : a.val<b.val := by rw [e]; exact omegaBase_lt_succ a
      have left : p+1<x := by
        obtain ⟨y,_,yx,ry⟩ := r.cofinal ab (x-1) (by linarith)
        exact (rec a ab (fun t ft ty => ih t ft (ty.trans yx)) ry).trans_lt yx
      obtain ⟨n,lo,hi⟩ := chart_approaching_in_gap fp left (by
        change x<p+gapOf p+1
        rwa [←e])
      obtain ⟨y,yl,yx,ry⟩ := r.cofinal ab _ lo
      have yh := yx.trans_le hi
      have rr := (orderedOmegaDerivative_window_iff a ih fp yl yh yx.le).mp ry
      have geo := interior_deficit_geometry yl yh
      have refLt : ref y p n<p+1 := by linarith [geo.1]
      have refLtX := refLt.trans left
      exact (not_lt_of_ge (rec a ab (fun t ft hr => ih t ft (hr.trans refLtX)) rr)) refLt
    · have lim : Limit b.val := ⟨b.2.1,by linarith,sb⟩
      obtain ⟨p,pl,pb,fp⟩ := (Limit.hasLeftRank lim).2 (max 1 (x-1))
        (max_lt bgt (by linarith))
      let a : OmegaBase := ⟨p,fp,((le_max_left 1 (x-1)).trans_lt pl).le⟩
      obtain ⟨y,_,yx,ry⟩ := r.cofinal (show a.val<b.val from pb) (x-1) (by linarith)
      have ay := rec a pb (fun t ft ty => ih t ft (ty.trans yx)) ry
      have px := (le_max_right 1 (x-1)).trans_lt pl
      change p+1≤y at ay
      linarith

/-- Under smaller Good the ordered stage of a bottom is bounded exactly
by the occupied base of that window. -/
theorem orderedOmegaDerivative_bottom_iff (b : OmegaBase) (n : ℕ) {v : ℚ}
    (fv : IsFusible v) (ih : IH (Theorem6.edge v n)) :
    OrderedOmegaDerivative b (Theorem6.edge v n) ↔ b.val≤v := by
  refine ⟨?_,orderedOmegaDerivative_bottom b n fv⟩
  intro r
  by_contra! vb
  have sb : S v≤b.val :=
    le_of_not_gt (fun lt => (succ_eq fv).2 b.val b.2.1 ⟨vb,lt⟩)
  have up : Theorem6.edge v n<S v+1 :=
    sub_lt_self _ (div_pos (gapOf_pos v) (by positivity))
  linarith [orderedOmegaDerivative_first b ih r]

/-- Exact stage b means that the next occupied index is absent. -/
def ExactOrderedOmegaDerivative (b : OmegaBase) (x : ℚ) : Prop :=
  OrderedOmegaDerivative b x ∧ ¬OrderedOmegaDerivative (omegaBaseSucc b) x

theorem exact_orderedOmegaDerivative_bottom_iff (b : OmegaBase) (n : ℕ) {v : ℚ}
    (fv : IsFusible v) (ih : IH (Theorem6.edge v n)) :
    ExactOrderedOmegaDerivative b (Theorem6.edge v n) ↔ v=b.val := by
  rw [ExactOrderedOmegaDerivative,orderedOmegaDerivative_bottom_iff b n fv ih,
    orderedOmegaDerivative_bottom_iff (omegaBaseSucc b) n fv ih]
  constructor
  · rintro ⟨low,up⟩
    exact le_antisymm (le_of_not_gt (fun gt => (succ_eq b.2.1).2 v fv ⟨gt,lt_of_not_ge up⟩)) low
  · intro e
    exact ⟨e.ge,by rw [e]; exact not_le_of_gt (omegaBase_lt_succ b)⟩

/-- Under smaller Good every Ω point has a maximal occupied stage.
Its stage profile agrees with that of the bottom reached by canonical descent. -/
theorem orderedOmegaDerivative_profile_exists {x : ℚ} (ih : IH x) (rank : InfiniteLeftRank x) :
    ∃ v : OmegaBase, ∀ b : OmegaBase, OrderedOmegaDerivative b x ↔ b.val≤v.val := by
  suffices main : ∀ x : {q : ℚ // IsFusible q}, IH x.val → InfiniteLeftRank x.val →
      ∃ v : OmegaBase, ∀ b : OmegaBase, OrderedOmegaDerivative b x.val ↔ b.val≤v.val by
    exact main ⟨x,rank 0⟩ ih rank
  intro x
  induction x using wellFounded_lt.induction with
  | h x rec =>
    intro ih rank
    have x2 := infinite_left_rank_ge_two rank
    by_cases bot : Theorem6.Bottom x.val
    · obtain ⟨v,n,fv,eq⟩ := bot
      have v1 : 1≤v := by
        by_contra! small
        have sv : S v≤1 := le_of_not_gt (fun above => (succ_eq fv).2 1 R2.one_fus ⟨small,above⟩)
        have val : x.val=S v+1-gapOf v/2^n := eq
        have pos : 0<gapOf v/2^n := div_pos (gapOf_pos v) (by positivity)
        linarith
      refine ⟨⟨v,fv,v1⟩,fun b => ?_⟩
      rw [eq]
      exact orderedOmegaDerivative_bottom_iff b n fv (eq ▸ ih)
    · obtain ⟨fv,v1,lo,hi⟩ := strict_canonical_edges x2 bot
      let r := ref x.val (base x.val) (idx x.val)
      have rRank : InfiniteLeftRank r := fun i => rank_push_reference fv ih i lo hi le_rfl (rank i)
      have rlt : r<x.val := (Theorem6.Interior.step fv (by linarith) lo hi).descends
      obtain ⟨v,hv⟩ := rec ⟨r,rRank 0⟩ rlt (fun y fy yr => ih y fy (yr.trans rlt)) rRank
      exact ⟨v,fun b => (orderedOmegaDerivative_window_iff b ih fv lo hi le_rfl).trans (hv b)⟩

/-- The natural indices are the successor iterates of the first base. -/
def orderedOmegaFiniteBase (k : ℕ) : OmegaBase :=
  ⟨omegaSeedBase k,omegaSeedBase_fusible k,omegaSeedBase_one_le k⟩

theorem orderedOmegaDerivative_finite_iff (k : ℕ) (x : ℚ) :
    OrderedOmegaDerivative (orderedOmegaFiniteBase k) x ↔ OmegaDerivative k x := by
  induction k generalizing x with
  | zero => exact orderedOmegaDerivative_one_iff x
  | succ k rec =>
    change OrderedOmegaDerivative (omegaBaseSucc (orderedOmegaFiniteBase k)) x ↔ _
    rw [orderedOmegaDerivative_succ_iff]
    simp only [rec,OmegaDerivative]

theorem five_fourths_limit : Limit (5/4:ℚ) := by
  convert SE1.runlim_ns R2.one_fus using 1
  norm_num [R2.gapOf_one]

/-- The first limit stage is indexed by the ordinary limit 5/4. -/
def omegaBaseFirstLimit : OmegaBase := ⟨5/4,five_fourths_limit.1,by norm_num⟩

/-- The occupied stages before the first limit are exactly the finite stages. -/
theorem omegaBase_lt_firstLimit_iff_finite (b : OmegaBase) :
    b.val<omegaBaseFirstLimit.val ↔ ∃ k, b=orderedOmegaFiniteBase k := by
  constructor
  · intro lt
    change b.val<(5/4:ℚ) at lt
    obtain ⟨m,e⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr lt) (show (1/2:ℚ)<1 by norm_num)
    have small : bit m<5/4-b.val := by simpa only [one_div_pow,bit] using e
    have upper : b.val≤omegaSeedBase m := by
      rw [omegaSeedBase_value]
      linarith [Theorem6.bit_le (show m≤m+2 by omega)]
    have hit (n : ℕ) : b.val≤omegaSeedBase n → ∃ k, b=orderedOmegaFiniteBase k := by
      induction n with
      | zero =>
        intro le
        exact ⟨0,Subtype.ext (le_antisymm le b.2.2)⟩
      | succ n rec =>
        intro le
        rcases le.eq_or_lt with eq|lt
        · exact ⟨n+1,Subtype.ext eq⟩
        · apply rec
          by_contra! above
          exact (succ_eq (omegaSeedBase_fusible n)).2 b.val b.2.1 ⟨above,lt⟩
    exact hit m upper
  · rintro ⟨k,rfl⟩
    change omegaSeedBase k<5/4
    rw [omegaSeedBase_value]
    linarith [Theorem6.bit_pos (k+2)]

/-- Membership at the first limit stage is membership in every finite
Ω derivative. -/
theorem orderedOmegaDerivative_first_limit_iff (x : ℚ) :
    OrderedOmegaDerivative omegaBaseFirstLimit x ↔ ∀ k, OmegaDerivative k x := by
  constructor
  · intro r k
    apply (orderedOmegaDerivative_finite_iff k x).mp
    apply r.mono
    change omegaSeedBase k≤5/4
    rw [omegaSeedBase_value]
    linarith [Theorem6.bit_pos (k+2)]
  · intro all
    apply (orderedOmegaDerivative_limit_iff omegaBaseFirstLimit (by norm_num [omegaBaseFirstLimit])
      five_fourths_limit x).mpr
    intro a ab
    obtain ⟨k,rfl⟩ := (omegaBase_lt_firstLimit_iff_finite a).mp ab
    exact (orderedOmegaDerivative_finite_iff k x).mpr (all k)

private theorem occupied_right_gap_real (x : ℝ) :
    ∃ u>x, ∀ q : ℚ, IsFusible q → (q:ℝ)<u → ¬x<(q:ℝ) := by
  classical
  let A : Set ℚ := {q | IsFusible q ∧ x<(q:ℝ)}
  have wf : A.IsWF := isWF_fusible.mono (fun _ h => h.1)
  by_cases nonempty : A.Nonempty
  · exact ⟨(wf.min nonempty:ℝ),(wf.min_mem nonempty).2,fun q fq qu xq =>
      wf.not_lt_min nonempty (show q∈A from ⟨fq,xq⟩) (by exact_mod_cast qu)⟩
  · exact ⟨x+1,by linarith,fun q fq _ xq => nonempty ⟨q,fq,xq⟩⟩

/-- On the real line, each successor stage is the ordinary derived set
of the preceding stage. The right side is its punctured-neighborhood
characterization and allows arbitrary real candidate accumulation points. -/
theorem orderedOmegaDerivative_succ_real_accumulation_iff (b : OmegaBase) (x : ℝ) :
    (∃ q : ℚ, OrderedOmegaDerivative (omegaBaseSucc b) q ∧ (q:ℝ)=x) ↔
      ∀ ε>0, ∃ q : ℚ, OrderedOmegaDerivative b q ∧ 0 < |(q:ℝ)-x| ∧ |(q:ℝ)-x|<ε := by
  constructor
  · rintro ⟨q,rq,rfl⟩ ε pos
    obtain ⟨t,low,up⟩ := exists_rat_btwn (show (q:ℝ)-ε<(q:ℝ) by linarith)
    obtain ⟨y,ty,yq,ry⟩ := rq.cofinal (omegaBase_lt_succ b) t (by exact_mod_cast up)
    have ty' : (t:ℝ)<(y:ℝ) := by exact_mod_cast ty
    have yq' : (y:ℝ)<(q:ℝ) := by exact_mod_cast yq
    exact ⟨y,ry,by rw [abs_of_neg (sub_neg.mpr yq')]; linarith,
      by rw [abs_of_neg (sub_neg.mpr yq')]; linarith⟩
  · intro near
    obtain ⟨u,xu,noright⟩ := occupied_right_gap_real x
    have left (ε : ℝ) (pos : 0<ε) : ∃ q : ℚ, OrderedOmegaDerivative b q ∧
        x-ε<(q:ℝ) ∧ (q:ℝ)<x := by
      obtain ⟨q,rq,ne,qn⟩ := near (min ε (u-x)) (lt_min pos (sub_pos.mpr xu))
      have qu : (q:ℝ)<u := by
        have qn' := qn.trans_le (min_le_right _ _)
        linarith [le_abs_self ((q:ℝ)-x)]
      have qx : (q:ℝ)<x := by
        refine lt_of_le_of_ne (le_of_not_gt (noright q (rq.infinite 0) qu)) ?_
        intro e
        simp [e] at ne
      refine ⟨q,rq,?_,qx⟩
      have short := qn.trans_le (min_le_left _ _)
      rw [abs_of_neg (sub_neg.mpr qx)] at short
      linarith
    have ll : LeftLim x := by
      intro ε pos
      obtain ⟨q,rq,lo,hi⟩ := left ε pos
      exact ⟨q,rq.infinite 0,lo,hi⟩
    obtain ⟨q,fq,eq⟩ := closed ll
    refine ⟨q,(orderedOmegaDerivative_succ_iff b q).mpr ⟨fq,?_⟩,eq⟩
    intro t tq
    have castLt : (t:ℝ)<(q:ℝ) := by exact_mod_cast tq
    obtain ⟨y,ry,yl,yh⟩ := left (x-(t:ℝ)) (by rw [←eq]; linarith)
    rw [show x-(x-(t:ℝ))=(t:ℝ) by ring] at yl
    rw [←eq] at yh
    exact ⟨y,by exact_mod_cast yl,by exact_mod_cast yh,ry⟩

/-- On the real line a noninitial limit stage is the intersection of the
earlier stages, including at irrational candidates. -/
theorem orderedOmegaDerivative_limit_real_iff (b : OmegaBase) (b1 : 1<b.val)
    (lim : Limit b.val) (x : ℝ) :
    (∃ q : ℚ, OrderedOmegaDerivative b q ∧ (q:ℝ)=x) ↔
      ∀ a : OmegaBase, a.val<b.val → ∃ q : ℚ, OrderedOmegaDerivative a q ∧ (q:ℝ)=x := by
  constructor
  · rintro ⟨q,rq,eq⟩ a ab
    exact ⟨q,rq.mono ab.le,eq⟩
  · intro all
    obtain ⟨q,_,eq⟩ := all omegaBaseOne b1
    refine ⟨q,(orderedOmegaDerivative_limit_iff b b1 lim q).mpr ?_,eq⟩
    intro a ab
    obtain ⟨r,rr,er⟩ := all a ab
    exact Rat.cast_injective (er.trans eq.symm) ▸ rr

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_succ_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_limit_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_window_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_first
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_orderedOmegaDerivative_bottom_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_profile_exists
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.omegaBase_lt_firstLimit_iff_finite
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_first_limit_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_succ_real_accumulation_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.orderedOmegaDerivative_limit_real_iff
