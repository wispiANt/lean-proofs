module

public import EH26.Finish83

/-! The result in textbook terms: points of R × R, a strict separating line
for convex position, and one constant for the limit and for the program. -/

@[expose] public section
noncomputable section
namespace EH26.Plane83
open EH26 EH26.Geo EH26.Geo.RealPlane EH26.Sweep.Scalar.Field.Uni Erdos838.Geometry
open Erdos838.Extraction.Plane

/-- The plane. -/
abbrev P2 := R × R
def sx (p : Pt) : Seq := ⟨fun n => (p.atN n).x,p.cx⟩
def sy (p : Pt) : Seq := ⟨fun n => (p.atN n).y,p.cy⟩
def X (p : Pt) : R := R.ofSeq (sx p)
def Y (p : Pt) : R := R.ofSeq (sy p)
def coord (p : Pt) : P2 := (X p,Y p)

/-- Every listed point is strictly separated from the others by a line. -/
def ConvexPos (ys : List P2) :=
  ∀ p ∈ ys, ∃ a b : R, ∀ q ∈ ys, q ≠ p → 0 < a*(q.1-p.1) + b*(q.2-p.2)

/-- Twice the signed area of a triangle. -/
def turn (a b c : P2) := (b.1-a.1)*(c.2-b.2) - (b.2-a.2)*(c.1-b.1)

theorem left_iff (p q : Pt) : Left p q ↔ X p < X q := Iff.rfl

def sA (w : Direction) : Seq := ⟨w.A,w.ca⟩
def sB (w : Direction) : Seq := ⟨w.B,w.cb⟩
theorem exposes_iff (w : Direction) (p q : Pt) :
    Pos (fun n => w.eval p n (sample n q)) ↔
      0 < R.ofSeq (sA w)*(X q-X p) + R.ofSeq (sB w)*(Y q-Y p) := by
  change _ ↔ 0 < R.ofSeq (((sA w).mul ((sx q).add (sx p).neg)).add
    ((sB w).mul ((sy q).add (sy p).neg)))
  rw [R.pos_seq]
  simp only [Direction.eval,Rat.sub_eq_add_neg]
  rfl

theorem cup_iff (p q r : Pt) :
    Sign .cup p q r ↔ 0 < turn (coord p) (coord q) (coord r) := by
  change _ ↔ 0 < R.ofSeq ((((sx q).add (sx p).neg).mul ((sy r).add (sy q).neg)).add
    (((sy q).add (sy p).neg).mul ((sx r).add (sx q).neg)).neg)
  rw [R.pos_seq]
  simp only [Sign,signed,det,Rat.sub_eq_add_neg]
  rfl

theorem cap_iff (p q r : Pt) :
    Sign .cap p q r ↔ turn (coord p) (coord q) (coord r) < 0 := by
  have : Sign .cap p q r ↔ 0 < -turn (coord p) (coord q) (coord r) := by
    change _ ↔ 0 < R.ofSeq ((((sx q).add (sx p).neg).mul ((sy r).add (sy q).neg)).add
      (((sy q).add (sy p).neg).mul ((sx r).add (sx q).neg)).neg).neg
    rw [R.pos_seq]
    simp only [Sign,signed,det,Rat.sub_eq_add_neg]
    rfl
  rw [this]; constructor <;> intro h <;> grind

theorem coord_inj {xs : List Pt} (v : RealPlane.Valid xs) {p q : Pt} (hp : p ∈ xs) (hq : q ∈ xs)
    (e : coord p = coord q) : p = q := by
  apply Classical.byContradiction
  intro ne
  have x : X p = X q := congrArg Prod.fst e
  rcases v.order.compare hp hq ne with l|l
  · have := (left_iff p q).mp l; grind
  · have := (left_iff q p).mp l; grind

theorem convex_iff {xs : List Pt} (v : RealPlane.Valid xs) : Extreme xs ↔ ConvexPos (xs.map coord) := by
  constructor
  · intro h a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,e⟩ := (exposed_iff v hp).mpr (h p hp)
    refine ⟨R.ofSeq (sA w),R.ofSeq (sB w),fun b hb ne => ?_⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact (exposes_iff w p q).mp (e q hq (fun t => ne (congrArg _ t)))
  · intro h p hp
    obtain ⟨a,b,e⟩ := h _ (List.mem_map_of_mem hp)
    obtain ⟨u,rfl⟩ := R.rep a
    obtain ⟨t,rfl⟩ := R.rep b
    refine (exposed_iff v hp).mp ⟨⟨u.val,t.val,u.ok,t.ok⟩,fun q hq ne => ?_⟩
    exact (exposes_iff _ p q).mpr
      (e _ (List.mem_map_of_mem hq) (fun z => ne (coord_inj v hq hp z)))

open Classical in
/-- Number of subsets in convex position, the empty one included. -/
def number (ps : List P2) := ((subsets ps).filter fun ys => decide (ConvexPos ys)).length

theorem lift_point (p : P2) : ∃ q : Pt, coord q = p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨a,rfl⟩ := R.rep x
  obtain ⟨b,rfl⟩ := R.rep y
  exact ⟨⟨fun n => ⟨a.val n,b.val n⟩,a.ok,b.ok⟩,rfl⟩

/-- L is the binary logarithm on positive integers. -/
def IsLog2 (L : Nat → R) :=
  ∀ n p q : Nat, 0 < n → 0 < q →
    (2^p ≤ n^q → R.rat ((p:Rat)/q) ≤ L n) ∧ (n^q ≤ 2^p → L n ≤ R.rat ((p:Rat)/q))

theorem binary_isLog2 : IsLog2 Joint.binary := fun _ _ _ hn hq =>
  ⟨Joint.lower_binary hn hq,Joint.upper_binary hn hq⟩

private theorem not_less {L M : Nat → R} (h : IsLog2 L) (k : IsLog2 M) {n : Nat} (hn : 0 < n) :
    ¬ L n < M n := by
  intro lt
  obtain ⟨q,a,b⟩ := R.dense lt
  have z := (h n 0 1 hn (by decide)).1 (by simp; omega)
  have q0 : (0:Rat) < q := by
    apply (R.lt_rat 0 q).mp
    have e : R.rat (((0:Nat):Rat)/(1:Nat)) = R.rat 0 := congrArg R.rat (by decide +kernel)
    rw [e] at z
    grind
  have np : (0:Int) < q.num := by
    have := (Rat.lt_iff 0 q).mp q0
    simpa using this
  have e : ((q.num.toNat:Nat):Rat)/(q.den:Nat) = q := by
    have t : ((q.num.toNat:Nat):Int) = q.num := Int.toNat_of_nonneg (Int.le_of_lt np)
    rw [← Rat.intCast_natCast,t]
    have m := Rat.divInt_eq_div q.num q.den
    rw [q.num_divInt_den,Rat.intCast_natCast] at m
    exact m.symm
  have dp : 0 < q.den := q.den_pos
  rcases Nat.le_total (2^q.num.toNat) (n^q.den) with u|u
  · have v := (h n _ _ hn dp).1 u
    rw [e] at v
    grind
  · have v := (k n _ _ hn dp).2 u
    rw [e] at v
    grind

theorem log_unique {L : Nat → R} (h : IsLog2 L) {n : Nat} (hn : 0 < n) : L n = Joint.binary n := by
  have a := not_less h binary_isLog2 hn
  have b := not_less binary_isLog2 h hn
  grind

/-- Distinct points, no three on a line. -/
def General (ps : List P2) :=
  ps.Nodup ∧ ∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → b ≠ c → a ≠ c → turn a b c ≠ 0

theorem below_iff (p q : Pt) : Below p q ↔ Y p < Y q := Iff.rfl

theorem apart_iff (p q : Pt) : Apart p q ↔ coord p ≠ coord q := by
  unfold Apart
  rw [left_iff,left_iff,below_iff,below_iff]
  constructor
  · intro h e
    have x : X p = X q := congrArg Prod.fst e
    have y : Y p = Y q := congrArg Prod.snd e
    grind
  · intro ne
    apply Classical.byContradiction
    intro no
    exact ne (Prod.ext (show X p = X q by grind) (show Y p = Y q by grind))

theorem raw_sub {xs ys : List Pt} (v : Raw xs) (s : ys.Sublist xs) : Raw ys :=
  ⟨List.Pairwise.sublist s v.nd,fun a ha b hb => v.apart a (s.subset ha) b (s.subset hb),
   fun a ha b hb c hc => v.general a (s.subset ha) b (s.subset hb) c (s.subset hc)⟩

theorem shear_Y (u : Parameter) (p : Pt) : Y (shear u p) = Y p := rfl
theorem shear_X (u : Parameter) (p : Pt) : X (shear u p) = X p + R.rat u.t * Y p := rfl

theorem convex_shear {xs : List Pt} (u : Parameter)
    (h : ConvexPos (xs.map coord)) : ConvexPos ((xs.map (shear u)).map coord) := by
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  obtain ⟨a,b,e⟩ := h _ (List.mem_map_of_mem hp)
  refine ⟨a,b-a*R.rat u.t,fun z hz ne => ?_⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  have g := e _ (List.mem_map_of_mem hq) (fun k => ne (by
    have x : X q = X p := congrArg Prod.fst k
    have y : Y q = Y p := congrArg Prod.snd k
    exact Prod.ext (by change X _ = X _; rw [shear_X,shear_X,x,y]) y))
  change 0 < a*(X q-X p) + b*(Y q-Y p) at g
  change 0 < a*(X (shear u q)-X (shear u p)) + (b-a*R.rat u.t)*(Y (shear u q)-Y (shear u p))
  rw [shear_X,shear_X,shear_Y,shear_Y]
  grind

theorem convex_perm {ps qs : List P2} (p : ps.Perm qs) (h : ConvexPos ps) : ConvexPos qs := by
  intro x hx
  obtain ⟨a,b,e⟩ := h x (p.symm.subset hx)
  exact ⟨a,b,fun q hq => e q (p.symm.subset hq)⟩

theorem extreme_perm {xs ys : List Pt} (q : xs.Perm ys) (h : Extreme xs) : Extreme ys :=
  fun x hx u => h x (q.symm.subset hx) (u.weaken q.symm.subset)

theorem raw_convex {xs : List Pt} (v : Raw xs) : Extreme xs ↔ ConvexPos (xs.map coord) := by
  constructor
  · intro h
    obtain ⟨u,sep⟩ := v.separate
    have inj (a b : Pt) (e : shear u a = shear u b) : a = b := by
      simpa only [undo] using congrArg (shear u.reverse) e
    obtain ⟨ys,p,o⟩ := sorted sep (map_nd inj v.nd)
    have vy : RealPlane.Valid ys := by
      refine ⟨o,?_⟩
      intro a ha b hb c hc ab bc ac
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (p.subset ha)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset hb)
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (p.subset hc)
      rw [shear_sign,shear_sign]
      exact v.general _ hi _ hj _ hk (fun e => ab (congrArg (shear u) e))
        (fun e => bc (congrArg (shear u) e)) (fun e => ac (congrArg (shear u) e))
    have c := (convex_iff vy).mp (extreme_perm p.symm ((shear_extreme xs u).mpr h))
    have d := convex_shear u.reverse (convex_perm (p.map coord) c)
    have back : (xs.map (shear u)).map (shear u.reverse) = xs := by
      rw [List.map_map]
      exact List.map_id'' (fun p => undo u p) xs
    rwa [back] at d
  · intro h p hp
    obtain ⟨a,b,e⟩ := h _ (List.mem_map_of_mem hp)
    obtain ⟨u,rfl⟩ := R.rep a
    obtain ⟨t,rfl⟩ := R.rep b
    refine Exposes.outside (v:=⟨u.val,t.val,u.ok,t.ok⟩) fun q hq ne => ?_
    exact (exposes_iff _ p q).mpr
      (e _ (List.mem_map_of_mem hq) ((apart_iff q p).mp (v.apart q hq p hp ne)))

theorem raw_general {xs : List Pt} : Raw xs → General (xs.map coord) := by
  intro v
  refine ⟨?_,?_⟩
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ v.nd)
    intro a b ha hb ne
    exact (apart_iff a b).mp (v.apart a ha b hb ne)
  intro a ha b hb c hc ab bc ac
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  rcases v.general p hp q hq r hr (fun e => ab (congrArg _ e)) (fun e => bc (congrArg _ e))
    (fun e => ac (congrArg _ e)) with s|s
  · have := (cup_iff p q r).mp s; grind
  · have := (cap_iff p q r).mp s; grind

theorem lift_raw {ps : List P2} (g : General ps) : ∃ xs, Raw xs ∧ xs.map coord = ps := by
  let c := fun p => (lift_point p).choose
  have e (p : P2) : coord (c p) = p := (lift_point p).choose_spec
  have m : (ps.map c).map coord = ps := by
    rw [List.map_map]
    exact List.map_id'' (fun p => e p) ps
  refine ⟨ps.map c,⟨?_,?_,?_⟩,m⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun ne k => ne (by have := congrArg coord k; rwa [e,e] at this)) g.1)
  · intro p hp q hq ne
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
    rw [apart_iff,e,e]
    exact fun k => ne (congrArg c k)
  · intro p hp q hq r hr pq qr pr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    have t := g.2 x hx y hy z hz (fun k => pq (congrArg c k)) (fun k => qr (congrArg c k))
      (fun k => pr (congrArg c k))
    rcases (show 0 < turn x y z ∨ turn x y z < 0 by grind) with l|l
    · exact .inl ((cup_iff ..).mpr (by rw [e,e,e]; exact l))
    · exact .inr ((cap_iff ..).mpr (by rw [e,e,e]; exact l))

theorem raw_number {xs : List Pt} (v : Raw xs) :
    number (xs.map coord) = RealPlane.convexCount xs + 1 := by
  classical
  have plus {α : Type} (P : List α → Prop) (h : P []) (l : List α) :
      ((subsets l).filter fun ys => decide (P ys)).length =
        ((subsets l).filter fun ys => decide (ys ≠ [] ∧ P ys)).length + 1 := by
    induction l with
    | nil => simp [subsets,h]
    | cons x l ih =>
      have e : ((subsets l).map (x :: ·)).filter (fun ys => decide (ys ≠ [] ∧ P ys)) =
          ((subsets l).map (x :: ·)).filter (fun ys => decide (P ys)) := by
        apply List.filter_congr
        intro y hy
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
        simp
      simp only [subsets,List.filter_append,List.length_append,e,ih]
      omega
  unfold number RealPlane.convexCount
  rw [plus ConvexPos (fun _ h => by cases h),subsets_map]
  congr 1
  refine (filtered_length _ (List.map coord) _ _ ?_).symm
  intro ys hy
  have := raw_convex (raw_sub v (mem_subsets.mp hy))
  simp [this]

/-- k is the least number of convex subsets (empty set counted) over n distinct
points of R × R with no three on a line. -/
def Least (n k : Nat) :=
  (∃ ps, General ps ∧ ps.length = n ∧ number ps = k) ∧
  ∀ ps, General ps → ps.length = n → k ≤ number ps

theorem least_iff (n k : Nat) : Least n k ↔ k = Original.includingEmpty n := by
  have low : ∀ ps, General ps → ps.length = n → Original.includingEmpty n ≤ number ps := by
    intro ps g l
    obtain ⟨xs,v,rfl⟩ := lift_raw g
    rw [raw_number v]
    exact Nat.succ_le_succ ((rawF_spec n).2 xs v (by simpa using l))
  have att : ∃ ps, General ps ∧ ps.length = n ∧ number ps = Original.includingEmpty n := by
    obtain ⟨xs,v,l,c⟩ := (rawF_spec n).1
    exact ⟨_,raw_general v,by simpa using l,by rw [raw_number v,c]; rfl⟩
  constructor
  · rintro ⟨⟨ps,g,l,c⟩,b⟩
    obtain ⟨qs,g',l',c'⟩ := att
    have := b qs g' l'
    have := low ps g l
    omega
  · rintro rfl
    exact ⟨att,low⟩

/-- Such a function F and such a logarithm L exist. -/
theorem premises : (∀ n, Least n (Original.includingEmpty n)) ∧ IsLog2 Joint.binary :=
  ⟨fun n => (least_iff n _).mpr rfl,binary_isLog2⟩

end EH26.Plane83
