module

public import EH26.Names74

@[expose] public section
noncomputable section
namespace EH26.Frame.Original74
open Std Lean.Grind Linear Group54 Basis66 Describe60 Trajectory Joint55
open MixedForms66 Column67 Gather74 Names74
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block value basis)
open Truth67 (Expr)
open Order69 (Label)
open Order70 (keys)
open Sweep.Flags (Coef plus)
open scoped Classical

/-! ### Real rows as rational combinations of the block -/

theorem nat_mul (n : Nat) (y : R) : n • y = R.rat (n:Int) * y := by
  rw [← IntModule.zsmul_natCast_eq_nsmul,Ring.zsmul_eq_intCast_mul]
  rfl

theorem int_mul (m : Int) (y : R) : m • y = R.rat m * y := by
  rw [Ring.zsmul_eq_intCast_mul]
  rfl

section block
variable {k d : Nat} (x : Matrix R k d) (l : Block k d)

def vec : Row → List (Coef (Fin l.length)) → Coef (Fin l.length)
  | m::c, b::B => plus (Sweep.Flags.times (m:Rat) b) (vec c B)
  | _, _ => fun _ => 0

theorem value_none : value x l (fun _ => 0) = 0 := by
  have h := R.Enum.value_scale x l 0 (fun _ => 0)
  rw [show Sweep.Flags.times (0:Rat) (fun _ : Fin l.length => 0) = fun _ => 0 by
    funext i; simp [Sweep.Flags.times]] at h
  rw [h,show R.rat 0 = 0 from rfl,Semiring.zero_mul]

theorem value_vec (c : Row) (B : List (Coef (Fin l.length))) :
    value x l (vec l c B) = dot c (B.map (value x l)) := by
  induction c generalizing B with
  | nil => exact value_none x l
  | cons m c ih =>
    cases B with
    | nil => exact value_none x l
    | cons b B =>
      rw [vec,R.Enum.value_add,R.Enum.value_scale,ih,List.map_cons,dot,int_mul]

def coefs (n : Nat) (c : Row) (B : List (Coef (Fin l.length))) : Coef (Fin l.length) :=
  Sweep.Flags.times (1 / (n:Rat)) (vec l c B)

theorem value_coefs {n : Nat} (pos : 0 < n) (c : Row) (B : List (Coef (Fin l.length))) :
    n • value x l (coefs l n c B) = dot c (B.map (value x l)) := by
  have nz : (n:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr pos)
  rw [← value_vec,nat_mul,← R.Enum.value_scale]
  congr 1
  funext i
  simp only [coefs,Sweep.Flags.times,Rat.intCast_natCast]
  rw [← Rat.mul_assoc,Rat.mul_comm (n:Rat),Rat.div_mul_cancel nz,Rat.one_mul]

def listed (v : Coef (Fin l.length)) : List Rat := (List.finRange l.length).map v

theorem listed_get (v : Coef (Fin l.length)) :
    (fun i : Fin l.length => (listed l v)[i.val]?.getD 0) = v := by
  funext i
  simp [listed,i.isLt]

theorem pull (zs : List R) (h : ∀ z ∈ zs, ∃ v, z = value x l v) :
    ∃ B : List (Coef (Fin l.length)), zs = B.map (value x l) := by
  induction zs with
  | nil => exact ⟨[],rfl⟩
  | cons z zs ih =>
    obtain ⟨v,e⟩ := h z List.mem_cons_self
    obtain ⟨B,f⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨v::B,by rw [List.map_cons,← e,← f]⟩
end block

theorem single_nat (r : Nat) (n : Nat) (y : R) :
    Formal.single r (n • y) = n • Formal.single r y := by
  induction n with
  | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul,Formal.single_zero]
  | succ n ih => rw [NatModule.add_one_nsmul,NatModule.add_one_nsmul,Formal.single_add,ih]

theorem single_int (r : Nat) (m : Int) (y : R) :
    Formal.single r (m • y) = m • Formal.single r y := by
  match m with
  | (n : Nat) =>
    rw [IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,single_nat]
  | -(n+1 : Nat) =>
    rw [IntModule.neg_zsmul,IntModule.neg_zsmul,IntModule.zsmul_natCast_eq_nsmul,
      IntModule.zsmul_natCast_eq_nsmul,← single_nat]
    apply Formal.ext
    intro j
    by_cases e : j = r <;> simp [e,AddCommGroup.neg_zero]

theorem single_dot (r : Nat) (p : Row) (zs : List R) :
    dot p (zs.map (Formal.single r)) = Formal.single r (dot p zs) := by
  induction p generalizing zs with
  | nil => exact (Formal.single_zero r).symm
  | cons m p ih =>
    cases zs with
    | nil => exact (Formal.single_zero r).symm
    | cons z zs => rw [List.map_cons,dot,dot,ih,Formal.single_add,single_int]

/-! ### Expressions -/
variable {a p q N : Nat} (hp : p ≤ a) (hq : q ≤ a)

def atom (u : Lab p q) (v : List Rat) : Expr a :=
  match u with
  | .inl i => .common ⟨i.val,Nat.lt_of_lt_of_le i.isLt hp⟩ v
  | .inr i => .role 0 ⟨i.val,Nat.lt_of_lt_of_le i.isLt hq⟩ v

def build (us : List (Lab p q)) (v : Lab p q → List Rat) : Expr a :=
  us.foldr (fun u e => .sum (atom hp hq u (v u)) e) .empty

/-- Only common symbols occur. -/
def Fixed : Expr a → Prop
  | .empty | .common _ _ => True
  | .role _ _ _ => False
  | .sum e f => Fixed e ∧ Fixed f

/-- Only common symbols and symbols at the entry's own position occur. -/
def Local : Expr a → Prop
  | .empty | .common _ _ => True
  | .role i _ _ => i = 0
  | .sum e f => Local e ∧ Local f

def lefts (p q : Nat) : List (Lab p q) := (List.finRange p).map .inl
def all (p q : Nat) : List (Lab p q) := lefts p q ++ (List.finRange q).map .inr

theorem build_fixed (v : Lab p q → List Rat) : Fixed (build hp hq (lefts p q) v) := by
  unfold build lefts
  induction List.finRange p with
  | nil => trivial
  | cons i is ih => exact ⟨trivial,ih⟩

theorem build_local (us : List (Lab p q)) (v : Lab p q → List Rat) :
    Local (build hp hq us v) := by
  unfold build
  induction us with
  | nil => trivial
  | cons u us ih =>
    refine ⟨?_,ih⟩
    cases u with
    | inl => trivial
    | inr => rfl

theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt e => ?_
  rw [List.getElem_finRange,List.getElem_finRange] at e
  exact Nat.ne_of_lt lt (congrArg Fin.val e)

theorem lefts_nodup : (lefts p q).Nodup :=
  List.pairwise_map.mpr ((fin_nodup p).imp fun h e => h (Sum.inl.inj e))

theorem all_nodup : (all p q).Nodup := by
  refine List.pairwise_append.mpr ⟨lefts_nodup,
    List.pairwise_map.mpr ((fin_nodup q).imp fun h e => h (Sum.inr.inj e)),?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr

theorem mem_all (u : Lab p q) : u ∈ all p q := by
  cases u <;> simp [all,lefts,Word53.listed]

variable (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d)
  (x : Matrix R k d) (h : R.Enum.Independent x l)

local notation "ev" => Truth70.eval o l x h

theorem eval_fixed (e : Expr a) (f : Fixed e) (N : Nat) (is js : List Nat) :
    ev N is e = ev N js e := by
  induction e with
  | empty | common => rfl
  | role => exact f.elim
  | sum e e' ih ih' => rw [Truth70.eval,Truth70.eval,ih f.1,ih' f.2]

theorem eval_build (us : List (Lab p q)) (v : Lab p q → List Rat) (is : List Nat) :
    ev N is (build hp hq us v) = aggregate us (fun u => ev N is (atom hp hq u (v u))) := by
  induction us with
  | nil => rfl
  | cons u us ih => exact congrArg (_ + ·) ih

theorem eval_atom (u : Lab p q) (v : Coef (Fin l.length)) (i : Nat) :
    ev N [i] (atom hp hq u (listed l v)) =
      Formal.single (rank (keys o N) (key hp hq (spot (i+1) u))) (value x l v) := by
  have e : (basis x l h).value (fun j => (listed l v)[j.val]?.getD 0) = value x l v := by
    rw [listed_get]; rfl
  cases u with
  | inl => exact congrArg (Formal.single _) e
  | inr => exact congrArg (Formal.single _) e

theorem eval_left (u : Fin p) (v : Coef (Fin l.length)) (i : Nat) (is : List Nat) :
    ev N is (atom hp hq (.inl u) (listed l v)) =
      Formal.single (rank (keys o N) (key (q:=q) hp hq (spot i (.inl u)))) (value x l v) := by
  have e : (basis x l h).value (fun j => (listed l v)[j.val]?.getD 0) = value x l v := by
    rw [listed_get]; rfl
  exact congrArg _ e

/-! ### One entry, in the group and in the formal model -/
section entry
variable {G : Type} [IntModule G] (Z : Lab p q → List R)
  (B : Lab p q → List (Coef (Fin l.length)))

/-- Formal generators: the real list of the label, placed at its key. -/
def gens (N : Nat) (j : Nm p q) : List (Formal Nat R) :=
  (Z j.2.1).map (Formal.single (rank (keys o N) (key hp hq j)))

theorem entry (span : ∀ u, Z u = (B u).map (value x l)) (V : Nm p q → List G)
    (us : List (Lab p q)) (ud : us.Nodup) (c : Lab p q → Row)
    (off : ∀ u, u ∉ us → c u = []) (i : Nat)
    (mem : ∀ u ∈ us, spot i u ∈ (names o N : List (Nm p q))) (is : List Nat)
    (at' : ∀ u ∈ us, ∀ v, ev N is (atom hp hq u (listed l v)) =
      Formal.single (rank (keys o N) (key hp hq (spot i u))) (value x l v))
    {m : Nat} (pos : 0 < m) {y : G}
    (sum : aggregate us (fun u => dot (c u) (V (spot i u))) = m • y) :
    Both (names o N) V (gens hp hq o Z N) y
      (ev N is (build hp hq us fun u => listed l (coefs l m (c u) (B u)))) := by
  refine ⟨m,pos,place c false 0 i,?_,?_⟩
  · rw [gather hp hq o us ud c off i mem,sum]
  rw [gather hp hq o us ud c off i mem,eval_build,← agg_scale]
  apply agg_congr
  intro u hu
  rw [at' u hu,← single_nat,value_coefs x l pos,← span]
  exact single_dot _ _ _

end entry

/-! ### The array -/
section array
variable {G : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G]

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
/-- A cleared row, without reference to any word. -/
theorem plain {Y : Lab p q → Index → List G} {inside : Index → Prop} {fixed : Bool}
    {y : Index → G} (e : Enc Y inside fixed y) :
    ∃ m : Nat, 0 < m ∧ ∃ c : Lab p q → Row, (fixed = true → ∀ b, c (.inr b) = []) ∧
      ∀ i, inside i → aggregate (all p q) (fun u => dot (c u) (Y u i)) = m • y i := by
  obtain ⟨m,pos,c,s,ok⟩ := e
  refine ⟨m,pos,c,s,fun i hi => ?_⟩
  have loc : Located ((all p q).map fun u => (false,u,0)) false 0 0 := by
    refine ⟨List.pairwise_map.mpr (all_nodup.imp fun h e => h (Prod.mk.inj (Prod.mk.inj e).2).1),
      fun u => List.mem_map_of_mem (mem_all _),fun u => List.mem_map_of_mem (mem_all _)⟩
  rw [← ok _ _ _ _ loc (fun _ => i) hi,eval,agg_map]
  apply agg_congr
  intro u _
  cases u <;> simp [place,Column67.read]

variable {C : List G} {w : Index → List G} (hom : Group54.Homogeneous C w)
  {ps qs : List Row} {P Q : Row → List Row}
  (H : Anchors (fun b => inc w (ps.get b)))

local notation "K" => (C ++ (w H.l ++ w H.r))
local notation "g₀" => Group54.common C w H.l H.r qs.get
local notation "Y₀" => generators H (P ∘ ps.get) (Q ∘ qs.get) C

/-- Both models have the same leading term at every cleared row. -/
theorem leads (t : Table H g₀) (hp : qs.length ≤ a) (hq : ps.length ≤ a)
    (Z : Lab qs.length ps.length → List R)
    (good : ∀ u i, H.Inside i → Good (Y₀ u i) (Symbols.size H g₀ u i) (Z u))
    (e : Nat → Index) (inside : ∀ i, i ≤ N → H.Inside (e i))
    (ord : ∀ i j, i ≤ N → j ≤ N → (i < j ↔ e i < e j))
    (c : Nm qs.length ps.length → Row) :
    let o := Pad74.pad (a:=a) t.order
    polarity (eval (names o N) (Column67.read Y₀ e) c) =
      polarity (eval (names o N) (gens hp hq o Z N) c) := by
  intro o
  have left : first (names o N) (fun j => dot (c j) (Z j.2.1)) =
      polarity (eval (names o N) (Column67.read Y₀ e) c) := by
    apply mixed _ (fun j => Symbols.size H g₀ j.2.1 (e j.2.2)) _ _ (sizes hp hq t e inside ord)
    intro j hj
    exact (good _ _ (inside _ (real hp hq o hj).1)).2.2 (c j)
  rw [← left]
  have eq : eval (names o N) (gens hp hq o Z N) c = aggregate (names o N) (fun j =>
      Formal.single (rank (keys o N) (key hp hq j)) (dot (c j) (Z j.2.1))) :=
    agg_congr fun j _ => single_dot _ _ _
  rw [eq]
  apply leading
  · exact (ranks hp hq o).imp fun lt ne => Formal.single_tiny lt _ _ ne
  · exact fun j _ => (Formal.single_polarity _ _).symm

include hom in
/-- The columns for one order table. The expressions depend only on the
array, before the word, its placement and the selected positions. -/
theorem describes (F : Flag K qs Q) (D : Flag (increments w H.l H.r) ps P)
    (div : Divisible G) (t : Table H g₀) (hp : qs.length ≤ a) (hq : ps.length ≤ a) :
    ∃ (d : Nat) (x : Matrix R 1 (d+1)) (l : Block 1 (d+1)) (h : R.Enum.Independent x l)
      (E L : List (Expr a)), E.length = C.length ∧ L.length = (w H.l).length ∧
      (∀ e ∈ E, Fixed e) ∧ (∀ e ∈ L, Local e) ∧
      ∀ (N : Nat) (e : Nat → Index), (∀ i, i ≤ N → H.Inside (e i)) →
        (∀ i j, i ≤ N → j ≤ N → (i < j ↔ e i < e j)) →
        ∀ is : List Nat, (∀ i ∈ is, i < N) →
          cone (C ++ is.flatMap fun i => w (e (i+1))) =
          cone (E.map (Truth70.eval (Pad74.pad t.order) l x h N []) ++
            is.flatMap fun i => L.map (Truth70.eval (Pad74.pad t.order) l x h N [i])) := by
  have pd (b) : Step (increments w H.l H.r) (inc w (ps.get b) H.l H.r) ((P ∘ ps.get) b) := by
    have h := D.steps _ (List.get_mem ps b)
    rw [Basis66.size,increments,diff_dot _ (hom.width _ _)] at h
    exact h
  obtain ⟨Z,_,good⟩ := MixedForms66.directions hom H (P ∘ ps.get) (Q ∘ qs.get) div pd
    (fun b => F.steps _ (List.get_mem qs b)) (fun b => F.sizes.pos _ (List.get_mem qs b))
  obtain ⟨d,x,l,ind,span⟩ := Pad74.block ((all qs.length ps.length).map Z)
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice fun u => pull x l (Z u)
    (span _ (List.mem_map_of_mem (mem_all u)))
  have fixed (r : Row) := plain (common_row (P:=P) H F (fun _ hu => List.mem_iff_get.mp hu) r)
  have site (r : Row) := plain (local_row hom H F (fun _ hu => List.mem_iff_get.mp hu)
    D (fun _ hu => List.mem_iff_get.mp hu) r)
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice fixed
  obtain ⟨n,hn⟩ := Classical.axiomOfChoice site
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice fun r => (hm r).2
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice fun r => (hn r).2
  let X (r : Row) : Expr a := build hp hq (lefts qs.length ps.length)
    fun u => listed l (coefs l (m r) (c r u) (B u))
  let S (r : Row) : Expr a := build hp hq (all qs.length ps.length)
    fun u => listed l (coefs l (n r) (s r u) (B u))
  refine ⟨d,x,l,ind,(List.range C.length).map (X ∘ Valued.unit),
    (List.range (w H.l).length).map (S ∘ Valued.unit),by simp,by simp,?_,?_,?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact build_fixed hp hq _
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact build_local hp hq _ _
  intro N e inside ord is bound
  let o := Pad74.pad (a:=a) t.order
  let V := Column67.read Y₀ e
  have base (r : Row) : Both (names o N) V (gens hp hq o Z N) (dot r K)
      (Truth70.eval o l x ind N [] (X r)) := by
    apply entry hp hq o l x ind Z B hB V (lefts qs.length ps.length) lefts_nodup (c r) _ 0 _ []
      _ (hm r).1 _
    · intro u hu
      cases u with
      | inl u => exact False.elim (hu (by simp [lefts,Word53.listed]))
      | inr u => exact (hc r).1 rfl u
    · intro u hu
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hu
      exact mem_common hp o 0 u
    · intro u hu v
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hu
      exact eval_left hp hq o l x ind u v 0 []
    · rw [← (hc r).2 (e 0) (inside 0 (Nat.zero_le _))]
      symm
      apply (collapse all_nodup (lefts qs.length ps.length) lefts_nodup id (fun _ _ h => h)
        (fun u _ => mem_all u) _ _).trans
      · apply agg_congr
        intro u hu
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hu
        rfl
      intro u _ out
      cases u with
      | inl u => exact False.elim (out (.inl u) (by simp [lefts,Word53.listed]) rfl)
      | inr u => rw [(hc r).1 rfl u]; rfl
  have loc (r : Row) (i : Nat) (hi : i < N) : Both (names o N) V (gens hp hq o Z N)
      (dot r (w (e (i+1)))) (Truth70.eval o l x ind N [i] (S r)) := by
    apply entry hp hq o l x ind Z B hB V (all qs.length ps.length) all_nodup (s r) _ (i+1) _ [i]
      _ (hn r).1 _
    · exact fun u hu => False.elim (hu (mem_all u))
    · intro u _
      cases u with
      | inl u => exact mem_common hp o _ u
      | inr u => exact mem_site hq o hi u
    · exact fun u _ v => eval_atom hp hq o l x ind u v i
    · rw [← (hs r).2 (e (i+1)) (inside _ hi)]
      apply agg_congr
      intro u _
      cases u <;> rfl
  apply types (js := names o N) (V := V) (W := gens hp hq o Z N) _
    (leads H t hp hq Z good e inside ord)
  apply Twin.append
  · rw [List.map_map]
    apply Twin.range
    intro j hj
    have := base (Valued.unit j)
    rw [Valued.unit_dot] at this
    simpa [Valued.coordinate,List.getElem?_append_left hj,List.getElem?_eq_getElem hj] using this
  apply Twin.flat
  intro i hi
  rw [hom.width H.l (e (i+1)),List.map_map]
  apply Twin.range
  intro j hj
  have := loc (Valued.unit j) i (bound i hi)
  rw [Valued.unit_dot] at this
  simpa [Valued.coordinate,List.getElem?_eq_getElem hj] using this

end array
end EH26.Frame.Original74
