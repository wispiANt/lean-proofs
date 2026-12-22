module

public import EH26.Cells83
public import EH26.Filled81
public import EH26.Same81

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace EH26.Frame.Chart83
open Std Lean.Grind Linear Trajectory Describe60 Original74 Array74 Joint55 Free80 Cert50
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Sweep.Scalar.Field (Sign)
open R.Enum (Block basis)
open Truth67 (Expr Menu column)
open Order69 (Label)
open Pivot83 (cell cells)
open Plan81 (glob loc)

/-! ### Links -/

section link
variable {J M G X : Type} [IntModule M] [IntModule G] {N : Nat}

theorem mixed_append (v : J → List (Fin N) → List M) (s t : List (J × List (Fin N) × Row)) :
    mixed v (s ++ t) = mixed v s + mixed v t := by
  induction s with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons q s ih => simp only [List.cons_append,mixed,ih]; exact (AddCommMonoid.add_assoc _ _ _).symm

theorem mixed_times (v : J → List (Fin N) → List M) (n : Int) (t : List (J × List (Fin N) × Row)) :
    mixed v (t.map fun q => (q.1,q.2.1,times n q.2.2)) = n • mixed v t := by
  induction t with
  | nil => exact (IntModule.zsmul_zero n).symm
  | cons q t ih => simp only [List.map_cons,mixed,ih,dot_times,IntModule.zsmul_add]

/-- A formal element φ and an actual element y g for every selection g: one
mixed row is the same positive multiple of both. -/
def Link (V : J → List (Fin N) → List M) (W : X → J → List (Fin N) → List G) (φ : M) (y : X → G) : Prop :=
  ∃ m : Nat, 0 < m ∧ ∃ t : List (J × List (Fin N) × Row), mixed V t = (m:Int) • φ ∧
    ∀ g, mixed (W g) t = (m:Int) • y g

variable {V : J → List (Fin N) → List M} {W : X → J → List (Fin N) → List G}

namespace Link
variable {φ ψ : M} {y z : X → G}

theorem congr (h : Link V W φ y) (e : ∀ g, y g = z g) : Link V W φ z := by
  obtain ⟨m,hm,t,a,b⟩ := h
  exact ⟨m,hm,t,a,fun g => e g ▸ b g⟩

theorem zero : Link V W 0 fun _ => 0 :=
  ⟨1,by decide,[],(IntModule.zsmul_zero _).symm,fun _ => (IntModule.zsmul_zero _).symm⟩

theorem add (u : Link V W φ y) (v : Link V W ψ z) : Link V W (φ+ψ) fun g => y g + z g := by
  obtain ⟨m,hm,s,a,b⟩ := u
  obtain ⟨n,hn,t,c,d⟩ := v
  refine ⟨m*n,Nat.mul_pos hm hn,s.map (fun q => (q.1,q.2.1,times n q.2.2)) ++
    t.map (fun q => (q.1,q.2.1,times m q.2.2)),?_,fun g => ?_⟩
  · rw [mixed_append,mixed_times,mixed_times,a,c,IntModule.zsmul_add,← IntModule.mul_zsmul,
      ← IntModule.mul_zsmul,Int.natCast_mul,Int.mul_comm (n:Int) m]
  · rw [mixed_append,mixed_times,mixed_times,b,d,IntModule.zsmul_add,← IntModule.mul_zsmul,
      ← IntModule.mul_zsmul,Int.natCast_mul,Int.mul_comm (n:Int) m]

theorem scale (u : Link V W φ y) (n : Int) : Link V W (n • φ) fun g => n • y g := by
  obtain ⟨m,hm,t,a,b⟩ := u
  refine ⟨m,hm,t.map (fun q => (q.1,q.2.1,times n q.2.2)),?_,fun g => ?_⟩
  · rw [mixed_times,a,← IntModule.mul_zsmul,← IntModule.mul_zsmul,Int.mul_comm]
  · rw [mixed_times,b,← IntModule.mul_zsmul,← IntModule.mul_zsmul,Int.mul_comm]

/-- One row on one part. -/
theorem row (j : J) (is : List (Fin N)) (p : Row) :
    Link V W (dot p (V j is)) fun g => dot p (W g j is) :=
  ⟨1,by decide,[(j,is,p)],by rw [mixed_single]; exact (IntModule.one_zsmul _).symm,
    fun g => by rw [mixed_single]; exact (IntModule.one_zsmul _).symm⟩

/-- A fraction of one row on one part. -/
theorem fraction (j : J) (is : List (Fin N)) (e : Nat) (r : Row)
    (hφ : ((e+1 : Nat) : Int) • φ = dot r (V j is))
    (hy : ∀ g, ((e+1 : Nat) : Int) • y g = dot r (W g j is)) : Link V W φ y :=
  ⟨e+1,Nat.succ_pos e,[(j,is,r)],by rw [mixed_single,hφ],fun g => by rw [mixed_single,hy]⟩

theorem _root_.EH26.Frame.Chart83.dot_cell {H : Type} [IntModule H] (xs : List H) (r : Nat) :
    dot (List.replicate r 0 ++ [1]) xs = cell xs r := by
  induction r generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [dot,cell,IntModule.one_zsmul,AddCommMonoid.add_zero]
  | succ r ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have := ih xs
      simp only [List.replicate_succ,List.cons_append,dot,this,IntModule.zero_zsmul,
        AddCommMonoid.zero_add,cell,List.getElem?_cons_succ]

/-- One stored entry. -/
theorem cell (j : J) (is : List (Fin N)) (r : Nat) :
    Link V W (Pivot83.cell (V j is) r) fun g => Pivot83.cell (W g j is) r := by
  have := row (V:=V) (W:=W) j is (List.replicate r 0 ++ [1])
  simpa only [dot_cell] using this
end Link

/-- Linked lists. Their lengths agree at every selection. -/
def Links (V : J → List (Fin N) → List M) (W : X → J → List (Fin N) → List G)
    (xs : List M) (xa : X → List G) : Prop :=
  ∃ es : List (M × (X → G)), (∀ e ∈ es, Link V W e.1 e.2) ∧ xs = es.map Prod.fst ∧
    ∀ g, xa g = es.map fun e => e.2 g

namespace Links
variable {xs ys : List M} {xa ya : X → List G}

theorem congr (h : Links V W xs xa) (e : ∀ g, xa g = ya g) : Links V W xs ya := by
  obtain ⟨es,a,b,c⟩ := h
  exact ⟨es,a,b,fun g => (e g).symm.trans (c g)⟩

theorem length (h : Links V W xs xa) (g : X) : (xa g).length = xs.length := by
  obtain ⟨es,_,rfl,c⟩ := h
  simp [c]

theorem nil : Links V W [] fun _ => [] := ⟨[],by simp,rfl,fun _ => rfl⟩

theorem append (h : Links V W xs xa) (k : Links V W ys ya) :
    Links V W (xs ++ ys) fun g => xa g ++ ya g := by
  obtain ⟨es,a,rfl,c⟩ := h
  obtain ⟨fs,d,rfl,f⟩ := k
  exact ⟨es++fs,fun e he => (List.mem_append.mp he).elim (a e) (d e),by simp,fun g => by simp [c,f]⟩

/-- A list of single links. -/
theorem map {I : Type} (is : List I) (f : I → M) (fa : I → X → G) (h : ∀ i ∈ is, Link V W (f i) (fa i)) :
    Links V W (is.map f) fun g => is.map fun i => fa i g :=
  ⟨is.map fun i => (f i,fa i),by simpa using h,by simp [Function.comp_def],
    fun g => by simp [Function.comp_def]⟩

theorem flatMap {I : Type} (is : List I) (f : I → List M) (fa : I → X → List G)
    (h : ∀ i ∈ is, Links V W (f i) (fa i)) :
    Links V W (is.flatMap f) fun g => is.flatMap fun i => fa i g := by
  induction is with
  | nil => exact nil
  | cons i is ih =>
    exact ((h i List.mem_cons_self).append (ih fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- Every row through linked entries is linked. -/
theorem dot (h : Links V W xs xa) (p : Row) : Link V W (Linear.dot p xs) fun g => Linear.dot p (xa g) := by
  obtain ⟨es,a,rfl,c⟩ := h
  simp only [c]
  clear c
  induction p generalizing es with
  | nil => exact .zero
  | cons n p ih =>
    cases es with
    | nil => exact .zero
    | cons e es =>
      exact ((a e List.mem_cons_self).scale n).add
        (ih es fun f hf => a f (List.mem_cons_of_mem _ hf))

end Links

/-- A linked mark: equal signs and linked values. -/
def Mark (V : J → List (Fin N) → List M) (W : X → J → List (Fin N) → List G)
    (φ : Sign × M) (y : X → Sign × G) : Prop :=
  (∀ g, (y g).1 = φ.1) ∧ Link V W φ.2 fun g => (y g).2

def MarkList (V : J → List (Fin N) → List M) (W : X → J → List (Fin N) → List G)
    (ms : Marks M) (ma : X → Marks G) : Prop :=
  ∃ es : List ((Sign × M) × (X → Sign × G)), (∀ e ∈ es, Mark V W e.1 e.2) ∧ ms = es.map Prod.fst ∧
    ∀ g, ma g = es.map fun e => e.2 g

namespace MarkList
variable {ms : Marks M} {ma ma' : X → Marks G}

theorem congr (h : MarkList V W ms ma) (e : ∀ g, ma g = ma' g) : MarkList V W ms ma' := by
  obtain ⟨es,a,b,c⟩ := h
  exact ⟨es,a,b,fun g => (e g).symm.trans (c g)⟩

theorem map {I : Type} (is : List I) (f : I → Sign × M) (fa : I → X → Sign × G)
    (h : ∀ i ∈ is, Mark V W (f i) (fa i)) :
    MarkList V W (is.map f) fun g => is.map fun i => fa i g :=
  ⟨is.map fun i => (f i,fa i),by simpa using h,by simp [Function.comp_def],
    fun g => by simp [Function.comp_def]⟩

/-- The signs are those of the formal marks. -/
theorem signs (h : MarkList V W ms ma) (g : X) : (ma g).map Prod.fst = ms.map Prod.fst := by
  obtain ⟨es,a,rfl,c⟩ := h
  rw [c,List.map_map,List.map_map]
  exact List.map_congr_left fun e he => (a e he).1 g

/-- The values which the report keeps are linked. -/
theorem nonzero (h : MarkList V W ms ma) :
    Links V W (Cert50.nonzero ms) fun g => Cert50.nonzero (ma g) := by
  obtain ⟨es,a,rfl,c⟩ := h
  refine ⟨(es.filter fun e => decide (e.1.1 ≠ .zero)).map fun e => (e.1.2,fun g => (e.2 g).2),?_,?_,fun g => ?_⟩
  · intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact (a q (List.mem_filter.mp hq).1).2
  · clear c
    induction es with
    | nil => rfl
    | cons e es ih =>
      have := ih fun f hf => a f (List.mem_cons_of_mem _ hf)
      simp only [Cert50.nonzero,List.map_cons,List.filterMap_cons] at this ⊢
      by_cases z : e.1.1 = .zero <;> simp [z] at this ⊢ <;> exact this
  · simp only [c]
    clear c
    induction es with
    | nil => rfl
    | cons e es ih =>
      have := ih fun f hf => a f (List.mem_cons_of_mem _ hf)
      have s := (a e List.mem_cons_self).1 g
      simp only [Cert50.nonzero,List.map_cons,List.filterMap_cons,s] at this ⊢
      by_cases z : e.1.1 = .zero <;> simp [z] at this ⊢ <;> exact this
end MarkList
end link

/-! ### One selection with the prescribed colors -/

section chart
variable {G C J : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] [DecidableEq C] {a : Nat}

/-- Increasing selections with the colors ρ. -/
abbrev Sel (c : Index → C) {N : Nat} (ρ : Fin N → C) :=
  {g : Fin N → Index // (∀ i j, i < j → g i < g j) ∧ (fun i => c (g i)) = ρ}

/-- The formal columns of the parts at a color word. -/
abbrev Fv (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d) (x : Matrix R k d)
    (h : R.Enum.Independent x l) (m : J → Menu C a) {N : Nat} (ρ : Fin N → C) :
    J → List (Fin N) → List (Formal Nat R) := fun j is => formal o l x h (m j) N ρ is

/-- The actual columns of the parts at a selection. -/
abbrev Av (c : Index → C) (S : J → Side G) {N : Nat} (ρ : Fin N → C) :
    Sel c ρ → J → List (Fin N) → List G := fun g j is => (S j).vals g.1 is

variable {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d}
  {x : Matrix R k d} {h : R.Enum.Independent x l} {c : Index → C}
  {S : J → Side G} {m : J → Menu C a}

/-- **One selection** gives finitely many linked pairs equal signs. -/
theorem agree (signs : MixedSigns o l x h c S m) {N : Nat} {ρ : Fin N → C}
    (links : List (Formal Nat R × (Sel c ρ → G)))
    (linked : ∀ t ∈ links, Link (Fv o l x h m ρ) (Av c S ρ) t.1 t.2) :
    ∃ g : Sel c ρ, ∀ t ∈ links, polarity t.1 = polarity (t.2 g) := by
  classical
  have pick (t : Formal Nat R × (Sel c ρ → G)) : ∃ q : Nat × List (J × List (Fin N) × Row),
      t ∈ links → 0 < q.1 ∧ mixed (Fv o l x h m ρ) q.2 = (q.1:Int) • t.1 ∧
        ∀ g, mixed (Av c S ρ g) q.2 = (q.1:Int) • t.2 g := by
    by_cases ht : t ∈ links
    · obtain ⟨n,hn,r,e,f⟩ := linked t ht
      exact ⟨(n,r),fun _ => ⟨hn,e,f⟩⟩
    · exact ⟨(1,[]),fun h' => (ht h').elim⟩
  obtain ⟨Q,hQ⟩ := Classical.axiomOfChoice pick
  obtain ⟨g,inc,col,ok⟩ := signs N ρ (links.map fun t => (Q t).2)
  refine ⟨⟨g,inc,col⟩,fun t ht => ?_⟩
  have := ok _ (List.mem_map_of_mem ht)
  obtain ⟨pos,e,f⟩ := hQ t ht
  have f' := f ⟨g,inc,col⟩
  change polarity (mixed (Fv o l x h m ρ) (Q t).2) = polarity (mixed (Av c S ρ ⟨g,inc,col⟩) (Q t).2) at this
  rw [e,f',IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_natCast_eq_nsmul,
    Column67.polarity_scale pos,Column67.polarity_scale pos] at this
  exact this

/-- **Cones with two colorings.** The two lists may be read at different color
words. If the actual cones agree at any two selections, the formal ones do. -/
theorem cones (signs : MixedSigns o l x h c S m) {N N' : Nat} {ρ : Fin N → C} {ρ' : Fin N' → C}
    {xs ys : List (Formal Nat R)} {xa : Sel c ρ → List G} {ya : Sel c ρ' → List G}
    (lx : Links (Fv o l x h m ρ) (Av c S ρ) xs xa) (ly : Links (Fv o l x h m ρ') (Av c S ρ') ys ya)
    (act : ∀ f g, cone (xa f) = cone (ya g)) : cone xs = cone ys := by
  funext p
  obtain ⟨f,hf⟩ := agree signs [(dot p xs,fun g => dot p (xa g))]
    (by intro t ht; rw [List.mem_singleton.mp ht]; exact lx.dot p)
  obtain ⟨g,hg⟩ := agree signs [(dot p ys,fun g => dot p (ya g))]
    (by intro t ht; rw [List.mem_singleton.mp ht]; exact ly.dot p)
  have one := Linked75.negative (hf _ List.mem_cons_self)
  have two := Linked75.negative (hg _ List.mem_cons_self)
  have three := congrFun (act f g) p
  apply propext
  change dot p xs < 0 ↔ dot p ys < 0
  rw [one,two]
  exact iff_of_eq three

/-- **Finitely many rows.** -/
theorem local_of (signs : MixedSigns o l x h c S m) {N : Nat} {ρ : Fin N → C}
    {xs : List (Formal Nat R)} {xa : Sel c ρ → List G}
    (lx : Links (Fv o l x h m ρ) (Av c S ρ) xs xa)
    {P : (Row → Prop) → Prop} (loc : Finite75.Local P) (act : ∀ g, P (cone (xa g))) : P (cone xs) := by
  obtain ⟨ts,hts⟩ := loc
  obtain ⟨g,ok⟩ := agree signs (ts.map fun p => (dot p xs,fun g => dot p (xa g)))
    (by
      intro t ht
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
      exact lx.dot p)
  refine (hts _ _ fun p hp => ?_).mpr (act g)
  exact Linked75.negative (ok _ (List.mem_map_of_mem (f:=fun p => (dot p xs,fun g => dot p (xa g))) hp))

/-! ### Entries of the chart -/

theorem listed_get {X : Type} [Zero X] (es : List (Expr a)) (f : Expr a → X) (z : f .empty = 0) (r : Nat) :
    f (es[r]?.getD .empty) = cell (es.map f) r := by
  simp only [cell,List.getElem?_map]
  cases es[r]? <;> simp [z]

/-- One common entry of a pass of the chart. -/
theorem glob_link (j : J) (len : (m j).common.length = (S j).common.length) {N : Nat} (ρ : Fin N → C) (r : Nat) :
    Link (Fv o l x h m ρ) (Av c S ρ) (Truth70.eval o l x h N [] (glob (m j) r))
      fun _ => cell (S j).common r := by
  have := Link.cell (V:=Fv o l x h m ρ) (W:=Av c S ρ) j [] r
  simp only [Fv,Av,formal,Side.vals,List.flatMap_nil,List.append_nil] at this
  rw [show Truth70.eval o l x h N [] (glob (m j) r) = _ from
    listed_get (m j).common (Truth70.eval o l x h N []) rfl r]
  exact this

/-- One entry of a pass of the chart at a position of the word. -/
theorem loc_link (j : J) (len : (m j).common.length = (S j).common.length) {N : Nat} (ρ : Fin N → C)
    (i : Fin N) (r : Nat) :
    Link (Fv o l x h m ρ) (Av c S ρ) (Truth70.eval o l x h N [i.val] (loc (m j) (ρ i) r))
      fun g => cell ((S j).site (g.1 i)) r := by
  have := Link.cell (V:=Fv o l x h m ρ) (W:=Av c S ρ) j [i] ((S j).common.length + r)
  simp only [Fv,Av,formal,Side.vals,List.flatMap_cons,List.flatMap_nil,List.append_nil] at this
  have skip {H : Type} [Zero H] (us vs : List H) (n : Nat) (e : us.length = n) : cell (us ++ vs) (n+r) = cell vs r := by
    subst e
    simp only [cell]
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [skip _ _ _ (by rw [List.length_map,len])] at this
  simp only [skip _ _ _ rfl] at this
  rw [show Truth70.eval o l x h N [i.val] (loc (m j) (ρ i) r) = _ from
    listed_get (Truth67.slots (m j) (some (ρ i))) (Truth70.eval o l x h N [i.val]) rfl r]
  exact this
end chart

end EH26.Frame.Chart83
