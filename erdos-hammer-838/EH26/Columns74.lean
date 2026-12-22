module

public import EH26.Run70

@[expose] public section
namespace EH26.Frame.Records74
open Std Trajectory Cert50 Truth67 Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni R.Enum
open EH26.Sweep.Scalar.Field (Sign Tree)
variable {A B : Type} {a k d : Nat}

/-! ### 1. Rational rows of a list of symbol expressions -/

def scale (q : Rat) : Expr a → Expr a
  | .empty => .empty
  | .common j v => .common j (v.map (q * ·))
  | .role i j v => .role i j (v.map (q * ·))
  | .sum e f => .sum (scale q e) (scale q f)

/-- A common entry has no roles. -/
def bare : Expr a → Expr a
  | .empty => .empty
  | .common j v => .common j v
  | .role _ _ _ => .empty
  | .sum e f => .sum (bare e) (bare f)

/-- Put a one-position entry at role i of a longer word. -/
def place (i : Nat) : Expr a → Expr a
  | .empty => .empty
  | .common j v => .common j v
  | .role 0 j v => .role i j v
  | .role (_+1) _ _ => .empty
  | .sum e f => .sum (place i e) (place i f)

def gather : List (Expr a) → Row → Expr a
  | _, [] => .empty
  | [], _::_ => .empty
  | e::es, m::p => .sum (scale (m : Rat) e) (gather es p)

variable (l : Block k d) {m n : Nat}
local notation "Col" => Truth64.Column (J:=Truth67.Key a) l

theorem column_scale (is : List (Fin n)) (q : Rat) (e : Expr a) :
    column l is (scale q e) = Sweep.Flags.mul q (column l is e) := by
  have spiked (j : Truth67.Key a) (v : List Rat) :
      spike l j (v.map (q * ·)) = Sweep.Flags.mul q (spike l j v) := by
    funext t i
    simp only [spike,Sweep.Flags.mul,Sweep.Flags.times]
    split
    · cases h : v[i.val]? <;> simp [h,Rat.mul_zero]
    · exact (Rat.mul_zero q).symm
  have none : Sweep.Flags.zero (Truth67.Key a) (Fin l.length) =
      Sweep.Flags.mul q (Sweep.Flags.zero _ _) := by
    funext t i; exact (Rat.mul_zero q).symm
  induction e with
  | empty => exact none
  | common j v => exact spiked _ _
  | role i j v =>
    simp only [scale,column]
    split
    · exact none
    · exact spiked _ _
  | sum e f he hf =>
    simp only [scale,column,he,hf]
    funext t i
    exact (Rat.mul_add ..).symm

theorem column_bare (is : List (Fin n)) (e : Expr a) :
    column l is (bare e) = column l (n:=n) [] e := by
  induction e with
  | empty | common => rfl
  | role i j v => simp [bare,column]
  | sum e f he hf => simp only [bare,column,he,hf]

theorem column_place (i : Fin n) (e : Expr a) :
    column l (List.finRange n) (place i.val e) = column l [i] e := by
  induction e with
  | empty | common => rfl
  | role r j v =>
    cases r with
    | zero => simp [place,column,i.isLt]
    | succ r => simp [place,column]
  | sum e f he hf => simp only [place,column,he,hf]

theorem column_gather (is : List (Fin n)) (es : List (Expr a)) (p : Row) :
    column l is (gather es p) = Pivot54.combine (es.map (column l is)) p := by
  induction p generalizing es with
  | nil => cases es <;> rfl
  | cons m p ih =>
    cases es with
    | nil => rfl
    | cons e es => rw [gather,column,column_scale,ih,List.map_cons,Pivot54.step]

/-- The seed test accepts the expression which divides a row exactly. -/
theorem same_ok (gs : List (Expr a)) (p : Threshold) :
    Seed69.same l m (gs.map (column l (List.finRange m)))
      (scale (((p.1+1 : Nat) : Rat)⁻¹) (gather gs p.2)) p = true := by
  have nz : ((p.1+1 : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos _))
  unfold Seed69.same
  simp only [List.all_eq_true,beq_iff_eq,column_scale,column_gather]
  intro j _ i _
  simp only [Sweep.Flags.mul,Sweep.Flags.times]
  rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ nz,Rat.one_mul]

/-! ### 2. Generated observations -/

abbrev Graph (A : Type) := List A → Term → Sign × Threshold

/-- The recipe reads zero at a zero sign. Generated recipes do. -/
def Clean (g : Graph A) := ∀ cs t, (g cs t).1 = .zero → (g cs t).2.2 = []

variable (prior : B → A) (common : List (Expr a)) (V : B → List (Expr a)) (g : Graph A)

def sources (w : List B) : List (Expr a) :=
  common.map bare ++ (List.finRange w.length).flatMap fun i => (V (w.get i)).map (place i.val)

def entry (w : List B) (t : Term) : Sign × Expr a :=
  let r := g (w.map prior) t
  (r.1,scale (((r.2.1+1 : Nat) : Rat)⁻¹) (gather (sources common V w) r.2.2))

def table (bs : List B) (T : Tests) : List (List B × Term × Sign × Expr a) :=
  T.flatMap fun p => (Lead52.patterns bs p.1).map fun w => (w,p.2,entry prior common V g w p.2)

theorem entry_zero (clean : Clean g) (w : List B) (t : Term)
    (z : (entry prior common V g w t).1 = .zero) :
    entry prior common V g w t = (.zero,.empty) := by
  have e := clean (w.map prior) t z
  apply Prod.ext z
  simp only [entry,e]
  cases sources common V w <;> rfl

theorem sources_columns (w : List B) :
    (sources common V w).map (column l (List.finRange w.length)) =
      common.map (column l (n:=w.length) []) ++
      (List.finRange w.length).flatMap fun i => (V (w.get i)).map (column l [i]) := by
  simp only [sources,List.map_append,List.map_map,List.map_flatMap,Function.comp_def,
    column_bare,column_place]

variable [DecidableEq B]

theorem observe_eq (clean : Clean g) (u : Menu B a) (bs : List B) (full : ∀ b, b ∈ bs) (T : Tests)
    (made : u.observations = table prior common V g bs T) (w : List B) (t : Term)
    (mem : t ∈ Lead52.termsAt T w.length) :
    observe u w t = entry prior common V g w t := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hp,len⟩ := List.mem_filter.mp hp
  have len : p.1 = w.length := eq_of_beq len
  have here : (w,p.2,entry prior common V g w p.2) ∈ u.observations := by
    rw [made]
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
      ⟨w,by rw [len]; exact Lead52.listed w bs full,rfl⟩⟩
  unfold observe
  cases e : u.observations.find? (fun v => v.1 == w && Tree.same v.2.1 p.2) with
  | none =>
    have no := List.find?_eq_none.mp e _ here
    simp [(Tree.same_iff p.2 p.2).mpr rfl] at no
  | some v =>
    have hit := List.find?_some e
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    have inside := List.mem_of_find?_eq_some e
    rw [made] at inside
    obtain ⟨q,_,inside⟩ := List.mem_flatMap.mp inside
    obtain ⟨w',_,rfl⟩ := List.mem_map.mp inside
    obtain ⟨rfl,same⟩ := hit
    have same := (Tree.same_iff ..).mp same
    simp only at same ⊢
    rw [same]
    split
    · rename_i z
      exact (entry_zero prior common V g clean _ _ z).symm
    · rfl

theorem observations_eq (clean : Clean g) (u : Menu B a) (bs : List B) (full : ∀ b, b ∈ bs)
    (T : Tests) (made : u.observations = table prior common V g bs T) (w : List B) :
    Marks68.observations u T w =
      (Lead52.termsAt T w.length).map (entry prior common V g w) :=
  List.map_congr_left fun t mem => observe_eq prior common V g clean u bs full T made w t mem

/-! ### 3. The tests of the decoder -/

omit [DecidableEq B] in
theorem pattern_length (bs : List B) (i : Nat) (w : List B) (mem : w ∈ Lead52.patterns bs i) :
    w.length = i := by
  induction i generalizing w with
  | zero => simp [Lead52.patterns] at mem; simp [mem]
  | succ i ih =>
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simp [ih v hv]

variable (C : Syntax60.Cert A B) (u : Menu B a)

/-- Signs agree at every word of new records, canonical or not. -/
theorem signs (clean : Clean g) (q : Cert64.Chain A)
    (made : u.observations = table C.l.prior common V g C.l.new C.tests)
    (old : ∀ cs, Marks68.previous q cs =
      (Lead52.termsAt C.tests cs.length).map fun t => (g cs t).1) :
    Marks68.check C u q = true := by
  unfold Marks68.check Marks68.checkTable
  simp only [List.all_eq_true,beq_iff_eq]
  intro i _ w _
  rw [old,observations_eq _ _ _ _ clean u _ C.l.allB _ made,List.length_map,List.map_map]
  rfl

theorem rows_ok (gs : List Col) (ts : List Term) (f : Term → Sign × Expr a)
    (h : Term → Sign × Threshold)
    (ok : ∀ t ∈ ts, (f t).1 = (h t).1 ∧ Seed69.same l m gs (f t).2 (h t).2 = true) :
    Seed69.rows l m gs (ts.map f) (ts.map h) = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have now := ok t List.mem_cons_self
    simp only [List.map_cons,Seed69.rows,Bool.and_eq_true,beq_iff_eq]
    exact ⟨now,ih fun s hs => ok s (List.mem_cons_of_mem _ hs)⟩

variable [DecidableEq A]

/-- Columns agree at every canonical word, for any choice of columns at
the other records. Zero signs are included. -/
theorem seeds (clean : Clean g) (v : Menu A a) (r : Recipe A) (support : List Nat)
    (made : u.observations = table C.l.prior v.common V g C.l.new C.tests)
    (canonical : ∀ x, V (C.l.extend x) = Truth67.slots v (some x))
    (old : ∀ cs, r.table cs = (Lead52.termsAt C.tests cs.length).map (g cs)) :
    Seed69.checkRows C l u v r support = true := by
  unfold Seed69.checkRows
  simp only [List.all_eq_true]
  intro i _ cs mem
  obtain rfl := pattern_length _ _ _ mem
  unfold Seed69.test
  rw [observations_eq _ _ _ _ clean u _ C.l.allB _ made,old,List.length_map]
  apply rows_ok
  intro t _
  have prior : (cs.map C.l.extend).map C.l.prior = cs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id cs]
    exact List.map_congr_left fun x _ => C.l.legal x
  refine ⟨by simp only [entry,prior],?_⟩
  have cols : Seed69.cols l v cs.length cs =
      (sources v.common (V ∘ C.l.extend) cs).map (column l (List.finRange cs.length)) := by
    rw [sources_columns]
    unfold Seed69.cols
    rw [List.flatMap_def,List.flatMap_def]
    congr 2
    apply List.map_congr_left
    intro i _
    simp [canonical]
  have moved : sources v.common V (cs.map C.l.extend) =
      sources v.common (V ∘ C.l.extend) cs := by
    unfold sources
    congr 1
    have len : (cs.map C.l.extend).length = cs.length := List.length_map _
    apply List.ext_getElem?
    intro j
    congr 1
    rw [List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  rw [cols]
  simp only [entry,prior,moved]
  exact same_ok l _ _

omit [DecidableEq A] in
/-- The first stage reads constants. Their values are zero, so the
generated expressions are syntactically empty at every word. -/
theorem start (g : Graph A) (nil : ∀ cs t, (g cs t).2.2 = [])
    (made : u.observations = table C.l.prior common V g C.l.new C.tests) :
    Seed69.check C u = true := by
  unfold Seed69.check Seed69.checkTable
  simp only [List.all_eq_true]
  intro i _ cs _ p mem
  rw [observations_eq _ _ _ _ (fun cs t _ => nil cs t) u _ C.l.allB _ made] at mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  simp only [entry,nil]
  cases sources common V (cs.map C.l.extend) <;> rfl

end EH26.Frame.Records74
