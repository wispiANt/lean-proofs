module

public import EH26.FrameMixed
public import EH26.Pivot54

/-! Compile local menus to the compression table. Occurrences
are kept in game order, including repetitions and empty subtuples. -/

@[expose] public section
namespace EH26.Frame.Pivot57
open EH26.Sweep EH26.Sweep.Flags Erdos838.Group
open scoped Pivot
variable {A r : Nat} {D L I : Type}

structure Menu (A r : Nat) (D L I : Type) where
  back : Bool
  datum : Enum D
  labels : Enum L
  arity : D → Nat
  anchor : D → Bool → L → Coef I
  entry : D → Bool → L → Nat → Coef I
  obs : Fin A → Fin A → List (Fin A × Ordering) → List D
  col : Fin A → Fin A → List D
  earlier : Fin A → Fin A → Fin A → List D
  common : Fin A → Fin A → List D

namespace Menu
variable (m : Menu A r D L I) (w : Word A)

def emit (a b : Fin A) (ps : List (Fin A × Ordering)) : List D :=
  m.obs a b ps ++ match ps with
    | [] => m.col a b ++ m.common a b
    | [(c,.lt)] => m.earlier a b c
    | _ => []

def table : Pivot.Base A D L I where
  arity := m.arity
  anchor := m.anchor
  entry := m.entry
  allowed d a b ps := d ∈ m.emit a b ps

def cat [DecidableEq D] : Pivot.Catalog m.table :=
  ⟨m.datum,m.labels,fun d a b ps => inferInstanceAs (Decidable (d ∈ m.emit a b ps))⟩

def atRank (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def roles (xs : List Nat) := xs.map fun i => (w.color i, rel i w.p)

def block (xs : List Nat) (ds : List D) :=
  (ds.filter fun d => decide (m.arity d = xs.length ∧ xs.length ≤ r)).map fun d =>
    Pivot.column m.table w (.atom (d,1) (atRank xs))

def observations (xs : List Nat) :=
  m.block w xs (m.obs (w.color w.p) w.alt (roles w xs))

def past (i : Nat) := m.block w [i] (m.earlier (w.color w.p) w.alt (w.color i))

open EH25.SweepOnline (orient_twice)

/-- Enumerate observation blocks in physical order. Each block itself
uses increasing play ranks, even when the sweep runs backwards. -/
def tuples (n : Nat) := (Cert50.parts (EH25.SweepOnline.orient m.back (List.range n))).map (EH25.SweepOnline.orient m.back)

theorem mem_tuples (n : Nat) (xs : List Nat) :
    xs ∈ m.tuples n ↔ xs ∈ Cert50.parts (List.range n) := by
  rw [tuples,List.mem_map,Cert50.parts_mem]
  constructor
  · rintro ⟨ys,h,rfl⟩
    have sub := Cert50.parts_mem.mp h
    cases e : m.back <;> simp [e,EH25.SweepOnline.orient] at sub ⊢
    · exact sub
    · simpa using sub.reverse
  intro h
  refine ⟨EH25.SweepOnline.orient m.back xs,Cert50.parts_mem.mpr ?_,orient_twice _ _⟩
  cases m.back <;> simp [EH25.SweepOnline.orient] <;> exact h

def entries :=
  (m.tuples w.n).flatMap (m.observations w) ++
    (m.block w [] (m.col (w.color w.p) w.alt) ++
      ((List.range w.p).reverse.flatMap (m.past w) ++
        m.block w [] (m.common (w.color w.p) w.alt)))

theorem at_get (xs : List Nat) (i : Nat) (hi : i < xs.length) : atRank xs i = xs[i] := by
  simp [atRank,List.getElem?_eq_getElem hi]

theorem roles_eq (xs : List Nat) :
    roles w xs = pattern w (atRank xs) xs.length := by
  apply List.ext_getElem
  · simp [roles,pattern]
  intro i hi hj
  simp [roles] at hi
  simp [roles,pattern,at_get xs i hi]

theorem map_sub {k n : Nat} {j : Nat → Nat} (strict : Strict j k)
    (fits : ∀ i, i < k → j i < n) : ((List.range k).map j).Sublist (List.range n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_singleton]
    apply List.Sublist.trans _ (List.range_sublist.mpr (fits k (by omega)))
    rw [List.range_succ]
    exact (ih (fun u v h e => strict u v h (by omega))
      (fun i hi => strict i k hi (by omega))).append_right _

theorem entries_iff (x : Pivot.Column L I) :
    x ∈ m.entries w ↔ ∃ xs ∈ Cert50.parts (List.range w.n),
      x ∈ m.block w xs (m.emit (w.color w.p) w.alt (roles w xs)) := by
  have nil : [] ∈ Cert50.parts (List.range w.n) := Cert50.parts_mem.mpr (by simp)
  have single (i : Nat) (hi : i < w.p) : [i] ∈ Cert50.parts (List.range w.n) :=
    Cert50.parts_mem.mpr (by simp [Nat.lt_trans hi w.hp])
  have empty : m.block w [] (m.emit (w.color w.p) w.alt (roles w [])) =
      m.observations w [] ++ (m.block w [] (m.col (w.color w.p) w.alt) ++
      m.block w [] (m.common (w.color w.p) w.alt)) := by
    simp [block,observations,emit,roles]
  have one (i : Nat) (hi : i < w.p) :
      m.block w [i] (m.emit (w.color w.p) w.alt (roles w [i])) =
      m.observations w [i] ++ m.past w i := by
    simp [block,observations,emit,roles,rel,hi,past]
  simp only [entries,mem_tuples,List.mem_append,List.mem_flatMap,List.mem_reverse,List.mem_range]
  constructor
  · rintro (⟨xs,hx,h⟩ | h | ⟨i,hi,h⟩ | h)
    · refine ⟨xs,hx,?_⟩
      unfold emit block
      rw [List.filter_append,List.map_append]
      exact List.mem_append_left _ h
    · exact ⟨[],nil,by rw [empty]; exact List.mem_append_right _ (List.mem_append_left _ h)⟩
    · exact ⟨[i],single i hi,by rw [one i hi]; exact List.mem_append_right _ h⟩
    · exact ⟨[],nil,by rw [empty]; exact List.mem_append_right _ (List.mem_append_right _ h)⟩
  rintro ⟨xs,hx,h⟩
  cases xs with
  | nil =>
    rw [empty,List.mem_append,List.mem_append] at h
    rcases h with h | h | h
    · exact .inl ⟨[],hx,h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  | cons i xs =>
    cases xs with
    | cons j ys =>
      exact .inl ⟨_,hx,by simpa [emit,roles,observations] using h⟩
    | nil =>
      by_cases hi : i < w.p
      · rw [one i hi,List.mem_append] at h
        exact h.elim (fun e => .inl ⟨_,hx,e⟩) (fun e => .inr (.inr (.inl ⟨i,hi,e⟩)))
      refine .inl ⟨_,hx,?_⟩
      by_cases eq : i = w.p <;> simpa [emit,roles,rel,hi,eq,observations] using h

variable [DecidableEq D]

theorem covered (x : Pivot.Column L I) (hx : x ∈ m.entries w) :
    Span (Pivot.generators m.table m.cat w r) x := by
  obtain ⟨xs,hxs,h⟩ := (m.entries_iff w x).mp hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  obtain ⟨mem,lim⟩ := List.mem_filter.mp hd
  obtain ⟨arity,small⟩ := of_decide_eq_true lim
  have sub := Cert50.parts_mem.mp hxs
  have ord := List.pairwise_iff_getElem.mp (List.Pairwise.sublist sub List.pairwise_lt_range)
  apply Pivot.generator_complete
  change Good (Pivot.weighted m.table) r w (d,1) (atRank xs)
  constructor
  · exact Nat.le_trans (Nat.le_of_eq arity) small
  · change ∀ i, i < m.arity d → atRank xs i < w.n
    rw [arity]
    intro i hi
    rw [at_get xs i hi]
    exact List.mem_range.mp (sub.subset (List.getElem_mem hi))
  · change Strict _ (m.arity d)
    rw [arity]
    intro i j ij hj
    have hi := Nat.lt_trans ij hj
    rw [at_get _ _ hi,at_get _ _ hj]
    exact ord i j hi hj ij
  · change d ∈ m.emit _ _ (pattern w _ (m.arity d))
    rw [arity,← roles_eq]
    exact mem

theorem included (x : Pivot.Column L I) (hx : x ∈ Pivot.generators m.table m.cat w r) :
    x ∈ m.entries w := by
  obtain ⟨d,_,h⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have ok := (Pivot.legal_iff m.table m.cat w r d j 1).mp (List.mem_filter.mp hj).2
  let xs := (List.range (m.arity d)).map j
  have len : xs.length = m.arity d := by simp [xs]
  apply (m.entries_iff w _).mpr
  refine ⟨xs,Cert50.parts_mem.mpr (map_sub ok.strict ok.fits),List.mem_map.mpr ⟨d,?_,?_⟩⟩
  · apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true ⟨len.symm,Nat.le_trans (Nat.le_of_eq len) ok.small⟩⟩
    have e : roles w xs = pattern w j (m.arity d) := by
      simp [roles,xs,List.map_map,pattern,Function.comp_def]
    rw [e]
    exact ok.available
  apply Pivot.column_ext
  intro i hi
  have lt : i < xs.length := len.symm ▸ (show i < m.arity d from hi)
  rw [at_get xs i lt]
  simp [xs]

theorem spanning (x : Pivot.Column L I) :
    Span (m.entries w) x ↔ Span (Pivot.generators m.table m.cat w r) x :=
  ⟨fun h => generated _ h .nil (m.covered w) (fun _ _ => Span.sum) (fun a _ => Span.scale a),
   fun h => generated _ h .nil (fun y hy => .gen (m.included w y hy))
      (fun _ _ => Span.sum) (fun a _ => Span.scale a)⟩

open Lean.Grind Std Linear
variable (d : Directions I) (o : Pivot.OrderTable L)
    {M : Type} [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M]
    [OrderedAdd M]

abbrev Read (M : Type) [IntModule M] [LT M] (s : Bool) :=
  Pivot54.Side d (Pivot.names d o m.labels w.n s) (Pivot.generators m.table m.cat w r) M

theorem fixed_iff (l : m.Read w d o M false) (q : m.Read w d o M true) :
    Pivot.fixed m.table m.cat d o r w = true ↔
    cone ((m.entries w).map l.value) = cone ((m.entries w).map q.value) := by
  exact Pivot54.check_iff l q (m.entries w) (m.spanning w)

variable [DecidableEq L]

/-- From finite represented comparisons to every play length, without
requiring the witnesses on large words to extend the bounded ones. -/
theorem all_words
    (passed : Pivot.test m.table m.cat d o r = true)
    (l : m.Read w d o M false) (q : m.Read w d o M true) :
    cone ((m.entries w).map l.value) = cone ((m.entries w).map q.value) := by
  classical
  obtain ⟨ord,no⟩ := (Pivot.test_iff ..).mp passed
  exact (m.fixed_iff w d o l q).mp
    ((Pivot.fixed_iff _ _ _ _ _ _ (three_indices _ ord _)).mpr
      ((agrees_iff _ _ _ _ (three_indices _ ord _)).mpr (no w)))

end Menu

open Std Lean.Grind Linear Erdos838.Sweep
variable {Z B C Y G M F : Type}
    [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]
    (m : Menu A r D L I) [DecidableEq D] (d : Directions I) (o : Pivot.OrderTable L)
    (g : Game Z B C Y G M (Row → Prop)) (code : C → Fin A)

def word (w : Nat → C) (i : Nat) (hi : i < g.n) (c : C) : Word A :=
  ⟨g.n,i,hi,code ∘ w,code c⟩

/-- Single-side slot decoding. The observation order is the sublist
order in Cert50.parts. A common and a pivot block both use the anchor
with no additional roles. -/
structure Slots (u : Word A) (f : Pivot.Column L I → M)
    (lower col : List M) (earlier : Nat → List M) (common : List M) : Prop where
  tests : ((m.tuples u.n).flatMap (m.observations u)).map f = lower
  here : (m.block u [] (m.col (u.color u.p) u.alt)).map f = col
  past : ∀ j, j < u.p → (m.past u j).map f = earlier j
  last : (m.block u [] (m.common (u.color u.p) u.alt)).map f = common

theorem ranks (h : List (Visit Z B)) (ord : Data.Ordered h) :
    h.map Visit.i = (List.range h.length).reverse := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    obtain ⟨e,k⟩ := ord
    simp [e,ih k,List.range_succ]

/-- Slot equations only, no type comparison between boards. -/
def Represents :=
  ∀ w : Nat → C, (∀ i, i < g.n → g.allowed i (w i)) →
    ∀ i (hi : i < g.n) c, g.allowed i c →
      let u := word g code w i hi c
      let w' := pivot w i c
      ∃ (l : m.Read u d o M false) (q : m.Read u d o M true),
        Slots m u l.value (g.lower w) (g.optionCol w i c) (g.col w) (g.optionQ w i c) ∧
        Slots m u q.value (g.lower w') (g.col w' i) (g.col w') (g.common w')

end EH26.Frame.Pivot57
