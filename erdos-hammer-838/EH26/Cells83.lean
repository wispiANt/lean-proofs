module

public import EH26.Pivot83

/-! A pass stores every entry of a pivot
comparison at an offset which depends on the colors only. So the pair test at
the computed address table is an equality of linear types between two explicit
lists of stored entries. Only the lengths of the stored entries are used. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Pivot83
open Std Trajectory Linear Cert50 Entries75 Side75 Transfer75 Place49 Natural
open EH25.SweepOnline (orient orient_map orient_twice)
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Pass62 (inv)
open Erdos838.Group (Word)

/-- Entry j of a stored list. -/
def cell {G : Type} [Zero G] (xs : List G) (j : Nat) : G := xs[j]?.getD 0

/-- Consecutive entries from an offset. -/
def cells {G : Type} [Zero G] (xs : List G) (start size : Nat) : List G :=
  (List.range size).map fun j => cell xs (start+j)

theorem cells_split {G : Type} [Zero G] (xs : List G) {o k : Nat} (h : o + k ≤ xs.length) :
    xs = xs.take o ++ cells xs o k ++ xs.drop (o+k) := by
  have mid : cells xs o k = (xs.drop o).take k := by
    apply List.ext_getElem
    · simp [cells]; omega
    · intro i hi hj
      have lt : i < k := by simpa [cells] using hi
      have b : o + i < xs.length := by omega
      simp [cells,cell,b]
  rw [mid,List.append_assoc]
  conv => lhs; rw [← List.take_append_drop o xs,← List.take_append_drop k (xs.drop o),List.drop_drop]

section cut
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  (C : Syntax60.Cert A B) (c : Index → B) (a : Entries (Group F))

/-- Offset of the option block for y at a position of color x. -/
def start (x y : B) : Nat :=
  C.recipe.oldLocal + C.layout.dim x + C.widths (Table66.prefixOf C.l.new y)

/-- The stored entries as a scheme in traversal order. Frames play no part in
the pivot comparison, so none is accepted. -/
def desk : Scheme F A B (Group F) Unit Unit where
  dim := C.layout.dim
  colors := C.l.new
  full := C.l.allB
  frame _ := False
  inSpan _ _ _ := False
  coords _ _ _ _ := fun _ => 0
  change _ _ _ := fun _ _ => 0
  identity := fun _ _ h => h.elim
  transforms := fun _ _ _ _ _ h => h.elim
  color i := c (direction C.l.back i)
  prior := C.l.prior
  cell _ _ := False
  readQ _ := []
  q := cells a.common C.recipe.oldCommon C.size
  u i := fun r => cell (a.site (direction C.l.back i)) (C.recipe.oldLocal + r.val)
  optionQ i y := cells (a.site (direction C.l.back i))
    (start C (c (direction C.l.back i)) y + C.layout.dim y) C.size
  optionCol i y := fun r => cell (a.site (direction C.l.back i))
    (start C (c (direction C.l.back i)) y + r.val)

variable {C c a} {τ : Index → Tape F}

theorem desk_color : (desk C c a).color ∘ direction C.l.back = c := by
  funext x
  exact congrArg c (Profile50.involution C.l.back x)

theorem vector_cells {G : Type} [Zero G] (xs : List G) (o n : Nat) :
    vector (fun r : Fin n => cell xs (o + r.val)) = cells xs o n := by
  apply List.ext_getElem
  · simp [vector,cells]
  · intro i _ _
    simp [vector,cells]

theorem dims_le (y : B) : C.layout.dim y ≤ (C.l.new.map C.layout.dim).sum := by
  suffices ∀ l : List B, y ∈ l → C.layout.dim y ≤ (l.map C.layout.dim).sum from this _ (C.l.allB y)
  intro l m
  induction l with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl | k
    · omega
    · exact Nat.le_trans (ih k) (Nat.le_add_left _ _)

theorem widths_split (y : B) : C.widths (Table66.prefixOf C.l.new y) + (C.layout.dim y + C.size) ≤
    C.widths C.l.new := by
  have t := cut_at C.l.new y (C.l.allB y)
  have e : C.widths C.l.new = C.widths (Table66.prefixOf C.l.new y) + (C.layout.dim y + C.size +
      C.widths (C.l.new.drop (C.l.new.idxOf y + 1))) := by
    conv => lhs; rw [t]
    simp [Syntax60.Cert.widths,Table66.prefixOf]
  omega

variable (common : a.common.length = C.recipe.oldCommon + C.size)
  (width : ∀ i, (a.site i).length = Fill62.block C)
include common width

theorem desk_packed {count : List B → Nat} (counted : ∀ xs, Increasing xs →
      (nonzero ((parts xs).flatMap (actual C.tests τ))).length = count (xs.map c)) :
    Packed (desk C c a) C.l.back C.tests τ a
      (Table66.offsets (Table66.prefixOf C.l.new) C (count ∘ orient C.l.back)) := by
  have room (x y : B) : start C x y + (C.layout.dim y + C.size) ≤ Fill62.block C := by
    have h₁ := widths_split (C:=C) y
    have h₂ := dims_le (C:=C) x
    unfold start Fill62.block
    omega
  refine ⟨fun xs inc => ?_,common,?_,fun i => width _,fun i => ?_,fun i y _ => ?_⟩
  · refine (counted _ (turn_inc C.l.back inc)).trans ?_
    change count _ = count (orient C.l.back _)
    congr 1
    simp only [turn,List.map_map,orient_map]
    rfl
  · exact ⟨_,_,cells_split a.common (Nat.le_of_eq common.symm),by
      rw [List.length_take,common]; exact Nat.min_eq_left (Nat.le_add_right _ _)⟩
  · have le : C.recipe.oldLocal + C.layout.dim (c (direction C.l.back i)) ≤
        (a.site (direction C.l.back i)).length := by
      rw [width,Fill62.block]
      have := dims_le (C:=C) (c (direction C.l.back i))
      omega
    refine ⟨(a.site (direction C.l.back i)).take C.recipe.oldLocal,
      (a.site (direction C.l.back i)).drop
        (C.recipe.oldLocal + C.layout.dim (c (direction C.l.back i))),?_,?_⟩
    · change a.site (direction C.l.back i) = _ ++ vector (fun r : Fin _ => cell _ (_ + r.val)) ++ _
      rw [vector_cells]
      exact cells_split _ le
    · rw [List.length_take]
      exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) le)
  · have le := room (c (direction C.l.back i)) y
    rw [← width (direction C.l.back i)] at le
    refine ⟨(a.site (direction C.l.back i)).take (start C (c (direction C.l.back i)) y),
      (a.site (direction C.l.back i)).drop
        (start C (c (direction C.l.back i)) y + C.layout.dim y + C.size),?_,?_,?_⟩
    · change a.site (direction C.l.back i) = _ ++ vector (fun r : Fin _ => cell _ (_ + r.val)) ++
        cells _ _ _ ++ _
      rw [vector_cells]
      have one := cells_split (a.site (direction C.l.back i))
        (o:=start C (c (direction C.l.back i)) y) (k:=C.layout.dim y + C.size) le
      have two : cells (a.site (direction C.l.back i)) (start C (c (direction C.l.back i)) y)
          (C.layout.dim y + C.size) =
          cells (a.site (direction C.l.back i)) (start C (c (direction C.l.back i)) y) (C.layout.dim y) ++
          cells (a.site (direction C.l.back i))
            (start C (c (direction C.l.back i)) y + C.layout.dim y) C.size := by
        unfold cells
        rw [Menu76.cut]
        simp only [Nat.add_assoc]
      rw [two] at one
      simpa only [List.append_assoc,Nat.add_assoc] using! one
    · rw [List.length_take]
      exact Nat.min_eq_left (by omega)
    · simp [desk,cells]

theorem desk_pivots (rule : Ruled C c τ a) :
    (desk C c a).Pivots (lower (desk C c a) C.l.back C.tests τ a) := by
  obtain ⟨count,counted,test⟩ := rule
  have ad := (desk_packed common width counted).addresses
  have e : (desk C c a).q.length = C.size := by simp [desk,cells]
  rw [e] at ad
  refine (comparison_iff _ C.l.back C.tests τ a _ ad).mp fun xs ys x y => ?_
  have k := test _ _ (turn_inc C.l.back x) (turn_inc C.l.back y)
  simp only [viewed,desk_color]
  exact k

omit common width in
/-- One side of a comparison in stored entries, in the order of `Exact75.side`.
The original word lists its option, the changed word its own column and the
common record. -/
def acts (C : Syntax60.Cert A B) (a : Entries (Group F)) (τ : Index → Tape F) {b : Nat}
    (decode : Fin b → B) (w : Word b) (s : Bool) (f : Nat → Index) : List (Group F) :=
  nonzero ((parts ((List.range w.n).map f)).flatMap (actual C.tests τ)) ++
  ((if s then cells (a.site (f (Pass62.pos C.l.back w.n w.p))) C.recipe.oldLocal (C.layout.dim (decode w.alt))
    else cells (a.site (f (Pass62.pos C.l.back w.n w.p)))
      (start C (decode (w.color w.p)) (decode w.alt)) (C.layout.dim (decode w.alt))) ++
    ((List.range w.p).reverse.flatMap (fun i =>
        cells (a.site (f (Pass62.pos C.l.back w.n i))) C.recipe.oldLocal (C.layout.dim (decode (w.color i)))) ++
      if s then cells a.common C.recipe.oldCommon C.size else
        cells (a.site (f (Pass62.pos C.l.back w.n w.p)))
          (start C (decode (w.color w.p)) (decode w.alt) + C.layout.dim (decode w.alt)) C.size))

/-- **One legal change on the stored entries**, at any two selections with the
two colorings. -/
theorem change_cells [DecidableEq A] {b : Nat} {decode : Fin b → B} (rule : Ruled C c τ a) (w : Word b)
    (leg : Pivot67.compatible C.l decode (w.color w.p) w.alt = true) {f g : Nat → Index}
    (hf : Shown c w.n (tint C.l.back decode w false) f)
    (hg : Shown c w.n (tint C.l.back decode w true) g) :
    ((parts ((List.range w.n).map f)).flatMap (actual C.tests τ)).map Prod.fst =
        ((parts ((List.range w.n).map g)).flatMap (actual C.tests τ)).map Prod.fst ∧
      cone (acts C a τ decode w false f) = cone (acts C a τ decode w true g) := by
  let bk := C.l.back
  let s := seat bk w.n f
  let t := seat bk w.n g
  have ds (i : Nat) : direction bk (s i) = f (Pass62.pos bk w.n i) := Profile50.involution _ _
  have dt (i : Nat) : direction bk (t i) = g (Pass62.pos bk w.n i) := Profile50.involution _ _
  have cs (i : Nat) (hi : i < w.n) : c (direction bk (s i)) = decode (Symbols61.colors w false i) := by
    rw [ds,hf.color _ (pos_lt bk hi),tint,inv bk hi]
  have ct (i : Nat) (hi : i < w.n) : c (direction bk (t i)) = decode (Symbols61.colors w true i) := by
    rw [dt,hg.color _ (pos_lt bk hi),tint,inv bk hi]
  have same (i : Nat) (ne : i ≠ w.p) : Symbols61.colors w true i = w.color i := by
    simp [Symbols61.colors,Erdos838.Sweep.pivot,ne]
  have at' : Symbols61.colors w true w.p = w.alt := by
    simp [Symbols61.colors,Erdos838.Sweep.pivot]
  have at₀ (i : Nat) : Symbols61.colors w false i = w.color i := rfl
  have is : Increasing ((List.range w.n).map s) := by
    have := turn_inc bk (Transfer75.Shown.sorted hf)
    rwa [seat_turn] at this
  have it : Increasing ((List.range w.n).map t) := by
    have := turn_inc bk (Transfer75.Shown.sorted hg)
    rwa [seat_turn] at this
  have piv := desk_pivots common width rule ((List.range w.p).map s) (s w.p)
    ((List.range' (w.p+1) (w.n-(w.p+1))).map s) ((List.range w.p).map t) (t w.p)
    ((List.range' (w.p+1) (w.n-(w.p+1))).map t)
    (by rw [← map_split s w.hp]; exact is) (by rw [← map_split t w.hp]; exact it)
    (by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro i hi
      have lt := List.mem_range.mp hi
      change c (direction bk (s i)) = c (direction bk (t i))
      rw [cs i (Nat.lt_trans lt w.hp),ct i (Nat.lt_trans lt w.hp),same i (Nat.ne_of_lt lt),at₀])
    (by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
      change c (direction bk (s _)) = c (direction bk (t _))
      rw [cs _ (by omega),ct _ (by omega),same _ (by omega),at₀])
    (by
      change C.l.prior (c (direction bk (t w.p))) = C.l.prior (c (direction bk (s w.p)))
      rw [cs _ w.hp,ct _ w.hp,at',at₀]
      exact (of_decide_eq_true leg).symm)
  dsimp only at piv
  rw [← map_split s w.hp,← map_split t w.hp] at piv
  have low (r : Nat → Index) : lower (desk C c a) C.l.back C.tests τ a ((List.range w.n).map (seat bk w.n r)) =
      (parts ((List.range w.n).map r)).flatMap (actual C.tests τ) := by
    rw [← turn_seat bk w.n r]
    rfl
  rw [low f,low g] at piv
  refine ⟨piv.1,?_⟩
  have past (r : Nat → Index) (z : Nat → Index) (dz : ∀ i, direction bk (r i) = z (Pass62.pos bk w.n i))
      (cz : ∀ i, i < w.p → c (direction bk (r i)) = decode (w.color i)) :
      (List.range w.p).reverse.flatMap (fun i =>
        cells (a.site (z (Pass62.pos bk w.n i))) C.recipe.oldLocal (C.layout.dim (decode (w.color i)))) =
      (desk C c a).earlier ((List.range w.p).map r) := by
    rw [Scheme.earlier,← List.map_reverse,List.flatMap_map,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp (List.mem_reverse.mp hi)
    change _ = vector (fun q : Fin (C.layout.dim (c (direction bk (r i)))) =>
      cell (a.site (direction bk (r i))) (C.recipe.oldLocal + q.val))
    rw [vector_cells,cz i lt,dz]
  have ec : c (direction bk (t w.p)) = decode w.alt := (ct _ w.hp).trans (by rw [at'])
  have es : c (direction bk (s w.p)) = decode (w.color w.p) := cs _ w.hp
  have left : acts C a τ decode w false f =
      nonzero ((parts ((List.range w.n).map f)).flatMap (actual C.tests τ)) ++
        (vector ((desk C c a).optionCol (s w.p) ((desk C c a).color (t w.p))) ++
          ((desk C c a).earlier ((List.range w.p).map s) ++
            (desk C c a).optionQ (s w.p) ((desk C c a).color (t w.p)))) := by
    have k : (desk C c a).color (t w.p) = decode w.alt := ec
    rw [k]
    unfold acts
    simp only [Bool.false_eq_true,if_false]
    rw [past s f ds fun i hi => cs i (Nat.lt_trans hi w.hp)]
    congr 2
    · change _ = vector (fun q : Fin (C.layout.dim (decode w.alt)) =>
        cell (a.site (direction bk (s w.p))) (start C (c (direction bk (s w.p))) (decode w.alt) + q.val))
      rw [vector_cells,es,ds]
    · congr 1
      change _ = cells (a.site (direction bk (s w.p)))
        (start C (c (direction bk (s w.p))) (decode w.alt) + _) _
      rw [es,ds]
  have right : acts C a τ decode w true g =
      nonzero ((parts ((List.range w.n).map g)).flatMap (actual C.tests τ)) ++
        (vector ((desk C c a).u (t w.p)) ++
          ((desk C c a).earlier ((List.range w.p).map t) ++ (desk C c a).q)) := by
    unfold acts
    simp only [if_true]
    rw [past t g dt fun i hi => by rw [ct i (Nat.lt_trans hi w.hp),same i (Nat.ne_of_lt hi)]]
    congr 2
    change _ = vector (fun q : Fin (C.layout.dim (c (direction bk (t w.p)))) =>
      cell (a.site (direction bk (t w.p))) (C.recipe.oldLocal + q.val))
    rw [vector_cells,ec,dt]
  rw [left,right]
  exact piv.2

end cut
end EH26.Frame.Pivot83
