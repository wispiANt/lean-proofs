module

public import EH26.Order71Marks

/-! The generated menu fails on no word exactly when the two sides
of every legal change, evaluated at the physical positions of the word,
have the same linear type. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Exact75
open Std Lean.Grind Linear Describe60 Symbols61 Pass62 Erdos838.Group
open Sweep hiding orient
open Sweep.Flags
open EH25.SweepOnline (orient orient_map orient_twice)
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Cert50 (Tests)
open Marks68 (atVisit physical_indices observe observations roles_eq)
open Report68 (physical)
open scoped Pivot Classical
set_option maxHeartbeats 1000000
set_option quotPrecheck false
variable {k d a c : Nat} {B : Type} [DecidableEq B]
  (O : Pivot.OrderTable (Order69.Label a)) (l : Block k d) (x : Matrix R k d)
  (h : Independent x l) (u : Truth67.Menu B a) (T : Tests) (back : Bool)
  (decode : Fin c → B) (rows : Slots68.Rows c a) (legal : Fin c → Fin c → Bool)

local notation "ev" => Truth70.eval O l x h

/-- One side of a pivot comparison. The original word lists its option,
the changed word its own column and the common record. -/
def side (w : Word c) (s : Bool) : List (Formal Nat R) :=
  Cert50.nonzero (Order71.marks O l x h u T back w.n (decode ∘ colors w s)) ++
  ((if s then rows.column w.alt else rows.optionCol (w.color w.p) w.alt).map
      (ev w.n [pos back w.n w.p]) ++
    ((List.range w.p).reverse.flatMap (fun i =>
        (rows.column (w.color i)).map (ev w.n [pos back w.n i])) ++
      if s then rows.common.map (ev w.n []) else
        (rows.optionQ (w.color w.p) w.alt).map (ev w.n [pos back w.n w.p])))

variable (n : Nat) (g : Nat → Fin c)
local notation "val'" => fun n => Symbols61.value (Fit70.keysFor back O n) (basis x l h)
local notation "val" => Symbols61.value (Fit70.keysFor back O n) (basis x l h)

/-- Order71.onTuple without a code for every color. -/
theorem onTuple (is : List (Fin n)) :
    let js := orient back (is.map (atVisit back n))
    (observe l u T back decode n js (js.map g)).map val =
      Cert50.nonzero (((T.filter (fun p => p.1 == is.length)).map fun p => (is,p.2)).map
        (Truth70.mark O l x h u (physical back n (decode ∘ g)))) := by
  have colors : (orient back ((orient back (is.map (atVisit back n))).map g)).map decode =
      is.map ((decode ∘ g) ∘ atVisit back n) := by
    rw [orient_map back g,orient_twice]
    simp [List.map_map,Function.comp_def]
  dsimp only
  simp only [observe,roles_eq,colors]
  simp only [observations,Lead52.termsAt,List.length_map,
    List.map_map,Function.comp_def,Order71.value_column,Truth70.mark,Marks68.lookup,Report68.length]
  generalize T.filter (fun p => p.1 == is.length) = ts
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    simp only [Cert50.nonzero,List.map_cons,List.filterMap_cons] at *
    by_cases h0 : (Truth67.observe u (is.map (fun i => decode (g (atVisit back n i)))) p.2).1 = .zero <;>
      simp [h0] at ih ⊢ <;> exact ih

variable {D L : Type} {r : Nat} (m : Pivot57.Menu c r D L (Fin l.length))

theorem nonzero_eq (dir : m.back = back) :
    ((m.tuples n).flatMap fun xs => observe l u T back decode n xs (xs.map g)).map val =
    Cert50.nonzero (Order71.marks O l x h u T back n (decode ∘ g)) := by
  rw [Order71.marks,Word53.labels,Pivot57.Menu.tuples,dir,physical_indices,Cert50.parts_map]
  simp only [List.flatMap_map,List.map_flatMap,Cert50.nonzero,List.filterMap_flatMap]
  apply congrArg (fun g => (Cert50.parts (List.finRange n)).flatMap g)
  funext is
  exact onTuple O l x h u T back decode n g is

local notation "M" => Pivot69.menu l u T back decode rows legal

/-- Condition 1 of Pass73.good_iff as equality of linear types. -/
theorem exact_iff (ord : Truth70.Valid O) (al : Pivot69.Aligned u T back decode rows legal) :
    (∀ w, ¬Fails (Pivot.weighted (M).table)
      (Pivot.reader (direction l x h) (Fit70.order back O)) (Pivot69.cap T) w) ↔
    ∀ w : Word c, legal (w.color w.p) w.alt = true →
      cone (side O l x h u T back decode rows w false) =
      cone (side O l x h u T back decode rows w true) := by
  have ok : OrderChecks (Pivot.reader (direction l x h) O) 3 := ⟨ord.irr,ord.total,ord.trans⟩
  apply forall_congr'
  intro w
  have check := Fit70.checks back O (direction l x h) ok w.n
  let fit := Fit70.fits back O (M) (direction l x h) w.n ok
    (Pivot69.nd l back u T decode rows legal) (Pivot69.z l back u T decode rows legal)
  let S := fun s => Symbols61.side (M) (Fit70.keysFor back O w.n) (Fit70.order back O)
    (basis x l h) fit w rfl s
  apply (((Pivot.fixed_iff (M).table (M).cat (direction l x h) (Fit70.order back O) _ w check).trans
    (agrees_iff _ _ _ _ check)).symm.trans ((M).fixed_iff w _ _ (S false) (S true))).trans
  by_cases leg : legal (w.color w.p) w.alt = true
  · have mt := Order71.matched O l u T back decode rows legal w.n al
    have reads (s : Bool) : ((M).entries w).map (S s).value =
        side O l x h u T back decode rows w s := by
      have tests : (((M).tuples w.n).flatMap ((M).observations w)).map (S s).value =
          Cert50.nonzero (Order71.marks O l x h u T back w.n (decode ∘ colors w s)) :=
        (Pivot67.tests legal (M) _ _ _ _ fit mt w rfl leg s).trans
          (nonzero_eq O l x h u T back decode w.n (colors w s) (M) rfl)
      have one (e : Truth67.Expr a) (i : Nat) (hi : i < w.n) :
          val' w.n (Truth67.column l (Slots68.roles w.n back i) e) = ev w.n [pos back w.n i] e := by
        refine (Order71.value_column O l x h back _ e).trans ?_
        simp [Slots68.roles,hi]
      have common (e : Truth67.Expr a) :
          val' w.n (Truth67.column l ([] : List (Fin w.n)) e) = ev w.n [] e :=
        Order71.value_column O l x h back [] e
      have proj (xs : List (Pivot.Column (Order69.Label a) (Fin l.length))) :
          xs.map (S s).value = (xs.map ((Fit70.keysFor back O w.n).project w.p s)).map (val' w.n) := by
        rw [show (S s).value = val' w.n ∘ (Fit70.keysFor back O w.n).project w.p s from
          Symbols61.side_value (M) _ _ _ fit w rfl s,List.map_map]
      simp only [Pivot57.Menu.entries,List.map_append,tests,side]
      congr 2
      · rw [proj,mt.here w rfl leg s]
        cases s <;> simp only [Slots68.blocks,List.map_map,Bool.false_eq_true,if_false,if_true] <;>
          exact List.map_congr_left fun e _ => one e _ w.hp
      · congr 1
        · rw [List.map_flatMap,List.flatMap_def,List.flatMap_def]
          apply congrArg List.flatten
          apply List.map_congr_left
          intro i hi
          have lt : i < w.p := List.mem_range.mp (List.mem_reverse.mp hi)
          rw [proj,mt.past w rfl leg s i lt]
          simp only [Slots68.blocks,List.map_map]
          exact List.map_congr_left fun e _ => one e i (Nat.lt_trans lt w.hp)
        · rw [proj,mt.last w rfl leg s]
          cases s
          · simp only [Slots68.blocks,List.map_map,Bool.false_eq_true,if_false]
            exact List.map_congr_left fun e _ => one e _ w.hp
          · simp only [Slots68.blocks,List.map_map,if_true]
            exact List.map_congr_left fun e _ => common e
    rw [reads,reads]
    exact ⟨fun h _ => h,fun h => h leg⟩
  · have none : (M).entries w = [] := Pivot67.empty legal _ w (by simpa using leg)
    rw [none]
    exact ⟨fun _ h => absurd h leg,fun _ => rfl⟩

end EH26.Frame.Exact75
