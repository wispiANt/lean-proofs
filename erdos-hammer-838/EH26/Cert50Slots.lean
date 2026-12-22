module

public import EH26.Cert50Step

/-! Assemble the two pivot selectors from fixed-size common and
per-color blocks. Slot numbers are in physical order. Earlier values
are read in reverse traversal order as in the finite game stack. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Natural Trajectory Place49
open EH25.SweepOnline (orient orient_map)

variable {G C A F Z Y : Type}

def segment (start size : Nat) := (List.range size).map (start + ·)

theorem pick_segment [IntModule G] (p q r : List G) :
    pick (p ++ q ++ r) (segment p.length q.length) = q := by
  apply List.ext_getElem
  · simp [pick,segment]
  intro i h m
  simp only [pick,segment,List.getElem_map,List.getElem_range,List.append_assoc,
    Valued.suffix]
  simp [Valued.coordinate,List.getElem?_append_left m,m]

theorem pick_append [IntModule G] (v : List G) (l r : List Nat) :
    pick v (l ++ r) = pick v l ++ pick v r := List.map_append

def front (back : Bool) (ps fs : List C) :=
  if back then fs.reverse else ps

theorem separate (back : Bool) (ps : List C) (i : C) (fs : List C) :
    orient back (ps ++ i::fs) = front back ps fs ++ [i] ++ front back fs ps := by
  cases back <;> simp [orient,front]

structure Offsets (C : Type) where
  count : List C → Nat
  common : Nat
  initial : Nat
  width : C → Nat
  col : C → Nat
  alt : C → C → Nat

namespace Offsets
variable (o : Offsets C) (back : Bool) (dim : C → Nat) (size : Nat)

def base (ps : List C) (i : C) (fs : List C) :=
  o.count (ps ++ i::fs) + o.common + ((front back ps fs).map o.width).sum

def current (ps : List C) (i : C) (fs : List C) :=
  segment (o.base back ps i fs + o.col i) (dim i)

def past (pre : List C) : List C → List C → List Nat
  | [], _ => []
  | i::is, fs => past (pre ++ [i]) is fs ++ o.current back dim pre i (is ++ fs)

def slots : Slots C where
  current ps i fs :=
    segment 0 (o.count (ps ++ i::fs)) ++ (o.current back dim ps i fs ++
      (o.past back dim [] ps (i::fs) ++ segment (o.count (ps ++ i::fs) + o.initial) size))
  option ps i fs b :=
    let start := o.base back ps i fs + o.alt i b
    segment 0 (o.count (ps ++ i::fs)) ++ (segment start (dim b) ++
      (o.past back dim [] ps (i::fs) ++ segment (start + dim b) size))

end Offsets

variable [Field F] [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  (D : Scheme F A C (Group F) Z Y) (back : Bool) (T : Tests) (v : Index → Tape F)
  (a : Entries (Group F)) (o : Offsets C)

def site (i : Index) := a.site (direction back i)

structure Packed : Prop where
  count : ∀ xs, Increasing xs →
    (nonzero (lower D back T v a xs)).length = o.count (xs.map D.color)
  common : a.common.length = o.common
  start : ∃ p r, a.common = p ++ D.q ++ r ∧ p.length = o.initial
  width : ∀ i, (site back a i).length = o.width (D.color i)
  col : ∀ i, ∃ p r, site back a i = p ++ vector (D.u i) ++ r ∧ p.length = o.col (D.color i)
  alt : ∀ i b, D.allowed i b → ∃ p r,
    site back a i = p ++ vector (D.optionCol i b) ++ D.optionQ i b ++ r ∧
    p.length = o.alt (D.color i) b ∧ (D.optionQ i b).length = D.q.length

namespace Packed
variable {D back T v a o} (p : Packed D back T v a o)

theorem vector_eq (D : Scheme F A C (Group F) Z Y) (back : Bool) (T : Tests)
    (v : Index → Tape F) (a : Entries (Group F)) (xs : List Index) :
    (viewed D back T v a xs).vector =
      nonzero (lower D back T v a xs) ++ a.common ++ (orient back xs).flatMap (site back a) := by
  simp only [viewed,Slate.vector,selected,lower,turn,List.flatMap_map]
  rfl

include p

theorem chunk (ps : List Index) (i : Index) (fs : List Index)
    (inc : Increasing (ps ++ i::fs)) (l q r : List (Group F))
    (e : site back a i = l ++ q ++ r) :
    pick (viewed D back T v a (ps ++ i::fs)).vector
      (segment (o.base back (ps.map D.color) (D.color i) (fs.map D.color) + l.length)
        q.length) = q := by
  let w := nonzero (lower D back T v a (ps ++ i::fs)) ++ a.common ++
    (front back ps fs).flatMap (site back a) ++ l
  have len : w.length = o.base back (ps.map D.color) (D.color i) (fs.map D.color) + l.length := by
    have t : (front back ps fs).map D.color = front back (ps.map D.color) (fs.map D.color) := by
      cases back <;> simp [front]
    simp only [w,List.length_append,p.count _ inc,p.common,List.length_flatMap,
      p.width,Offsets.base,List.map_append,List.map_cons]
    rw [← t,List.map_map]
    rfl
  rw [← len]
  have h := pick_segment w q (r ++ (front back fs ps).flatMap (site back a))
  rw [vector_eq,separate,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,e]
  simpa only [w,List.append_assoc] using h

theorem localCol (ps : List Index) (i : Index) (fs : List Index)
    (inc : Increasing (ps ++ i::fs)) :
    pick (viewed D back T v a (ps ++ i::fs)).vector
      (o.current back D.dim (ps.map D.color) (D.color i) (fs.map D.color)) =
      vector (D.u i) := by
  obtain ⟨l,r,e,len⟩ := p.col i
  simpa only [len,Offsets.current,vector,List.length_map,List.length_finRange] using
    p.chunk ps i fs inc l _ r e

theorem history (pre ps fs : List Index) (inc : Increasing (pre ++ ps ++ fs)) :
    pick (viewed D back T v a (pre ++ ps ++ fs)).vector
      (o.past back D.dim (pre.map D.color) (ps.map D.color) (fs.map D.color)) =
      D.earlier ps := by
  induction ps generalizing pre with
  | nil => rfl
  | cons i ps ih =>
    have eq : pre ++ i::ps ++ fs = pre ++ [i] ++ ps ++ fs := by simp
    have k := ih (pre ++ [i]) (eq ▸ inc)
    rw [← eq,List.map_append,List.map_singleton] at k
    rw [List.map_cons,Offsets.past,pick_append,k]
    have m : pre ++ i::ps ++ fs = pre ++ i::(ps ++ fs) := by simp
    rw [m,← List.map_append,p.localCol _ _ _ (m ▸ inc)]
    simp [Scheme.earlier]

theorem head (xs : List Index) (inc : Increasing xs) :
    pick (viewed D back T v a xs).vector (segment 0 (o.count (xs.map D.color))) =
      nonzero (lower D back T v a xs) := by
  rw [vector_eq,← p.count xs inc]
  simpa only [List.length_nil,List.nil_append,List.append_assoc] using
    pick_segment [] (nonzero (lower D back T v a xs))
      (a.common ++ (orient back xs).flatMap (site back a))

theorem commonQ (xs : List Index) (inc : Increasing xs) :
    pick (viewed D back T v a xs).vector
      (segment (o.count (xs.map D.color) + o.initial) D.q.length) = D.q := by
  obtain ⟨l,r,e,len⟩ := p.start
  rw [vector_eq,e]
  simpa only [List.length_append,len,p.count _ inc,List.append_assoc] using
    pick_segment (nonzero (lower D back T v a xs) ++ l) D.q
      (r ++ (orient back xs).flatMap (site back a))

theorem addresses : Addresses D back T v a (o.slots back D.dim D.q.length) := by
  constructor
  · intro ps i fs inc b allow
    obtain ⟨l,r,e,len,size⟩ := p.alt i b allow
    have eq := p.chunk ps i fs inc l _ (D.optionQ i b ++ r) (by
      rw [← List.append_assoc];exact e)
    have next := p.chunk ps i fs inc (l ++ vector (D.optionCol i b)) _ r e
    have first := p.head _ inc
    have past := p.history [] ps (i::fs) inc
    simp only [List.map_append,List.map_cons,List.nil_append,List.map_nil] at first past
    simp only [List.length_append,vector,List.length_map,List.length_finRange,len,size] at eq next
    dsimp only [Offsets.slots]
    rw [pick_append,pick_append,pick_append,first,past,eq,Nat.add_assoc,next]
    rfl
  intro ps i fs inc
  have first := p.head _ inc
  have past := p.history [] ps (i::fs) inc
  have q := p.commonQ _ inc
  simp only [List.map_append,List.map_cons,List.nil_append,List.map_nil] at first past q
  dsimp only [Offsets.slots]
  rw [pick_append,pick_append,pick_append,first,past,p.localCol _ _ _ inc,q]
  rfl

end Packed

end EH26.Frame.Cert50
