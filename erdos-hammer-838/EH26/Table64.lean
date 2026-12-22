module

public import EH26.Table64Code

@[expose] public section
namespace EH26.Frame.Table64
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural Lead52
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Syntax60 Fill62
variable {A B : Type} [DecidableEq B] (C : Cert A B) (cs : List B) (L : Basis C)

def start : Role C cs := fun _ => ⟨0,L.dim _⟩

local instance roleDec : DecidableEq (Role C cs) := fun x y =>
  decidable_of_iff (∀ r, x r = y r) funext_iff.symm
deriving instance DecidableEq for Term

def keys := enumerate (List.finRange cs.length) (start C cs L)
def tests := C.priorTests.flatMap fun p => (patterns C.l.new p.1).map (fun bs => (bs,p.2))
def batch (p : List B × Term) := (keys C p.1 L).map (codes C p.1 L p.2)
def polys := (tests C).flatMap (batch C L)

def offset {X Y : Type} [DecidableEq X] (f : X → List Y) (a : X) : List X → Nat
  | [] => 0
  | b :: l => if a = b then 0 else (f b).length + offset f a l

theorem offset_ok {X Y : Type} [DecidableEq X] (f : X → List Y) (a : X) (l : List X)
    (m : a ∈ l) (i : Nat) (y : Y) (h : (f a)[i]? = some y) :
    (l.flatMap f)[offset f a l + i]? = some y := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [offset,List.flatMap_cons]
    by_cases e : a = b
    · subst b
      rw [if_pos rfl,Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]
    rw [if_neg e,Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact ih ((List.mem_cons.mp m).resolve_left e)

def idx (t : Term) (k : Role C cs) :=
  offset (batch C L) (cs,t) (tests C) + (keys C cs L).idxOf k

theorem cover (t : Term) (mem : t ∈ termsAt C.priorTests cs.length) (k : Role C cs) :
    (polys C L)[idx C cs L t k]? = some (codes C cs L t k) := by
  apply offset_ok
  · obtain ⟨⟨n,t'⟩,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨h,eq⟩ := List.mem_filter.mp h
    change (n == cs.length) = true at eq
    subst_vars
    exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr
      ⟨cs,by rw [show n = cs.length from eq_of_beq eq]; exact listed cs C.l.new C.l.allB,rfl⟩⟩
  have full : k ∈ keys C cs L := all_keys _ _ _ fun r h => False.elim (h (by simp [List.finRange]))
  rw [batch,List.getElem?_map,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem full)]
  exact congrArg (fun j => some (codes C cs L t j)) (atIndex full)

def data (t : Term) := chart C cs (codes C cs L t) (start C cs L) (idx C cs L t)

def live (t : Term) :=
  (keys C cs L).filter fun k => decide ((data C cs L t).label k ≠ .zero)

def choose {n : Nat} {d : Fin n → Nat} (a : Coeff55.Data d) (i : Nat) : Coeff55.Choice a :=
  match h : (a.keys.filter fun j => decide (a.label j ≠ .zero)) with
  | [] => .vanish (by
      intro k
      apply Classical.byContradiction
      intro nz
      have mem : k ∈ (a.keys.filter fun j => decide (a.label j ≠ .zero)) := List.mem_filter.mpr
        ⟨a.full k,decide_eq_true nz⟩
      rw [h] at mem
      contradiction)
  | k::ks =>
    let z := ((k::ks)[i]?).getD k
    .lead z (by
      have mem : z ∈ (a.keys.filter fun j => decide (a.label j ≠ .zero)) := by
        rw [h]
        unfold z
        cases q : (k::ks)[i]? with
        | none => exact .head _
        | some j => exact List.mem_of_getElem? q
      exact of_decide_eq_true (List.mem_filter.mp mem).2)

def pick (t : Term) (i : Nat) := choose (data C cs L t) i

variable (proposal : List B → Term → Nat)
def race (t : Term) (k : Role C cs) : Dominance53.Race :=
  let a := data C cs L t
  let row := Coeff55.row a (List.finRange cs.length) (C.recipe.oldCommon + C.size)
  ⟨row k, ((keys C cs L).filter (fun j => decide (j ≠ k ∧ a.label j ≠ .zero))).map row⟩

theorem race_eq (t : Term) (k : Role C cs) :
    race C cs L t k = Coeff55.race (data C cs L t) (List.finRange cs.length)
      (C.recipe.oldCommon + C.size) k := by
  unfold race Coeff55.race
  dsimp only
  congr 2
  apply congrArg (fun f => (keys C cs L).filter f)
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

def recipe (t : Term) : RowTest :=
  match pick C cs L t (proposal cs t) with
  | .vanish _ => (.zero,0,[])
  | .lead k _ => ((data C cs L t).label k,0,(race C cs L t k).top)

def races (t : Term) : List Dominance53.Race :=
  match pick C cs L t (proposal cs t) with
  | .vanish _ => []
  | .lead k _ => [race C cs L t k]

theorem recipe_eq (t : Term) :
    Coeff55.entry _ (List.finRange cs.length) (C.recipe.oldCommon + C.size)
      (pick C cs L t (proposal cs t)) = recipe C cs L proposal t := by
  unfold recipe
  cases pick C cs L t (proposal cs t) <;> simp only [Coeff55.entry,race_eq]

theorem races_eq (t : Term) :
    Coeff55.races _ (List.finRange cs.length) (C.recipe.oldCommon + C.size)
      (pick C cs L t (proposal cs t)) = races C cs L proposal t := by
  unfold races
  cases pick C cs L t (proposal cs t) <;> simp only [Coeff55.races,race_eq]

theorem table
    (deg : ∀ p ∈ C.priorTests, degree p.2 ≤ L.degree)
    (poly : C.polys = polys C L)
    (names : ∀ cs : List B, C.names cs = termsAt C.priorTests cs.length)
    (rows : ∀ cs, C.recipe.table cs = (C.names cs).map (recipe C cs L proposal))
    (wins : ∀ cs, C.races cs = (C.names cs).map (races C cs L proposal)) :
    Fill62.Table C := by
  intro cs
  let line (t : {t // t ∈ C.names cs}) : Fill62.Line C cs :=
    let mem : t.val ∈ termsAt C.priorTests cs.length := by rw [← names]; exact t.property
    { term := t.val
      code := codes C cs L t.val
      valid := valid C cs L t.val (by
        obtain ⟨p,m,e⟩ := List.mem_map.mp mem
        rw [← e]
        exact deg _ (List.mem_filter.mp m).1)
      start := start C cs L
      idx := idx C cs L t.val
      cover := fun k => by rw [poly]; exact cover C cs L _ mem k
      choice := pick C cs L t.val (proposal cs t.val) }
  refine ⟨(C.names cs).attach.map line,?_,?_,?_⟩
  · rw [List.map_map]
    change (C.names cs).attach.map Subtype.val = _
    simp
  · rw [List.map_map,rows,List.map_subtype (g:=recipe C cs L proposal) (by intros; apply recipe_eq)]
    simp
  · rw [List.map_map,wins,List.map_subtype (g:=races C cs L proposal) (by intros; apply races_eq)]
    simp

/-- Fill the polynomial vector before computing offsets for local columns. -/
def prepare : Cert A B :=
  { C with polys := polys C L, names := fun bs => termsAt C.priorTests bs.length }

def prepared : Basis (prepare C L) := ⟨L.degree,L.pos,L.dim,L.size,L.terms⟩

/-- Replace all four generated fields of a pass. The target is queried
only at polynomial codes and the proposal only at listed tests. -/
def generate : Cert A B :=
  let D := prepare C L
  { D with
    recipe := { D.recipe with table := fun bs => (D.names bs).map (recipe D bs (prepared C L) proposal) }
    races := fun bs => (D.names bs).map (races D bs (prepared C L) proposal) }

set_option maxHeartbeats 2000000 in
theorem generated (deg : ∀ p ∈ C.priorTests, degree p.2 ≤ L.degree) :
    Fill62.Table (generate C L proposal) :=
  table (generate C L proposal) ⟨L.degree,L.pos,L.dim,L.size,L.terms⟩ proposal
    deg rfl (fun _ => rfl) (by
      intro bs
      apply List.map_congr_left
      intro t _
      rw [← recipe_eq]
      rw [← recipe_eq]; rfl) (by
      intro bs
      apply List.map_congr_left
      intro t _
      rw [← races_eq]
      rw [← races_eq]; rfl)

end EH26.Frame.Table64
