module

public import EH26.Clip74
public import EH26.Encode74
public import EH26.Project74
public import EH26.Winner74

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Pass74
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64

/-! The executable constructor as a function of its frame. -/
section
variable {A B : Type} [DecidableEq B] (C : Syntax60.Cert A B) (L : Table64.Basis C)
  (name : B → Nat) (pre : B → List B) (n : List B → Nat) (signs : List Field.Sign)
  (props : List B → Term → Nat)

def slots : Slots B := Table66.slots pre (Table64.prepare C L) n
def rules : Rules B := .check (fun _ => True) ((slots C L pre n).check C.l.prior C.l.back)

def selected : Syntax60.Cert A B :=
  { Table64.prepare C L with
    slots := slots C L pre n
    rules := rules C L pre n
    target := Table65.target C name (Table64.polys C L) signs }

def basis : Table64.Basis (selected C L name pre n signs) :=
  ⟨L.degree,L.pos,L.dim,L.size,L.terms⟩

def gen := Table64.generate (selected C L name pre n signs) (basis C L name pre n signs) props

variable {C L} {C' : Syntax60.Cert A B} {L' : Table64.Basis C'}

theorem gen_congr (e : C = C') (d : L.degree = L'.degree) :
    gen C L name pre n signs props = gen C' L' name pre n signs props := by
  subst e
  cases L
  cases L'
  cases d
  rfl

theorem live_congr (e : C = C') (d : L.degree = L'.degree) (cs : List B) (t : Term) :
    (Table64.live (selected C L name pre n signs) cs (basis C L name pre n signs) t).length =
    (Table64.live (selected C' L' name pre n signs) cs (basis C' L' name pre n signs) t).length := by
  subst e
  cases L
  cases L'
  cases d
  rfl

variable (s : Schedule A) (l : Round A B) (a : Answer) (p : Step) (T : Tests)
theorem raw_gen : Table66.raw s l a p T =
    gen (Table66.source s l a p T l.new.idxOf) (Table66.basis s l a p T l.new.idxOf)
      l.new.idxOf (Table66.prefixOf l.new) (Table66.count l a l.new.idxOf)
      a.coefficientSigns (Table66.proposal a T l.new.idxOf) := rfl

/-! Finite lookup tables with injective keys. -/
theorem readAt_map {X Y : Type} (key : X → List Nat) (val : X → Y) (fb : Y)
    (inj : ∀ x y, key x = key y → x = y) (xs : List X) (x : X) (h : x ∈ xs) :
    readAt (xs.map fun x => (key x,val x)) (key x) fb = val x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    unfold readAt at ih ⊢
    rw [List.map_cons,List.find?_cons]
    by_cases e : key y = key x
    · rw [inj y x e]; simp
    · rw [show (key y == key x) = false by simpa using e]
      exact ih ((List.mem_cons.mp h).resolve_left fun q => e (q ▸ rfl))

theorem names_inj (x y : List B) (h : x.map l.new.idxOf = y.map l.new.idxOf) : x = y := by
  have left (cs : List B) : (cs.map l.new.idxOf).map (fun i => l.new[i]?.getD l.dummy) = cs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id cs]
    exact List.map_congr_left fun b _ => by simp [Word53.lookup (l.allB b)]
  rw [← left x,h,left]

/-- The rows of a proposal function at every tested pattern. -/
def table (index : List B → Term → Nat) : Table (List Nat) :=
  ((T.map Prod.fst).flatMap (patterns l.new)).map fun cs =>
    (cs.map l.new.idxOf,(termsAt T cs.length).map (index cs))

omit [DecidableEq B] in
theorem arity {cs : List B} {t : Term} (h : t ∈ termsAt T cs.length) :
    cs ∈ (T.map Prod.fst).flatMap (patterns l.new) := by
  obtain ⟨q,hq,_⟩ := List.mem_map.mp h
  obtain ⟨hq,e⟩ := List.mem_filter.mp hq
  refine List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hq,?_⟩
  rw [eq_of_beq e]
  exact listed cs l.new l.allB

theorem read_table (index : List B → Term → Nat) (cs : List B) (t : Term)
    (h : t ∈ termsAt T cs.length) :
    readAt (table l T index) (cs.map l.new.idxOf) [] = (termsAt T cs.length).map (index cs) :=
  readAt_map (fun cs : List B => cs.map l.new.idxOf)
    (fun cs => (termsAt T cs.length).map (index cs)) [] (names_inj l) _ cs (arity l T h)

theorem read_index (index : List B → Term → Nat) (prop : a.proposals = table l T index)
    (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) :
    Table66.proposal a T l.new.idxOf cs t = index cs t := by
  unfold Table66.proposal
  rw [prop,read_table l T index cs t h]
  dsimp only
  rw [List.getElem?_map,Word53.lookup h]
  rfl
end

section
variable {R : Type} {n : Nat} {dim : Fin n → Nat}
theorem row_congr {a b : Coeff55.Data dim} (same : a = b) {u u' : Nat} (hu : u = u')
    {i j : Nat} (hi : i = j) (rs : List (Fin n)) :
    Coeff55.entry a rs u (Table64.choose a i) = Coeff55.entry b rs u' (Table64.choose b j) ∧
    Coeff55.races a rs u (Table64.choose a i) = Coeff55.races b rs u' (Table64.choose b j) := by
  subst same hu hi
  exact ⟨rfl,rfl⟩
end

end EH26.Frame.Pass74
