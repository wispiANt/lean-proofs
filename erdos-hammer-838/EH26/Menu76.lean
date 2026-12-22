module

public import EH26.Joint76

/-! The formal columns can be laid out by the generated slot menu. Repeated
colors read one common option block, and the padding is the empty expression.
Both facts follow from identities between slots of the actual array. -/

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
namespace EH26.Frame.Menu76
open Std Lean.Grind Linear Trajectory Describe60 Lead52 Joint76
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option autoImplicit false

theorem cut {X : Type} (g : Nat → X) (a b : Nat) :
    (List.range (a+b)).map g = (List.range a).map g ++ (List.range b).map fun j => g (a+j) := by
  rw [List.range_add,List.map_append,List.map_map]
  rfl

theorem blocks {B X : Type} (f : Nat → X) (len st : B → Nat) (base : Nat) (ds pre : List B)
    (h : ∀ us d vs, pre ++ ds = us ++ d :: vs → ∀ j, j < len d →
      f (st d + j) = f (base + (us.map len).sum + j)) :
    ds.flatMap (fun d => (List.range (len d)).map fun j => f (st d + j)) =
      (List.range (ds.map len).sum).map fun j => f (base + (pre.map len).sum + j) := by
  induction ds generalizing pre with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,cut,ih (pre ++ [d]) (by simpa using h)]
    congr 1
    · exact List.map_congr_left fun j hj => h pre d ds rfl j (List.mem_range.mp hj)
    · apply List.map_congr_left
      intro j _
      have e : ((pre ++ [d]).map len).sum = (pre.map len).sum + len d := by simp
      rw [e]
      congr 1
      omega

variable {B G : Type} {c : Index → B} {m a : Nat} (dec : Fin m → B) (dim : B → Nat)
  (ds : List B) (oc ol np : Nat) (glob : Nat → Truth67.Expr a) (loc : B → Nat → Truth67.Expr a)

/-- Start of the first option block of a color. -/
def start (b d : B) := ol + dim b + ((ds.take (ds.idxOf d)).map fun e => dim e + np).sum

/-- The generated table of expressions. -/
def rows : Slots68.Rows m a where
  oldCommon := (List.range oc).map glob
  oldLocal b := (List.range ol).map (loc (dec b))
  common := (List.range np).map fun j => glob (oc+j)
  column b := (List.range (dim (dec b))).map fun j => loc (dec b) (ol+j)
  optionCol b d := (List.range (dim (dec d))).map fun j => loc (dec b) (start dim ds ol np (dec b) (dec d) + j)
  optionQ b d := (List.range np).map fun j =>
    loc (dec b) (start dim ds ol np (dec b) (dec d) + (dim (dec d) + j))

variable (code : B → Fin m) (inv : ∀ b, dec (code b) = b) (full : ∀ b, b ∈ ds)

variable [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

/-- The storage layout of one site of the actual array. -/
structure Stored (v : Index → List G) : Prop where
  shape : ∀ y, ∃ old vec : List G, ∃ blk : B → List G,
    v y = old ++ vec ++ ds.flatMap blk ++ List.replicate ((ds.map dim).sum - dim (c y)) 0 ∧
    old.length = ol ∧ vec.length = dim (c y) ∧ ∀ d, (blk d).length = dim d + np

theorem mid {X : Type} (u w z : List X) (j : Nat) (hj : j < w.length) :
    (u ++ w ++ z)[u.length + j]? = w[j]? := by
  rw [List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

theorem first (b : B) (h : b ∈ ds) :
    ds = ds.take (ds.idxOf b) ++ b :: ds.drop (ds.idxOf b + 1) := by
  have lt := List.idxOf_lt_length_of_mem h
  have e : ds[ds.idxOf b] = b := by
    have := Word53.lookup h
    rwa [List.getElem?_eq_getElem lt,Option.some.injEq] at this
  conv => lhs; rw [← List.take_append_drop (ds.idxOf b) ds,List.drop_eq_getElem_cons lt,e]

section
variable {dim ds ol np} {v : Index → List G} (st : Stored (c:=c) dim ds ol np v)
include st

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
/-- Every occurrence of a color in the storage order holds the same block. -/
theorem slot (y : Index) : ∃ blk : B → List G, ∀ us d vs, ds = us ++ d :: vs → ∀ j, j < dim d + np →
    (v y)[ol + dim (c y) + (us.map fun e => dim e + np).sum + j]? = (blk d)[j]? := by
  obtain ⟨old,vec,blk,e,ho,hv,hb⟩ := st.shape y
  refine ⟨blk,fun us d vs eq j hj => ?_⟩
  have len : (old ++ vec ++ us.flatMap blk).length =
      ol + dim (c y) + (us.map fun e => dim e + np).sum := by
    simp only [List.length_append,ho,hv,List.length_flatMap,hb]
  have cut : v y = (old ++ vec ++ us.flatMap blk) ++ blk d ++
      (vs.flatMap blk ++ List.replicate ((ds.map dim).sum - dim (c y)) 0) := by
    rw [e]
    conv => lhs; rw [show ds.flatMap blk = us.flatMap blk ++ (blk d ++ vs.flatMap blk) by
      rw [eq,List.flatMap_append,List.flatMap_cons]]
    simp only [List.append_assoc]
  rw [cut,← len]
  exact mid _ _ _ _ (by rw [hb]; exact hj)

omit [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem padding (y : Index) (j : Nat) (hj : j < (ds.map dim).sum - dim (c y)) :
    (v y)[ol + dim (c y) + (ds.map fun e => dim e + np).sum + j]? = some 0 := by
  obtain ⟨old,vec,blk,e,ho,hv,hb⟩ := st.shape y
  have len : (old ++ vec ++ ds.flatMap blk).length =
      ol + dim (c y) + (ds.map fun e => dim e + np).sum := by
    simp only [List.length_append,ho,hv,List.length_flatMap,hb]
  rw [e,← len,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp [hj]
end

end EH26.Frame.Menu76
