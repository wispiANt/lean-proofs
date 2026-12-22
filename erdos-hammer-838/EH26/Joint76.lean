module

public import EH26.Array74

/-! `Array74.original` gives the
order table, the real list and the expressions. Here they are indexed by slot
numbers, and identities between slots of the actual array are transferred. -/

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
namespace EH26.Frame.Joint76
open Std Lean.Grind Linear Trajectory Gap45 Joint55 Describe60 Lead52
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
set_option autoImplicit false
variable {B G : Type} {c : Index → B} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [OrderedAdd G]

/-- The coordinates of a word read from single expressions. -/
def formal {a k d : Nat} (o : Sweep.Pivot.OrderTable (Order69.Label a)) (l : Block k d)
    (x : Matrix R k d) (h : Independent x l) (m n : Nat) (glob : Nat → Truth67.Expr a)
    (loc : B → Nat → Truth67.Expr a) (N : Nat) (bs : Fin N → B) : List (Formal Nat R) :=
  (List.range m).map (fun j => Truth70.eval o l x h N [] (glob j)) ++
    (List.finRange N).flatMap fun i =>
      (List.range n).map fun j => Truth70.eval o l x h N [i.val] (loc (bs i) j)

/-- For each word and each finite list of rows, some actual selection with the
same colors has the same negative signs. The rows may include negatives, so
positive and zero values agree as well. -/
def Matches {H : Type} [IntModule H] [LT H] (c : Index → B) (K : List G) (v : Index → List G)
    (coords : (N : Nat) → (Fin N → B) → List H) : Prop :=
  ∀ (N : Nat) (bs : Fin N → B) (tests : List Row),
    ∃ xs : List Index, Increasing xs ∧ xs.map c = List.ofFn bs ∧ ∀ p ∈ tests,
      (dot p (K ++ xs.flatMap v) < 0 ↔ dot p (coords N bs) < 0)

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem listed {X : Type} (xs : List X) (z : X) (n : Nat) (h : xs.length = n) (f : X → G) :
    (List.range n).map (fun j => f (xs[j]?.getD z)) = xs.map f := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have lt : i < xs.length := by simpa using hj
    simp [List.getElem?_eq_getElem lt]

theorem negative {H : Type} [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H]
    [OrderedAdd H] {x : G} {y : H} (e : polarity x = polarity y) : x < 0 ↔ y < 0 := by
  unfold polarity at e
  by_cases x0 : x = 0 <;> by_cases y0 : y = 0 <;> by_cases xp : 0 < x <;> by_cases yp : 0 < y <;>
    simp_all <;> grind

section slots
variable {K : List G} {v : Index → List G} {n a k d : Nat}
  {o : Sweep.Pivot.OrderTable (Order69.Label a)} {l : Block k d}
  {x : Matrix R k d} {h : Independent x l} {glob : Nat → Truth67.Expr a}
  {loc : B → Nat → Truth67.Expr a} (size : ∀ i, (v i).length = n)
  (ok : Matches c K v (formal o l x h K.length n glob loc))

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
include size in
theorem actual_slot (xs : List Index) (i : Nat) (y : Index) (hy : xs[i]? = some y) (j : Nat)
    (hj : j < n) :
    (K ++ xs.flatMap v)[K.length + (i*n+j)]? = (v y)[j]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (l:=v y) (by rw [size]; exact hj)]
  exact flat_read v n size xs hy (List.getElem?_eq_getElem _)

omit [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem formal_slot (N : Nat) (bs : Fin N → B) (i : Fin N) (j : Nat) (hj : j < n) :
    (formal o l x h K.length n glob loc N bs)[K.length + (i.val*n+j)]? =
      some (Truth70.eval o l x h N [i.val] (loc (bs i) j)) := by
  unfold formal
  rw [List.getElem?_append_right (by simp),List.length_map,List.length_range,
    Nat.add_sub_cancel_left]
  exact flat_read (fun i : Fin N => (List.range n).map fun j =>
    Truth70.eval o l x h N [i.val] (loc (bs i) j)) n (by simp) (List.finRange N)
    (j:=i.val) (i:=i) (by simp) (by simp [hj])

theorem opposite {H : Type} [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H]
    [OrderedAdd H] {z : H} (p : ¬z < 0) (q : ¬-z < 0) : z = 0 := by grind

include size ok in
/-- An integer relation between two slots of one color holds formally. -/
theorem relation (b : B) (m : Int) (i j : Nat) (hi : i < n) (hj : j < n)
    (same : ∀ y, c y = b → ∀ u w, (v y)[i]? = some u → (v y)[j]? = some w → u + m • w = 0)
    (N : Nat) (bs : Fin N → B) (t : Fin N) (ht : bs t = b) :
    Truth70.eval o l x h N [t.val] (loc b i) + m • Truth70.eval o l x h N [t.val] (loc b j) = 0 := by
  let p := sum (single (K.length + (t.val*n+i))) (times m (single (K.length + (t.val*n+j))))
  obtain ⟨xs,_,col,tr⟩ := ok N bs [p,times (-1) p]
  have len : xs.length = N := by simpa using congrArg List.length col
  have lt : t.val < xs.length := by rw [len]; exact t.isLt
  let y := xs[t.val]
  have cy : c y = b := by
    have e : (xs.map c)[t.val]? = some (c y) := by simp [y,lt]
    rw [col] at e
    simp [ht] at e
    exact e.symm
  have look : xs[t.val]? = some y := List.getElem?_eq_getElem lt
  have zero : dot p (K ++ xs.flatMap v) = 0 := by
    unfold p
    have ei : (v y)[i]? = some ((v y)[i]'(by rw [size]; exact hi)) := List.getElem?_eq_getElem _
    have ej : (v y)[j]? = some ((v y)[j]'(by rw [size]; exact hj)) := List.getElem?_eq_getElem _
    rw [dot_sum,dot_times,at_entry _ _ _ ((actual_slot size xs _ y look i hi).trans ei),
      at_entry _ _ _ ((actual_slot size xs _ y look j hj).trans ej)]
    exact same y cy _ _ ei ej
  have value : dot p (formal o l x h K.length n glob loc N bs) =
      Truth70.eval o l x h N [t.val] (loc b i) + m • Truth70.eval o l x h N [t.val] (loc b j) := by
    unfold p
    rw [dot_sum,dot_times,at_entry _ _ _ (formal_slot N bs t i hi),
      at_entry _ _ _ (formal_slot N bs t j hj),ht]
  have p1 := tr p (.head _)
  have p2 := tr _ (.tail _ (.head _))
  rw [dot_neg,dot_neg,value,zero] at p2
  rw [value,zero] at p1
  apply opposite
  · exact fun z => Preorder.lt_irrefl _ (p1.mpr z)
  · exact fun z => Preorder.lt_irrefl (0:G) (by have := p2.mpr z; grind)

include size ok in
theorem equal (b : B) (i j : Nat) (hi : i < n) (hj : j < n)
    (same : ∀ y, c y = b → (v y)[i]? = (v y)[j]?)
    (N : Nat) (bs : Fin N → B) (t : Fin N) (ht : bs t = b) :
    Truth70.eval o l x h N [t.val] (loc b i) = Truth70.eval o l x h N [t.val] (loc b j) := by
  have z := relation size ok b (-1) i j hi hj (fun y hy u w hu hw => by
    rw [same y hy,hw] at hu
    obtain rfl := Option.some.inj hu
    grind) N bs t ht
  grind

include size ok in
theorem zero (b : B) (i : Nat) (hi : i < n) (same : ∀ y, c y = b → (v y)[i]? = some 0)
    (N : Nat) (bs : Fin N → B) (t : Fin N) (ht : bs t = b) :
    Truth70.eval o l x h N [t.val] (loc b i) = 0 := by
  have z := relation size ok b 0 i i hi hi (fun y hy u w hu _ => by
    rw [same y hy] at hu
    obtain rfl := Option.some.inj hu
    grind) N bs t ht
  rwa [IntModule.zero_zsmul,AddCommMonoid.add_zero] at z
end slots

end EH26.Frame.Joint76
