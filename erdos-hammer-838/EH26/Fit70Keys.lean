module

public import EH26.Fit70
public import EH26.Order70

/-! Reading an arbitrary checked physical order in either traversal direction. -/

@[expose] public section
namespace EH26.Frame.Fit70
open Std Erdos838.Group Sweep Sweep.Flags Pass62 Describe60
open Order69 (Label)
variable {a n c r : Nat} {I D : Type}
variable (back : Bool) (o : Pivot.OrderTable (Label a)) (d : Directions I)

def keysFor (n : Nat) : Symbols61.Keys (Truth67.Key a) (Label a) :=
  { Answer68.keysFor back a n with
    list := Order70.keys o n
    nodup := Order70.nodup o n }

local notation "K" => keysFor back o n

theorem name_token (p : Nat) (hp : p < n) (s : Bool) (x : Truth67.Key a)
    (hx : x ∈ Order70.keys o n) :
    ((K).name p s x).2.2 < n ∧ physical back n ((K).name p s x).2 = Order70.token x := by
  obtain ⟨i,j⟩ := x
  have hi : i ≤ n := (Order70.mem o _).mp hx
  cases i with
  | zero => exact ⟨hp,rfl⟩
  | succ i =>
    have h : i < n := hi
    simp [keysFor,Answer68.keysFor,physical,Order70.token,h,Chain68.pos_lt back h,inv back h]

variable (labels : Enum (Label a))

theorem name_mem (p : Nat) (hp : p < n) (s : Bool) (x : Bool × Label a × Nat) :
    x ∈ (Pivot.names d (order back o) labels n s).filter ((K).keep p s) ↔
      x ∈ (K).list.map ((K).name p s) := by
  have perm := (Order70.perm o n).map ((K).name p s)
  refine Iff.trans ?_ perm.mem_iff.symm
  refine Iff.trans ?_ (Order69.name_mem back d labels p hp s x)
  rw [Order69.left_mem,List.mem_filter,← and_assoc]
  apply and_congr_left
  intro _
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,y.2.isLt⟩
  · rintro ⟨rfl,lt⟩
    exact List.mem_map.mpr ⟨(x.2.1,⟨x.2.2,lt⟩),Pivot.all_names ..,rfl⟩

theorem ordered (ok : OrderChecks (Pivot.reader d o) 3)
    (nd : labels.list.Nodup) (p : Nat) (hp : p < n) (s : Bool) :
    (Pivot.names d (order back o) labels n s).filter ((K).keep p s) =
      (K).list.map ((K).name p s) := by
  have check := checks back o d ok n
  apply Order69.identify (fun x y => x.2.2 < n ∧ y.2.2 < n ∧
    (Pivot.reader d (order back o)).beats s x.2 y.2 = true) _ _
    (name_mem back o d labels p hp s) ((names_nodup _ _ _ nd _ _).filter _)
  · apply List.Pairwise.filter
    apply List.pairwise_map.mpr
    apply (Pivot.sorted d (order back o) labels n s check).imp
    intro x y h k
    exact h k.2.2
  · apply List.pairwise_map.mpr
    apply (Order70.sorted o d ok n).imp_of_mem
    intro x y hx hy h
    obtain ⟨bx,ex⟩ := name_token back o p hp s x hx
    obtain ⟨by',ey⟩ := name_token back o p hp s y hy
    refine ⟨bx,by',(beats back o d bx by' s).mpr (.inl ?_)⟩
    rw [ex,ey,Order70.read_eq]
    exact h
  · rintro x ⟨hx,_,h⟩
    rw [check.irr s _ hx] at h
    contradiction

variable [DecidableEq D]
theorem fits (back : Bool) (o : Pivot.OrderTable (Label a)) (m : Pivot57.Menu c r D (Label a) I)
    (d : Directions I) (n : Nat) (ok : OrderChecks (Pivot.reader d o) 3) (nd : m.labels.list.Nodup)
    (z : ∀ u s j k i, k < m.arity u → m.entry u s (.inl j) k i = 0) :
    Symbols61.Fits m (keysFor back o n) d (order back o) n := by
  constructor
  · exact fun p hp s => ordered back o d m.labels ok nd p hp s
  intro w _ s j _ inactive x hx i
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hx
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨v,l,k⟩ := j
  cases l with
  | inr b => contradiction
  | inl b =>
    change (k == w.p) = false at inactive
    have ne : w.p ≠ k := by intro eq; simp [eq] at inactive
    exact congrFun (Order69.unsupported m z w u f v b k ne) i

end EH26.Frame.Fit70
