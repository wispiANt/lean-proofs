module

public import EH26.Leading66
public import EH26.Order70

/-! Two finite adjustments to the reader’s format. Unused labels are padded
below the used ones, and one independent block spans finitely many real lists. -/

@[expose] public section
namespace EH26.Frame.Pad74
open Std Lean.Grind

section table
open Sweep Erdos838.Group
open Order69 (Label)
variable {p q a n : Nat} {I : Type}

def shrink : Label a → Option (Fin p ⊕ Fin q)
  | .inl i => if h : i.val < p then some (.inl ⟨i.val,h⟩) else none
  | .inr i => if h : i.val < q then some (.inr ⟨i.val,h⟩) else none

def grow (hp : p ≤ a) (hq : q ≤ a) : Fin p ⊕ Fin q → Label a
  | .inl i => .inl ⟨i.val,Nat.lt_of_lt_of_le i.isLt hp⟩
  | .inr i => .inr ⟨i.val,Nat.lt_of_lt_of_le i.isLt hq⟩

/-- Unused labels lie below every used one, in the old physical order. -/
def pad (o : Pivot.OrderTable (Fin p ⊕ Fin q)) : Pivot.OrderTable (Label a) := fun s x y r =>
  match shrink (p:=p) (q:=q) x, shrink (p:=p) (q:=q) y with
  | some x, some y => o s x y r
  | some _, none => true
  | none, some _ => false
  | none, none => Order69.order false s x y r

theorem shrink_grow (hp : p ≤ a) (hq : q ≤ a) (x : Fin p ⊕ Fin q) :
    shrink (grow hp hq x) = some x := by
  cases x <;> simp [shrink,grow]

theorem pad_keep (hp : p ≤ a) (hq : q ≤ a) (o : Pivot.OrderTable (Fin p ⊕ Fin q))
    (s x y r) : pad o s (grow hp hq x) (grow hp hq y) r = o s x y r := by
  simp only [pad,shrink_grow]

theorem shrink_inj {x y : Label a} {z : Fin p ⊕ Fin q}
    (hx : shrink x = some z) (hy : shrink y = some z) : x = y := by
  cases x <;> cases y <;> simp only [shrink] at hx hy <;> grind

theorem pad_valid (d : Flags.Directions I) (o : Pivot.OrderTable (Fin p ⊕ Fin q))
    (ok : OrderChecks (Pivot.reader d o) n) :
    OrderChecks (Pivot.reader d (pad (a:=a) o)) n := by
  have old := Order69.checks (a:=a) false d n
  constructor
  · rintro s ⟨x,i⟩ hi
    have low : Order69.order false s x x (rel i i) = false := old.irr s (x,i) hi
    change pad o s x x (rel i i) = false
    cases ex : shrink (p:=p) (q:=q) x with
    | none => simpa only [pad,ex] using low
    | some z => simpa only [pad,ex] using show o s z z (rel i i) = false from ok.irr s (z,i) hi
  · rintro s ⟨x,i⟩ ⟨y,j⟩ hi hj
    have low : Order69.order false s x y (rel i j) = true ∨ (x,i) = (y,j) ∨
      Order69.order false s y x (rel j i) = true := old.total s (x,i) (y,j) hi hj
    change pad o s x y (rel i j) = true ∨ (x,i) = (y,j) ∨ pad o s y x (rel j i) = true
    cases ex : shrink (p:=p) (q:=q) x with
    | none =>
      cases ey : shrink (p:=p) (q:=q) y with
      | none => simpa only [pad,ex,ey] using low
      | some w => exact .inr (.inr (by simp only [pad,ex,ey]))
    | some z =>
      cases ey : shrink (p:=p) (q:=q) y with
      | none => exact .inl (by simp only [pad,ex,ey])
      | some w =>
        have mid : o s z w (rel i j) = true ∨ (z,i) = (w,j) ∨ o s w z (rel j i) = true :=
          ok.total s (z,i) (w,j) hi hj
        simp only [pad,ex,ey]
        refine mid.imp_right (Or.imp_left fun h => ?_)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rw [shrink_inj ex ey]
  · rintro s ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ hi hj hk
    have low : Order69.order false s x y (rel i j) = true →
      Order69.order false s y z (rel j k) = true →
      Order69.order false s x z (rel i k) = true := old.trans s (x,i) (y,j) (z,k) hi hj hk
    change pad o s x y (rel i j) = true → pad o s y z (rel j k) = true →
      pad o s x z (rel i k) = true
    cases ex : shrink (p:=p) (q:=q) x with
    | none => cases ey : shrink (p:=p) (q:=q) y <;> cases ez : shrink (p:=p) (q:=q) z <;>
        simp_all only [pad] <;> simp
    | some u =>
      cases ey : shrink (p:=p) (q:=q) y with
      | none => cases ez : shrink (p:=p) (q:=q) z <;> simp only [pad,ex,ey,ez] <;> simp
      | some v =>
        cases ez : shrink (p:=p) (q:=q) z with
        | none => simp only [pad,ex,ey,ez]; simp
        | some w =>
          simp only [pad,ex,ey,ez]
          exact ok.trans s (u,i) (v,j) (w,k) hi hj hk

end table

section basis
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Vec Block combine)

/-- Lists may be dependent on each other. Only the finite union matters. -/
theorem block (lists : List (List R)) :
    ∃ (d : Nat) (x : Matrix R 1 (d+1)) (l : Block 1 (d+1)),
      R.Enum.Independent x l ∧ ∀ zs ∈ lists, ∀ z ∈ zs,
        ∃ v : Sweep.Flags.Coef (Fin l.length), z = R.Enum.value x l v := by
  obtain ⟨b,ind,span⟩ := Leading66.common_basis (1 :: lists.flatten)
  have pos : 0 < b.length := by
    apply Nat.pos_of_ne_zero
    intro z
    obtain ⟨u,hu⟩ := span 1 List.mem_cons_self
    rw [z] at hu
    have : (0:R) < 1 := R.pos_one
    rw [hu] at this
    exact R.lt_irrefl _ this
  obtain ⟨d,hd⟩ : ∃ d, b.length = d+1 := ⟨b.length-1,by omega⟩
  suffices ∀ m, b.length = m → ∃ (x : Matrix R 1 m) (l : Block 1 m),
      R.Enum.Independent x l ∧ ∀ zs ∈ lists, ∀ z ∈ zs,
        ∃ v : Sweep.Flags.Coef (Fin l.length), z = R.Enum.value x l v from
    let ⟨x,l,h⟩ := this _ hd; ⟨d,x,l,h⟩
  rintro _ rfl
  have len : (Leading66.diagonal b.length).length = b.length := by simp [Leading66.diagonal]
  have pick (j) (hj : j < b.length) :
      R.Enum.pick (Leading66.row b) (Leading66.diagonal b.length) 0 j = b.getD j 0 :=
    Leading66.pick_row b j hj
  refine ⟨Leading66.row b,Leading66.diagonal b.length,?_,?_⟩
  · intro u hu j hj
    rw [len] at hu hj
    rw [Leading66.combine_congr_left u _ pick] at hu
    exact ind u hu j hj
  · intro zs hzs z hz
    obtain ⟨u,rfl⟩ := span z (.tail _ (List.mem_flatten.mpr ⟨zs,hzs,hz⟩))
    refine ⟨fun i => u i.val,?_⟩
    unfold R.Enum.value
    rw [len,Leading66.combine_congr_left _ _ pick]
    apply Leading66.combine_congr
    intro j hj
    simp [R.Enum.pad,hj]

end basis
end EH26.Frame.Pad74
