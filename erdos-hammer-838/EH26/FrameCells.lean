module

public import EH26.FrameRoots

/-! Force an entire type by a finite stack of open intervals.
Assume the variable-by-variable gaps and closure of the parameter
languages under the indicated projections. One stack then suffices
for *all* formulas, without choosing a finite fragment of the type. -/

@[expose] public section
namespace EH26.Frame.Cells
open Lean.Grind Std EH26.Sweep.Scalar.Field.Uni
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

structure Band (F : Type) where
  left : List F → F
  right : List F → F

def Band.atPoint (b : Band F) (xs : List F) (x : F) :=
  b.left xs < x ∧ x < b.right xs

/-- Parameters are listed in reverse coordinate order. -/
def Inside : List (Band F) → List F → Prop
  | [], [] => True
  | b::bs, x::xs => b.atPoint xs x ∧ Inside bs xs
  | _, _ => False

def OpenStack : List (Band F) → Prop
  | [] => True
  | b::bs => OpenStack bs ∧ ∀ xs, Inside bs xs → ∃ x, b.atPoint xs x

abbrev Language (F : Type) := Nat → (List F → Prop) → Prop

def Forces (L : Language F) (n : Nat) (xs : List F) (bs : List (Band F)) :=
  ∀ P, L n P → P xs → ∀ ys, Inside bs ys → P ys

/-- Every relevant univariate polynomial either vanishes identically
or has no root in the selected interval. -/
def Safe (b : Band F) (xs : List F) (p : P F) :=
  p = 0 ∨ ∀ z, b.atPoint xs z → p z ≠ 0

theorem agrees (iv : P.IVT F) {b : Band F} {xs : List F} {x y : F} {p : P F}
    (h : Safe b xs p) (hx : b.atPoint xs x) (hy : b.atPoint xs y) :
    sg (p x) = sg (p y) := by
  rcases h with rfl | nz
  · simp only [P.val_zero]
  rcases LinearOrder.trichotomy x y with lt | eq | gt
  · exact P.const_sign iv (b:=false) lt (nz _ hx) (nz _ hy)
      (fun z xz zy => nz z ⟨Preorder.lt_trans hx.1 xz,Preorder.lt_trans zy hy.2⟩)
  · rw [eq]
  · exact (P.const_sign iv (b:=false) gt (nz _ hy) (nz _ hx)
      (fun z yz zx => nz z ⟨Preorder.lt_trans hy.1 yz,Preorder.lt_trans zx hx.2⟩)).symm

structure Gap (L : Language F) (n : Nat) (x : F) (xs : List F) (b : Band F) : Prop where
  contains : b.atPoint xs x
  signs : ∀ E, L n E → ∃ ps : List (P F), (∀ p ∈ ps, Safe b xs p) ∧
    ∀ t, (∀ p ∈ ps, sg (p x) = sg (p t)) → E (x::xs) → E (t::xs)
  project : ∀ E, L n E → L (n+1) (fun ys => ∀ t, b.atPoint ys t → E (t::ys))
  domain : L (n+1) (fun ys => ∃ t, b.atPoint ys t)

def Gaps (L : Language F) (available : Nat → Band F → Prop) : Nat → List F → Prop
  | _, [] => True
  | n, x::xs => (∃ b, available (n+1) b ∧ Gap L n x xs b) ∧ Gaps L available (n+1) xs
theorem force_all (iv : P.IVT F) (L : Language F) (available : Nat → Band F → Prop)
    (persist : ∀ i j, i ≤ j → ∀ b, available i b → available j b)
    (n : Nat) (xs : List F) (g : Gaps L available n xs) :
    ∃ bs, bs.length = xs.length ∧ (∀ b ∈ bs, available (n+xs.length) b) ∧
      Inside bs xs ∧ OpenStack bs ∧ Forces L n xs bs := by
  induction xs generalizing n with
  | nil =>
    refine ⟨[],rfl,by simp,trivial,trivial,?_⟩
    intro E _ h ys inside
    cases ys with
    | nil => exact h
    | cons => exact False.elim inside
  | cons x xs ih =>
    obtain ⟨⟨b,avail,gap⟩,tail⟩ := g
    obtain ⟨bs,len,ok,mem,open',force⟩ := ih _ tail
    refine ⟨b::bs,by simp [len],?_,⟨gap.contains,mem⟩,⟨open',?_⟩,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with eq | m
      · subst a
        exact persist _ _ (by simp) _ avail
      exact persist _ _ (by simp; omega) _ (ok a m)
    · exact force _ gap.domain ⟨x,gap.contains⟩
    intro E lang trueAt ys inside
    cases ys with
    | nil => exact False.elim inside
    | cons t ts =>
      obtain ⟨ps,safe,decide⟩ := gap.signs E lang
      have holds : ∀ z, b.atPoint xs z → E (z::xs) :=
        fun z hz => decide z (fun p hp => agrees iv (safe p hp) gap.contains hz) trueAt
      exact force _ (gap.project E lang) holds ts inside.2 t inside.1

end EH26.Frame.Cells
