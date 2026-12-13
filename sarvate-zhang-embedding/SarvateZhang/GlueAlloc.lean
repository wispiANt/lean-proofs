module

public import SarvateZhang.ConsGlue
public import SarvateZhang.Alloc

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# From a new-pair partition and local fills to `Works`

A new-pair partition `NewPairPartition lam s m P` gives one allocation per old group and new-only
triangles. If every allocation allowed by `P` has a local fill at index `lam` whose quota is the
allocation, then `SarvateZhang.works_of_localFills` assembles a completion: `works_of_alloc`.
Local fills are usually built for the canonical copy of a shape (quota `Shape.mult` on positions);
`IsLocalFill.relabel` moves a fill along a permutation of the new points, and
`works_of_shapeFills` takes fills of the canonical shapes only.
-/

namespace SarvateZhang

open scoped BigOperators

namespace IsLocalFill

variable {n s t k : ℕ} {quota : Fin s → Fin s → ℕ} {B : Blocks (Fin n ⊕ Fin s)}

/-- Relabel the new points of a local fill along a bijection. -/
theorem relabel (e : Fin s ≃ Fin t) {quota' : Fin t → Fin t → ℕ}
    (hq : ∀ x y, quota' (e x) (e y) = quota x y) (hB : IsLocalFill k quota B) :
    IsLocalFill k quota'
      (B.map (Finset.map (Equiv.sumCongr (Equiv.refl (Fin n)) e).toEmbedding)) := by
  refine ⟨(isTripleSystem_map _ _).2 hB.1, fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := (Equiv.sumCongr (Equiv.refl (Fin n)) e).surjective x
  obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.refl (Fin n)) e).surjective y
  have hne : x ≠ y := fun h => hxy (congrArg _ h)
  have hp := pairMultiplicity_map (Equiv.sumCongr (Equiv.refl (Fin n)) e).toEmbedding B x y
  simp only [Equiv.toEmbedding_apply] at hp
  rw [hp, hB.2 x y hne]
  cases x with
  | inl a => cases y <;> rfl
  | inr a =>
    cases y with
    | inl b => rfl
    | inr b => exact (hq a b).symm

/-- Sum of two local fills: indices add, quotas add. -/
theorem add {k₁ k₂ : ℕ} {q₁ q₂ : Fin s → Fin s → ℕ} {B₁ B₂ : Blocks (Fin n ⊕ Fin s)}
    (h₁ : IsLocalFill k₁ q₁ B₁) (h₂ : IsLocalFill k₂ q₂ B₂) (hk : k₁ + k₂ = k)
    (hq : ∀ x y, q₁ x y + q₂ x y = quota x y) : IsLocalFill k quota (B₁ + B₂) := by
  refine ⟨h₁.1.add h₂.1, fun x y hxy => ?_⟩
  rw [pairMultiplicity_add, h₁.2 x y hxy, h₂.2 x y hxy]
  cases x with
  | inl a => cases y <;> exact hk
  | inr a =>
    cases y with
    | inl b => exact hk
    | inr b => exact hq a b

/-- `j` copies of a local fill. -/
theorem nsmul (j : ℕ) (hB : IsLocalFill k quota B) :
    IsLocalFill (j * k) (fun x y => j * quota x y) (j • B) := by
  refine ⟨hB.1.nsmul j, fun x y hxy => ?_⟩
  rw [pairMultiplicity_nsmul, hB.2 x y hxy]
  cases x with
  | inl a => cases y <;> rfl
  | inr a => cases y <;> rfl

end IsLocalFill

/-- A local fill for the canonical copy of a shape (quota `Shape.mult` on positions) gives a
local fill for every valid allocation of that shape. -/
theorem Alloc.isLocalFill_of_shape {n s k : ℕ} {a : Alloc s} (ha : a.Valid)
    {B : Blocks (Fin n ⊕ Fin s)}
    (hB : IsLocalFill k (fun x y : Fin s => a.shape.mult x.val y.val) B) :
    ∃ B' : Blocks (Fin n ⊕ Fin s), IsLocalFill k a.mult B' :=
  ⟨_, hB.relabel ha.equiv (fun i j => Alloc.mult_row ha i j)⟩

/-- A new-pair partition of `lam K_s` into `m` allocations and new-only triangles, plus a
local fill at index `lam` for every allocation it may use, gives `Works m n lam s`. -/
theorem works_of_alloc {m n s lam : ℕ} {P : Shape → Prop} (h : NewPairPartition lam s m P)
    (hfill : ∀ a : Alloc s, a.Valid → P a.shape →
      ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill lam a.mult B) :
    Works m n lam s := by
  obtain ⟨alloc, N, hv, hN, hsum⟩ := h.indexed
  choose B hB using fun i => hfill (alloc i) (hv i).1 (hv i).2
  exact works_of_localFills (quota := fun i => (alloc i).mult) B hB N hN hsum

/-- Shape form: local fills are needed only for the canonical copy of each shape in `P`. -/
theorem works_of_shapeFills {m n s lam : ℕ} {P : Shape → Prop} (h : NewPairPartition lam s m P)
    (hfill : ∀ sh : Shape, P sh → sh.Fits s →
      ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill lam (fun x y : Fin s => sh.mult x.val y.val) B) :
    Works m n lam s :=
  works_of_alloc h fun a ha hP => by
    obtain ⟨B, hB⟩ := hfill a.shape hP ha.2
    exact Alloc.isLocalFill_of_shape ha hB

#print axioms IsLocalFill.relabel
#print axioms IsLocalFill.add
#print axioms IsLocalFill.nsmul
#print axioms Alloc.isLocalFill_of_shape
#print axioms works_of_alloc
#print axioms works_of_shapeFills

end SarvateZhang
