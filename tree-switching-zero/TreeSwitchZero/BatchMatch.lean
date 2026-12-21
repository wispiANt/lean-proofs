module

public import TreeSwitchZero.Filtered

@[expose] public section


/-! Verify a permutation of a stored representative against a shape's
recursive model. Inputs are concrete node addresses, checked in the kernel. -/
namespace TreeSwitchZero.Enumeration
open Shape CensusCheck

@[instance_reducible] def nodeEq : (t : Shape) → DecidableEq (model t).Node
  | tip => inferInstanceAs (DecidableEq Unit)
  | fork a b =>
    letI := nodeEq a
    letI := nodeEq b
    inferInstanceAs (DecidableEq ((model a).Node ⊕ (model b).Node))

@[instance_reducible] def edgeDec : (t : Shape) → DecidableRel (model t).edge
  | tip => fun _ _ => isFalse id
  | fork a b => by
    letI := nodeEq a
    letI := nodeEq b
    intro i j
    change (model a).Node ⊕ (model b).Node at i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact edgeDec a i j
      | inr j => exact inferInstanceAs (Decidable (i = (model a).root ∧ j = (model b).root))
    | inr i =>
      cases j with
      | inl j => exact inferInstanceAs (Decidable (j = (model a).root ∧ i = (model b).root))
      | inr j => exact edgeDec b i j

attribute [local instance] nodeEq edgeDec

def checkMatch (t : Shape) (r : Representative) (f : Fin r.n → (model t).Node) : Bool :=
  (List.finRange r.n).all fun i => (List.finRange r.n).all fun j =>
    decide (f i = f j → i = j) && decide ((model t).edge (f i) (f j) ↔ j ∈ r.N i)

theorem matched {rs : List Representative} {t : Shape} (r : Representative)
    (hr : r ∈ rs) (f : Fin r.n → (model t).Node)
    (hc : Fintype.card (model t).Node = r.n)
    (hp : checkMatch t r f = true) : Classified rs (model t) := by
  simp [checkMatch, List.all_eq_true] at hp
  have h : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun {_ _} => or_iff_not_imp_left.mp (hp _ _).1 ∘ not_not_intro, by simp [hc]⟩
  exact Or.inr ⟨r, hr, Equiv.ofBijective f h, fun i j => (hp i j).2⟩

end TreeSwitchZero.Enumeration
