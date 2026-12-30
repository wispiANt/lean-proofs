module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
namespace Shore

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
  [Nonempty A] [Nonempty B]

def Crossing (T : SimpleGraph (A ⊕ B)) : Prop :=
  (∀ a a', ¬ T.Adj (.inl a) (.inl a')) ∧
  (∀ b b', ¬ T.Adj (.inr b) (.inr b'))

def Copies (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B)) : Prop :=
  ∃ (f : A ↪ X) (g : B ↪ Y), ∀ a b, T.Adj (.inl a) (.inr b) → G (f a) (g b)

noncomputable def degree (G : X → Y → Prop) (x : X) := Nat.card {y // G x y}

noncomputable def pairs (G : X → Y → Prop) := Nat.card {p : X × Y // G p.1 p.2}

omit [Nonempty A] [Nonempty B] in
theorem column_bound (T : SimpleGraph (A ⊕ B)) (ht : T.IsTree)
    (hcdeg : ∀ b : B, 2 ≤ Nat.card {a : A // T.Adj (.inl a) (.inr b)}) :
    Nat.card B ≤ Nat.card A - 1 := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let C := fun b : B => {a : A // T.Adj (.inl a) (.inr b)}
  let f : (Σ b, C b) → T.edgeSet := fun ⟨b,a⟩ =>
    ⟨s(Sum.inl a.val, Sum.inr b),a.property⟩
  have hf : Function.Injective f := by
    rintro ⟨b,⟨a,ha⟩⟩ ⟨d,⟨c,hc⟩⟩ he
    have eq := Sym2.eq_iff.mp (congrArg Subtype.val he)
    change (Sum.inl a = (Sum.inl c : A ⊕ B) ∧ Sum.inr b = (Sum.inr d : A ⊕ B)) ∨
      (Sum.inl a = (Sum.inr d : A ⊕ B) ∧ Sum.inr b = (Sum.inl c : A ⊕ B)) at eq
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hle
  have htwo : Nat.card B * 2 ≤ Nat.card T.edgeSet := by
    refine le_trans ?_ hle
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      using (Finset.sum_le_sum (s := Finset.univ) fun b _ => hcdeg b)
  have he : Nat.card T.edgeSet + 1 = Nat.card A + Nat.card B := by
    rw [← Nat.card_sum]
    exact ht.ncard_edgeSet_add_one
  omega

omit [Finite X] [Finite Y] [Nonempty A] [Nonempty B] in
theorem liu_of_embed (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B))
    (main : T.IsTree → Crossing T → (∀ x, Nat.card B ≤ degree G x) →
      (Nat.card A - 1) * Nat.card Y < pairs G → Copies G T)
    (ht : T.IsTree) (hc : Crossing T)
    (_hb : 2 ≤ Nat.card B)
    (hcdeg : ∀ b : B, 2 ≤ Nat.card {a : A // T.Adj (.inl a) (.inr b)})
    (hd : ∀ x, 2 * Nat.card A - 1 ≤ degree G x)
    (he : (Nat.card A - 1) * Nat.card Y < pairs G) : Copies G T := by
  apply main ht hc _ he
  intro x
  exact (column_bound T ht hcdeg).trans (le_trans (by omega) (hd x))

theorem sharp (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    let G := fun (_ : Fin a) (_ : Fin (b - 1)) => True
    (∀ x, degree G x = b - 1) ∧ (a - 1) * (b - 1) < pairs G ∧
    IsEmpty (Fin b ↪ Fin (b - 1)) := by
  dsimp only
  refine ⟨fun x => ?_,?_,⟨fun g => ?_⟩⟩
  · unfold degree
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), Nat.card_fin]
  · unfold pairs
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), Nat.card_prod,
      Nat.card_fin, Nat.card_fin]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · have h := Nat.card_le_card_of_injective g g.injective
    rw [Nat.card_fin,Nat.card_fin] at h
    omega

end Shore
