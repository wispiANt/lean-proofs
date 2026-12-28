module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

abbrev JointRowPositions (A B O : Type*) := A ⊕ (B ⊕ O)

def jointRowPermutation {A B O : Type*} (p : Equiv.Perm A) (q : Equiv.Perm B)
    (r : Equiv.Perm O) : Equiv.Perm (JointRowPositions A B O) :=
  p.sumCongr (q.sumCongr r)

def jointOrderedCoefficient {A B O Λ S T : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ] [Fintype S] [Fintype T]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ)
    (a : S → A) (b : T → B) (o : S ⊕ T → O) : ℝ :=
  (∑ p : JointRowPositions A B O ≃ Λ, F p *
    (∏ i : S, (v (p (.inl (a i)))-v (p (.inr (.inr (o (.inl i))))))) *
    (∏ j : T, (v (p (.inr (.inl (b j))))-v (p (.inr (.inr (o (.inr j)))))))) /
    (Fintype.card (JointRowPositions A B O ≃ Λ):ℝ)

/-- The mixed coefficient of a row test is unchanged by using
different disjoint position lists for the two kinds of exchanges.
The outside positions are distinct across both kinds. -/
theorem joint_ordered_coefficient_exchange {A B O Λ S T : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Fintype Λ] [Fintype S] [Fintype T]
    [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]
    (v : Λ → ℝ) (F : (JointRowPositions A B O ≃ Λ) → ℝ)
    (hF : ∀ a b o p, F ((jointRowPermutation a b o).trans p) = F p)
    (a a' : S → A) (b b' : T → B) (o o' : S ⊕ T → O)
    (ha : Function.Injective a) (ha' : Function.Injective a')
    (hb : Function.Injective b) (hb' : Function.Injective b')
    (ho : Function.Injective o) (ho' : Function.Injective o') :
    jointOrderedCoefficient v F a b o = jointOrderedCoefficient v F a' b' o' := by
  obtain ⟨P,hP⟩ := Equiv.Perm.exists_extending_pair a a' ha ha'
  obtain ⟨Q,hQ⟩ := Equiv.Perm.exists_extending_pair b b' hb hb'
  obtain ⟨R,hR⟩ := Equiv.Perm.exists_extending_pair o o' ho ho'
  let E := jointRowPermutation P Q R
  let U := Equiv.equivCongr E.symm (Equiv.refl Λ)
  have hU (p : JointRowPositions A B O ≃ Λ) : U p = E.trans p := by
    ext j
    simp [U,Equiv.equivCongr_apply_apply]
  let H₀ (p : JointRowPositions A B O ≃ Λ) := F p *
    (∏ i : S, (v (p (.inl (a i)))-v (p (.inr (.inr (o (.inl i))))))) *
    (∏ j : T, (v (p (.inr (.inl (b j))))-v (p (.inr (.inr (o (.inr j)))))))
  let H₁ (p : JointRowPositions A B O ≃ Λ) := F p *
    (∏ i : S, (v (p (.inl (a' i)))-v (p (.inr (.inr (o' (.inl i))))))) *
    (∏ j : T, (v (p (.inr (.inl (b' j))))-v (p (.inr (.inr (o' (.inr j)))))))
  have hfg (p : JointRowPositions A B O ≃ Λ) : H₀ (U p) = H₁ p := by
    rw [hU]
    have hkey : F (E.trans p) = F p := hF P Q R p
    dsimp only [H₀,H₁]
    rw [hkey]
    simp only [E,Equiv.trans_apply,jointRowPermutation,Equiv.sumCongr_apply,
      Sum.map_inl,Sum.map_inr,hP,hQ,hR]
  change (∑ p, H₀ p)/(Fintype.card (JointRowPositions A B O ≃ Λ):ℝ) =
    (∑ p, H₁ p)/(Fintype.card (JointRowPositions A B O ≃ Λ):ℝ)
  rw [← Equiv.sum_comp U H₀]
  congr 1
  exact Finset.sum_congr rfl fun p _ => hfg p

end
end WindowMerge
