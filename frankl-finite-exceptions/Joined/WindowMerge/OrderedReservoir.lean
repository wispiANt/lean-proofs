module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Set

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {A B O Λ : Type*}
variable [Fintype A] [Fintype B] [Fintype O] [Fintype Λ]
variable [DecidableEq A] [DecidableEq B] [DecidableEq O] [DecidableEq Λ]

/-- Integration over all orderings of a reservoir of the specified size. -/
def orderedReservoirMean (G : Finset Λ) (F : (A → Λ) → ℝ) : ℝ :=
  𝔼 e : A ≃ G, F (fun a => (e a : Λ))

def reservoirRangeEquiv (f : A → Λ) (hf : Function.Injective f) :
    A ≃ (Finset.univ.image f : Finset Λ) :=
  (Equiv.ofInjective f hf).trans (Set.equivOfEq (by ext x; simp [Set.mem_range]))


omit [Fintype Λ] in
/-- Averaging within the positions of one reservoir erases its order exactly. -/
theorem ordered_reservoir_mean_eq (f : A → Λ) (hf : Function.Injective f)
    (F : (A → Λ) → ℝ) :
    (𝔼 p : Equiv.Perm A, F (f ∘ p)) = orderedReservoirMean (Finset.univ.image f) F := by
  let e := reservoirRangeEquiv f hf
  unfold orderedReservoirMean
  refine Fintype.expect_equiv (Equiv.equivCongr (Equiv.refl A) e) _ _ ?_
  intro p
  rfl

/-- The conditional joint average factors into the two reservoir averages.
Each observable may inspect the entire ordering of its own reservoir. -/
theorem ordered_reservoir_product (F : (A → Λ) → ℝ) (G : (B → Λ) → ℝ) :
    (𝔼 e : (A ⊕ (B ⊕ O)) ≃ Λ, F (e ∘ Sum.inl) * G (e ∘ Sum.inr ∘ Sum.inl)) =
      𝔼 e : (A ⊕ (B ⊕ O)) ≃ Λ,
        orderedReservoirMean (Finset.univ.image (e ∘ Sum.inl)) F *
        orderedReservoirMean (Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl)) G := by
  let L (e : (A ⊕ (B ⊕ O)) ≃ Λ) := e ∘ Sum.inl
  let R (e : (A ⊕ (B ⊕ O)) ≃ Λ) := e ∘ Sum.inr ∘ Sum.inl
  change (𝔼 e, F (L e) * G (R e)) =
    𝔼 e, orderedReservoirMean (Finset.univ.image (L e)) F *
      orderedReservoirMean (Finset.univ.image (R e)) G
  have hL (e : (A ⊕ (B ⊕ O)) ≃ Λ) :=
    ordered_reservoir_mean_eq (L e) (e.injective.comp Sum.inl_injective) F
  have hR (e : (A ⊕ (B ⊕ O)) ≃ Λ) :=
    ordered_reservoir_mean_eq (R e) (e.injective.comp (Sum.inr_injective.comp Sum.inl_injective)) G
  have hp (p : Equiv.Perm A) (q : Equiv.Perm B) :
      (𝔼 e : (A ⊕ (B ⊕ O)) ≃ Λ, F (L e ∘ p) * G (R e ∘ q)) =
        𝔼 e, F (L e) * G (R e) := by
    let k := Equiv.sumCongr p (Equiv.sumCongr q (Equiv.refl O))
    refine Fintype.expect_equiv (Equiv.equivCongr k.symm (Equiv.refl Λ)) _ _ ?_
    intro e
    rfl
  rw [show (fun e => orderedReservoirMean (Finset.univ.image (L e)) F *
      orderedReservoirMean (Finset.univ.image (R e)) G) =
      (fun e => 𝔼 p : Equiv.Perm A, 𝔼 q : Equiv.Perm B,
        F (L e ∘ p) * G (R e ∘ q)) by
      funext e
      rw [← hL e, ← hR e]
      simp_rw [Finset.mul_expect, Finset.expect_mul]
      exact Finset.expect_comm _ _ _]
  rw [Finset.expect_comm]
  simp_rw [Finset.expect_comm (s := (Finset.univ : Finset ((A ⊕ (B ⊕ O)) ≃ Λ)))
    (t := (Finset.univ : Finset (Equiv.Perm B))), hp, Fintype.expect_const]

end
end WindowMerge
