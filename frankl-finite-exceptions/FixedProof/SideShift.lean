module

public import FixedProof.CentralScore
public import FixedProof.Projection

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m : ℕ} {I H A G : Finset (Fin n)}

/-- The zero-rank score on the prescribed side, after marginalizing the
hidden designation. The chosen slot is in the zero-rank set in a
recipient row and in its complement in every other case. -/
theorem side_shift_of_designation (hI : IsSide n m I) (hA : A ⊆ I)
    (hA₀ : 0 < A.card) (hAI : A.card < I.card) (included : Bool)
    (hH : H ⊆ if included then A else I \ A) (hH₀ : H.Nonempty)
    (hG : G ⊆ I) (hG₀ : G.Nonempty) (c : Fin n → ℝ) (centre : ∑ x ∈ I, c x = 0) :
    avg n m (fun σ => designationDensity I G (σ • H) * ∑ x ∈ σ • A, c x) =
      rowShift I.card A.card included (mean G c) := by
  let Z := if included then A else I \ A
  have hZ : Z ⊆ I := by
    unfold Z
    split
    · exact hA
    · exact sdiff_subset
  have blind : Blind m Z (fun σ => ∑ x ∈ σ • A, c x) := by
    intro σ π _ hπ
    dsimp only
    rw [mul_smul]
    have unchanged : π • A = A := by
      cases included
      · exact smul_disj hπ (disjoint_left.mpr fun x hx hZx => (mem_sdiff.mp hZx).2 hx)
      · exact smul_super hπ le_rfl
    rw [unchanged]
  rw [row_likelihood hI hZ hH hH₀ hG hG₀ blind]
  have cardZ : Z.card = if included then A.card else I.card - A.card := by
    unfold Z
    split_ifs <;> simp only [card_sdiff_of_subset hA]
  have smulZ (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) :
      σ • Z = if included then σ • A else I \ (σ • A) := by
    unfold Z
    split_ifs
    · rfl
    · change (I \ A).image σ = I \ A.image σ
      rw [image_sdiff _ _ σ.injective]
      exact congrArg (fun X => X \ A.image σ) (smul_side hI hσ)
  rw [avg_congr (fun σ hσ => by rw [cardZ, smulZ σ hσ])]
  exact (avg_side hI hA _).trans (side_central_score hG hG₀ hA₀ hAI c centre included)

end Last.Signs
