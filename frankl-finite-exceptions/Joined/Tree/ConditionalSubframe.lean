module

public import Joined.Tree.PrivateProductFramePairLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- An arbitrary half of an unordered frame has the uniform subset
law conditional on the image of the whole frame. -/
theorem conditional_subframe_order {m k : ℕ} (A B C : Row m) (hC : C ∈ A.powersetCard k)
    (hAB : A.card = B.card) (f : Row m → ℝ) :
    (𝔼 π ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun π => π • A = B), f (π • C)) =
      𝔼 X ∈ B.powersetCard k, f X := by
  classical
  obtain ⟨θ,hθ⟩ := relabel_row hAB
  rw [← conditional_frame_order A B θ hθ]
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun π => π • A = A)
  let F (X : Row m) := f (θ • X)
  let E := A.powersetCard k
  have hS : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩
  have hmap (π : Equiv.Perm (Fin m)) (hπ : π • A = A) (X : Row m) (hX : X ∈ E) : π • X ∈ E := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
    refine mem_powersetCard.mpr ⟨?_,(Finset.card_smul_finset _ _).trans hcard⟩
    have hh : π • X ⊆ π • A := by
      rw [← image_smul,← image_smul]
      exact image_subset_image hsub
    rwa [hπ] at hh
  have hv (π : Equiv.Perm (Fin m)) (hπ : π ∈ S) :
      (𝔼 X ∈ E, F (π • X)) = 𝔼 X ∈ E, F X := by
    have hπ' := (mem_filter.mp hπ).2
    have hi : π⁻¹ • A = A := by calc
      _ = π⁻¹ • (π • A) := by rw [hπ']
      _ = _ := inv_smul_smul π A
    exact expect_bij' (fun X _ => π • X) (fun X _ => π⁻¹ • X) (hmap π hπ') (hmap π⁻¹ hi)
      (fun X _ => inv_smul_smul π X) (fun X _ => smul_inv_smul π X) (fun _ _ => rfl)
  have hs (X : Row m) (hX : X ∈ E) :
      (𝔼 π ∈ S, F (π • X)) = 𝔼 π ∈ S, F (π • C) := by
    obtain ⟨σ,hσ,hfix⟩ := position_set_shuffle C X ((mem_powersetCard.mp hC).2.trans (mem_powersetCard.mp hX).2.symm)
    have hA : σ • A = A := by
      refine eq_of_subset_of_card_le ?_ (by rw [Finset.card_smul_finset])
      intro x hx
      rw [← image_smul] at hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      by_contra hn
      have hfix' := hfix (σ y) (iff_of_false
        (fun hb => hn ((mem_powersetCard.mp hC).1 hb))
        (fun hb => hn ((mem_powersetCard.mp hX).1 hb)))
      have he : σ y = y := σ.injective hfix'
      apply hn
      change σ y ∈ A
      rwa [he]
    have hinv : σ⁻¹ • A = A := by calc
      _ = σ⁻¹ • (σ • A) := by rw [hA]
      _ = _ := inv_smul_smul σ A
    refine expect_bij' (fun π _ => π*σ) (fun π _ => π*σ⁻¹) ?_ ?_
      (fun π _ => mul_inv_cancel_right π σ) (fun π _ => inv_mul_cancel_right π σ) ?_
    · intro π hπ
      exact mem_filter.mpr ⟨mem_univ _,by rw [mul_smul,hA,(mem_filter.mp hπ).2]⟩
    · intro π hπ
      exact mem_filter.mpr ⟨mem_univ _,by rw [mul_smul,hinv,(mem_filter.mp hπ).2]⟩
    · intro π _; rw [mul_smul,hσ]
  have hmean : (𝔼 π ∈ S, F (π • C)) = 𝔼 X ∈ E, F X := by
    calc
      _ = 𝔼 X ∈ E, 𝔼 π ∈ S, F (π • X) := by rw [expect_congr rfl hs,expect_const ⟨C,hC⟩]
      _ = 𝔼 π ∈ S, 𝔼 X ∈ E, F (π • X) := expect_comm ..
      _ = _ := (expect_congr rfl hv).trans (expect_const hS _)
  have hforward (X : Row m) (hX : X ∈ E) : θ • X ∈ B.powersetCard k := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
    refine mem_powersetCard.mpr ⟨?_,(Finset.card_smul_finset _ _).trans hcard⟩
    rw [← hθ,← image_smul,← image_smul]
    exact image_subset_image hsub
  have hback (X : Row m) (hX : X ∈ B.powersetCard k) : θ⁻¹ • X ∈ E := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
    refine mem_powersetCard.mpr ⟨?_,(Finset.card_smul_finset _ _).trans hcard⟩
    rw [show A = θ⁻¹ • B by rw [← hθ,inv_smul_smul],← image_smul,← image_smul]
    exact image_subset_image hsub
  have he : (𝔼 X ∈ E, F X) = 𝔼 X ∈ B.powersetCard k, f X :=
    expect_bij' (fun X _ => θ • X) (fun X _ => θ⁻¹ • X) hforward hback
      (fun X _ => inv_smul_smul θ X) (fun X _ => smul_inv_smul θ X) (fun _ _ => rfl)
  simpa only [S,F,mul_smul] using hmean.trans he

end WindowTree
