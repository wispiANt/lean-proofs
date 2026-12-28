module

public import Joined.Tree.PrivateFrameOrder

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Permutations of unrevealed positions, fixing each revealed
position pointwise. -/
def privatePositionFixer {m : ℕ} (A : Row m) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {π | ∀ x ∈ A, π x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {u v} hu hv x hx => by change u (v x) = x; rw [hv x hx,hu x hx]
  inv_mem' := fun {u} hu x hx => by
    apply u.injective
    change u (u.symm x) = u x
    rw [Equiv.apply_symm_apply,hu x hx]

set_option maxHeartbeats 800000 in
/-- Conditional on an exact revealed position assignment, the image of
any fresh position block has the uniform law on the remaining labels. -/
theorem private_fresh_order_marginal {m k : ℕ} (A B : Row m) (hB : B ∈ Aᶜ.powersetCard k)
    (π : Equiv.Perm (Fin m)) (f : Row m → ℝ) :
    (𝔼 ρ ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ∀ x ∈ A, ρ x = x), f ((π*ρ) • B)) =
      𝔼 X ∈ (π • Aᶜ).powersetCard k, f X := by
  classical
  let G := privatePositionFixer A
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ∀ x ∈ A, ρ x = x)
  let O := Aᶜ.powersetCard k
  let F (X : Row m) := f (π • X)
  have hfix (ρ : Equiv.Perm (Fin m)) (hρ : ρ ∈ S) : ρ ∈ G := (mem_filter.mp hρ).2
  have hS : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have hmap (ρ : Equiv.Perm (Fin m)) (hρ : ρ ∈ S) (X : Row m) (hX : X ∈ O) : ρ • X ∈ O := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
    refine mem_powersetCard.mpr ⟨?_,(Finset.card_smul_finset _ _).trans hcard⟩
    intro x hx
    rw [← image_smul] at hx
    obtain ⟨z,hz,he⟩ := mem_image.mp hx
    rw [mem_compl]
    intro hxA
    have hx' := (hfix ρ hρ) x hxA
    exact mem_compl.mp (hsub hz) ((ρ.injective (he.trans hx'.symm)).symm ▸ hxA)
  have hshift (X : Row m) (hX : X ∈ O) :
      (𝔼 ρ ∈ S, F (ρ • X)) = 𝔼 ρ ∈ S, F (ρ • B) := by
    obtain ⟨θ,hθ,hid⟩ := position_set_shuffle B X ((mem_powersetCard.mp hB).2.trans (mem_powersetCard.mp hX).2.symm)
    have hθG : θ ∈ G := fun x hx => hid x (iff_of_false
      (fun h => mem_compl.mp ((mem_powersetCard.mp hB).1 h) hx)
      (fun h => mem_compl.mp ((mem_powersetCard.mp hX).1 h) hx))
    refine expect_bij' (fun ρ _ => ρ*θ) (fun ρ _ => ρ*θ⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      exact mem_filter.mpr ⟨mem_univ _,G.mul_mem (hfix ρ hρ) hθG⟩
    · intro ρ hρ
      exact mem_filter.mpr ⟨mem_univ _,G.mul_mem (hfix ρ hρ) (G.inv_mem hθG)⟩
    · intro ρ _; exact mul_inv_cancel_right _ _
    · intro ρ _; exact inv_mul_cancel_right _ _
    · intro ρ _; rw [mul_smul,hθ]
  have hperm (ρ : Equiv.Perm (Fin m)) (hρ : ρ ∈ S) :
      (𝔼 X ∈ O, F (ρ • X)) = 𝔼 X ∈ O, F X := by
    refine expect_bij' (fun X _ => ρ • X) (fun X _ => ρ⁻¹ • X) (hmap ρ hρ) (hmap ρ⁻¹ ?_)
      (fun X _ => inv_smul_smul ρ X) (fun X _ => smul_inv_smul ρ X) (fun _ _ => rfl)
    exact mem_filter.mpr ⟨mem_univ _,G.inv_mem (hfix ρ hρ)⟩
  have hmean : (𝔼 ρ ∈ S, F (ρ • B)) = 𝔼 X ∈ O, F X := by
    calc
      _ = 𝔼 X ∈ O, 𝔼 ρ ∈ S, F (ρ • X) := by
        rw [expect_congr rfl hshift,expect_const ⟨B,hB⟩]
      _ = 𝔼 ρ ∈ S, 𝔼 X ∈ O, F (ρ • X) := expect_comm ..
      _ = _ := (expect_congr rfl hperm).trans (expect_const hS _)
  have hfinal : (𝔼 X ∈ O, F X) = 𝔼 X ∈ (π • Aᶜ).powersetCard k, f X := by
    have hm (X : Row m) : π • X = X.map π.toEmbedding := by
      rw [← image_smul,map_eq_image]
      rfl
    rw [hm Aᶜ,powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
    change (∑ X ∈ O, F X)/(O.card : ℝ) = (∑ X ∈ O, f (X.map π.toEmbedding))/(O.card : ℝ)
    simp only [F,hm]
  simpa only [F,S,mul_smul] using hmean.trans hfinal

set_option maxHeartbeats 650000 in
/-- Average a decision that depends on the revealed order and a fresh
row. The test can remember any information carried by the revealed
positions. The fresh row is averaged over their actual complement. -/
theorem private_fresh_order_disintegration {m k : ℕ} (A B : Row m) (hB : B ∈ Aᶜ.powersetCard k)
    (f : Equiv.Perm (Fin m) → Row m → ℝ)
    (h : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ A, ρ x = x) → ∀ X, f (π*ρ) X = f π X) :
    (𝔼 π : Equiv.Perm (Fin m), f π (π • B)) =
      𝔼 π : Equiv.Perm (Fin m), 𝔼 X ∈ (π • Aᶜ).powersetCard k, f π X := by
  classical
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ∀ x ∈ A, ρ x = x)
  let g (π : Equiv.Perm (Fin m)) := f π (π • B)
  have hS : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have he (ρ : Equiv.Perm (Fin m)) (hρ : ρ ∈ S) :
      (𝔼 π : Equiv.Perm (Fin m), g π) = 𝔼 π : Equiv.Perm (Fin m), f π ((π*ρ) • B) := by
    symm
    exact Fintype.expect_equiv (Equiv.mulRight ρ) _ _ (fun π => (h π ρ ((mem_filter.mp hρ).2) _).symm)
  change (𝔼 π : Equiv.Perm (Fin m), g π) = _
  calc
    _ = 𝔼 ρ ∈ S, 𝔼 π : Equiv.Perm (Fin m), f π ((π*ρ) • B) := by
      rw [expect_congr rfl (fun ρ hρ => (he ρ hρ).symm),expect_const hS]
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ ∈ S, f π ((π*ρ) • B) := expect_comm ..
    _ = _ := expect_congr rfl fun π _ => private_fresh_order_marginal A B hB π (f π)

end WindowTree
