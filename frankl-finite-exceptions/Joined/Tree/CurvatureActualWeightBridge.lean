module

public import Joined.Tree.CurvatureOrderedBridge
public import Joined.Tree.CurvatureScoreStep

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

set_option maxHeartbeats 820000 in
/-- Apply a test to the images of an observed and a second
positional frame under the same pair of actual orders. Conditional
on the observed frame, the second frame uses independent uniform
addition and deletion blocks. -/
theorem curvature_actual_frame_bridge {m N k l d : ℕ}
    (A B : Row m) (C D : Row N) (hA : A ∈ slice m k) (hC : C ∈ slice N l)
    (hB : A ⊆ B) (hD : D ⊆ C) (hdI : (B \ A).card = d) (hdO : (C \ D).card = d)
    (F : Row m → Row N → Row m → Row N → ℝ) :
    (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      F (p.1 • A) (p.2 • C) (p.1 • B) (p.2 • D)) =
      𝔼 U ∈ slice m k, 𝔼 V ∈ slice N l,
        𝔼 X ∈ Uᶜ.powersetCard d, 𝔼 Y ∈ V.powersetCard d, F U V (U∪X) (V \ Y) := by
  let R := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = A)) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • C = C))
  let S (U : Row m) (V : Row N) := ((univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • A = U)) ×ˢ
    ((univ : Finset (Equiv.Perm (Fin N))).filter (fun p => p • C = V))
  let G (p : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) := F (p.1 • A) (p.2 • C) (p.1 • B) (p.2 • D)
  have hR : R.Nonempty := ⟨(1,1),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩,
    mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩⟩
  have ht := private_two_part_frame_pair_disintegration A C hA hC (fun p _ => G p)
  change (𝔼 p : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)), 𝔼 _ ∈ R, G p) =
    𝔼 U ∈ slice m k, 𝔼 V ∈ slice N l, 𝔼 p ∈ S U V, 𝔼 _ ∈ S U V, G p at ht
  rw [expect_congr rfl (fun p _ => expect_const hR (G p))] at ht
  change (𝔼 p : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)), G p) = _
  refine ht.trans (expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_)
  obtain ⟨p,hp⟩ := relabel_row ((mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hU).2.symm)
  obtain ⟨q,hq⟩ := relabel_row ((mem_powersetCard.mp hC).2.trans (mem_powersetCard.mp hV).2.symm)
  have hS : (S U V).Nonempty := ⟨(p,q),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,
    mem_filter.mpr ⟨mem_univ _,hq⟩⟩⟩
  rw [expect_congr rfl (fun p _ => expect_const hS (G p))]
  have hcell (p : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N))) (hp : p ∈ S U V) : G p = F U V (p.1 • B) (p.2 • D) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    dsimp only [G]
    rw [(mem_filter.mp h₁).2,(mem_filter.mp h₂).2]
  rw [expect_congr rfl hcell]
  unfold S
  rw [expect_product]
  exact curvature_conditional_order_bridge A B U C D V hB hD hdI hdO
    ((mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hU).2.symm)
    ((mem_powersetCard.mp hC).2.trans (mem_powersetCard.mp hV).2.symm) (F U V)

end WindowTree
