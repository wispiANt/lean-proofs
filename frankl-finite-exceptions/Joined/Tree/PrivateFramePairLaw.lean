module

public import Joined.Tree.PrivateFrameOrder

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

set_option maxHeartbeats 1250000
set_option maxRecDepth 4000

/-- Reshuffling uniformly inside the two position cells produces an
independent uniform order conditional on the image of the central
frame. The identity holds for tests of both trials at once. -/
theorem private_frame_pair_disintegration {m k : ℕ} (A : Row m)
    (hA : A ∈ slice m k)
    (F : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℝ) :
    let G := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • A = A)
    let S (B : Row m) := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • A = B)
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ ∈ G, F π (π*ρ)) =
      𝔼 B ∈ slice m k, 𝔼 π ∈ S B, 𝔼 ρ ∈ S B, F π ρ := by
  intro G S
  have he (π : Equiv.Perm (Fin m)) :
      (𝔼 ρ ∈ G, F π (π*ρ)) = 𝔼 ρ ∈ S (π • A), F π ρ :=
    conditional_frame_order A (π • A) π rfl (F π)
  obtain ⟨R,hR,hAvg⟩ := private_frame_order_disintegration A hA
  calc
    _ = (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ ∈ S (π • A), F π ρ) := expect_congr rfl (fun π _ => he π)
    _ = (𝔼 B ∈ slice m k, 𝔼 π ∈ G, 𝔼 ρ ∈ S ((R B*π) • A), F (R B*π) ρ) :=
      hAvg (fun π => 𝔼 ρ ∈ S (π • A), F π ρ)
    _ = 𝔼 B ∈ slice m k, 𝔼 π ∈ G, 𝔼 ρ ∈ S B, F (R B*π) ρ := by
      refine expect_congr rfl fun B hb => expect_congr rfl fun π hp => ?_
      have hπ : π • A = A := (mem_filter.mp hp).2
      rw [mul_smul,hπ,(hR B hb).1]
    _ = _ := expect_congr rfl fun B hb =>
      conditional_frame_order A B (R B) (hR B hb).1 (fun π => 𝔼 ρ ∈ S B, F π ρ)

end WindowTree
