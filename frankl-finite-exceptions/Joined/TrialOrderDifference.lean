module

public import Mathlib.Analysis.Complex.Basic
public import Joined.TrialOverlapOrder

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

private theorem inner_expect_re {Ω : Type*} (S : Finset Ω) (f : Ω → ℂ) :
    (𝔼 x ∈ S, f x).re = 𝔼 x ∈ S, (f x).re :=
  map_expect (Complex.reLm.restrictScalars ℚ≥0) f S

private theorem inner_expect_im {Ω : Type*} (S : Finset Ω) (f : Ω → ℂ) :
    (𝔼 x ∈ S, f x).im = 𝔼 x ∈ S, (f x).im :=
  map_expect (Complex.imLm.restrictScalars ℚ≥0) f S
theorem trial_order_law_difference {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (h' : Disjoint B D) (p q : α) (hp : p ∈ A)
    (hq : q ∉ A ∪ C) (F : Finset α → Finset α → Finset β → Finset β → ℂ) :
    let E (t : α) := 𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      F (A.map π.toEmbedding) ((insert t C).map π.toEmbedding)
        (B.map τ.toEmbedding) (D.map τ.toEmbedding)
    let one₁ (X : Finset α) := (powersetCard (C.card+1) (univ : Finset α)).filter
      (fun Y => (X ∩ Y).card = 1)
    let dis₁ (X : Finset α) := powersetCard (C.card+1) (univ \ X)
    let dis₂ (U : Finset β) := powersetCard D.card (univ \ U)
    E p - E q =
      (𝔼 X ∈ powersetCard A.card (univ : Finset α),
        𝔼 U ∈ powersetCard B.card (univ : Finset β),
          𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, F X Y U V) -
      (𝔼 X ∈ powersetCard A.card (univ : Finset α),
        𝔼 U ∈ powersetCard B.card (univ : Finset β),
          𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, F X Y U V) := by
  intro E one₁ dis₁ dis₂
  have hq' : q ∉ A ∧ q ∉ C := by simpa only [mem_union, not_or] using hq
  have hd : Disjoint A (insert q C) := disjoint_insert_right.mpr ⟨hq'.1,h⟩
  have hr (G : Finset α → Finset α → Finset β → Finset β → ℝ)
      (t : α) (T : Finset α → Finset (Finset α))
      (ht : ∀ f : Finset α → Finset α → ℝ,
        (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) ((insert t C).map π.toEmbedding)) =
          𝔼 X ∈ powersetCard A.card (univ : Finset α), 𝔼 Y ∈ T X, f X Y) :
      (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        G (A.map π.toEmbedding) ((insert t C).map π.toEmbedding)
          (B.map τ.toEmbedding) (D.map τ.toEmbedding)) =
      𝔼 X ∈ powersetCard A.card (univ : Finset α),
        𝔼 U ∈ powersetCard B.card (univ : Finset β),
          𝔼 Y ∈ T X, 𝔼 V ∈ dis₂ U, G X Y U V := by
    rw [ht (fun X Y => 𝔼 τ : Equiv.Perm β, G X Y (B.map τ.toEmbedding) (D.map τ.toEmbedding))]
    refine expect_congr rfl fun X _ => ?_
    rw [expect_comm (powersetCard B.card _) (T X)]
    exact expect_congr rfl fun Y _ => trial_disjoint_order B D h' (G X Y)
  have ho (G) := hr G p one₁ (trial_overlap_order A C h p hp)
  have hz (G) := hr G q dis₁ (fun f => by
    simpa only [dis₁, card_insert_of_notMem hq'.2] using trial_disjoint_order A (insert q C) hd f)
  apply Complex.ext
  · simp only [E, Complex.sub_re, inner_expect_re]
    exact congrArg₂ (· - ·) (ho (fun X Y U V => (F X Y U V).re))
      (hz (fun X Y U V => (F X Y U V).re))
  · simp only [E, Complex.sub_im, inner_expect_im]
    exact congrArg₂ (· - ·) (ho (fun X Y U V => (F X Y U V).im))
      (hz (fun X Y U V => (F X Y U V).im))

end Window.Pairs
