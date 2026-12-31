module
public import AsymmetricCovering.Palette
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Labeling
open scoped Classical
noncomputable section
variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [AddCommGroup U] [DecidableEq I]
  [Fintype I] [Fintype Fˣ] [Fintype K] [Fintype Iˣ] [Fintype U] [Fintype Ω]
variable (T : Tower F I K) {W W₀ : Finset K} {s₀ s₁ H : ℕ}
  (w : W) (e : (I × W × U) ≃ Fin H)
  {p ρ ξ Q τ α : ℝ} {q : Ω → ℝ} {g : Ω → Exclusions F I K U}

theorem score (hsub : W₀ ⊆ W) (hs : ∑ y, q y = 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hl : 1-ρ ∈ Set.Icc (0:ℝ) 1)
    (hc : W.card = ⌊(1-α)*Fintype.card K⌋₊)
    (h : Facts T W W₀ s₀ s₁ p ρ ξ Q q g)
    (P : Ω → Finset ((I × K) × Recode.Move F U))
    (hd : ∀ y a, a ∈ P y → a.2 ∉ g y a.1)
    (hm : τ * Fintype.card (Action F I K U) ≤
      ∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * ((P z.2).card:ℝ)) :
    (τ - frozenLoss (Fintype.card Fˣ) (Fintype.card I) p α ξ (Fintype.card K)) *
      Fintype.card (State I K U) * Fintype.card (Action F I K U) ≤
      ∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z *
        ∑ X, (((P z.2).image (T.frozen (label T w e z.1) X (g z.2))).card:ℝ) := by
  let Z := Model I U Ω W W₀ s₀ s₁
  let A := fun z : Z => (P z.2).image (indexAct T)
  let S := fun (z : Z) (X : State I K U) => (A z).filter fun a =>
    T.keeps W₀ W z.1.1 (List.ofFn z.1.2.1) (List.ofFn z.1.2.2)
      (X + T.delta a) (g z.2) a.1.1
  let f := fun (z : Z) X => output T w e z.1 X (g z.2)
  refine le_trans (frozen_count _ h.nonneg A S f (fun _ _ => filter_subset _ _)
    τ (Fintype.card Fˣ) (Fintype.card I) p α ξ (Fintype.card K)
    (by positivity) (by positivity) hp.1 (by positivity) ?_ ?_ ?_) ?_
  · refine hm.trans (sum_le_sum fun z _ => ?_)
    have hi : Function.Injective (indexAct T (U := U)) :=
      Function.LeftInverse.injective (g := fun a => (T.address a,a.1.2,a.2.2)) (recoverAct T)
    unfold A
    rw [card_image_of_injective _ hi]
  · have hb := discarded_arrivals T ⟨w,w.property⟩ hs hp hl h A S
      (fun a => Equiv.addRight (T.delta a)) (fun a => a.1.1)
      (fun _ _ _ ha hk => mem_filter.mpr ⟨ha,hk⟩)
    simp only [Dir,Fintype.card_prod,Nat.cast_mul,hc] at hb ⊢
    exact hb
  · let R := fun z : Z => T.lookup W₀ W z.1.1 (List.ofFn z.1.2.1) (List.ofFn z.1.2.2) (g z.2)
    have he := T.record_loss _ h.nonneg h.total p R S f (fun _ _ _ => rfl)
    have hr : ∀ z X, ∀ a ∈ S z X,
        T.original (R z) X.1 X.2.1 X.2.2 a (f z X a).2 ∨
        ∃ b, T.other (R z) X.1 X.2.1 X.2.2 a (f z X a).2 b := by
      intro z X a ha
      obtain ⟨ha,hk⟩ := mem_filter.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      have hd' := hd z.2 _ (show (T.address (indexAct T b),(indexAct T b).1.2,
        (indexAct T b).2.2) ∈ P z.2 by rwa [recoverAct])
      have hx := T.paint_record W₀ W z.1.1 (List.ofFn z.1.2.1) (List.ofFn z.1.2.2)
        hsub (g z.2) X (indexAct T b) hd' hk
      simp only [f,output,label,code_good w e _ hx.1]
      exact hx.2
    have hx := he hr (fun i u v huv => (h.pair i i u v (by simpa using huv)).le)
    simp only [Dir,Fintype.card_prod,Nat.cast_mul] at hx ⊢
    exact hx
  · exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun X _ => Nat.cast_le.mpr (image_bound T w e z.1 X (g z.2) (P z.2)))
      (h.nonneg z)
end
end AsymmetricCovering.Stream
