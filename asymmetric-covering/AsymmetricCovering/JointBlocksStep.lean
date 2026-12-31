module
public import AsymmetricCovering.JointBlocksFrozen

/-! Uniform frozen estimates imply the directed compression property. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Labeling
noncomputable section
set_option synthInstance.maxSize 4096

variable {F I K : Type} [Field F] [Field I] [Field K] [DecidableEq F] [DecidableEq I]
  [DecidableEq K] [Fintype F] [Fintype Fˣ] [Fintype I] [Fintype K]
variable (T : Tower F I K)

def short_uniform (H : ℕ) (β err C : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], ∀ τ : ℝ, 0 < τ → τ ≤ 1-β →
    T.FrozenBound (ZMod L) (H*L) β τ err C

theorem step_of_uniform {Q H : ℕ} {β err C : ℝ}
    (hQ : Fintype.card F = Q) (hb : 0 ≤ β) (hf : T.short_uniform H β err C) :
    StepWithLoss Q (Fintype.card (I × K)) H β (err + C / Fintype.card (I × K)) := by
  intro n L hL τ ht hu ha
  let _ : NeZero L := ⟨hL.ne'⟩
  let e := (Fintype.equivFinOfCardEq hQ).symm
  let g := (Fintype.equivFinOfCardEq (ZMod.card L)).symm
  exact T.frozen_to_cube e g ht hb hu (hf L τ ht hu) ha

def sized_frozen (Q m M : ℕ) (β ξ C : ℝ) : Prop :=
  ∃ (F I K : Type) (_ : Field F) (_ : Field I) (_ : Field K)
      (_ : DecidableEq F) (_ : DecidableEq I) (_ : DecidableEq K)
      (_ : Fintype F) (_ : Fintype Fˣ) (_ : Fintype I) (_ : Fintype K)
      (T : Tower F I K),
    Fintype.card F = Q ∧ Fintype.card I = m ∧ Fintype.card K = M ∧
    T.short_uniform (contracted m M β) β (errorTerm Q m M β ξ) C

theorem compression_of_tables (h : LargeSizes sized_frozen) : Compression := by
  apply compression_of_explicit
  intro f hf β hb hu a
  obtain ⟨m,hm,h₁⟩ := h f hf β hb hu a
  refine ⟨m,hm,fun ξ hξ => ?_⟩
  obtain ⟨C,h₂⟩ := h₁ ξ hξ
  refine ⟨C,fun b => ?_⟩
  obtain ⟨M,hM,F,I,K,_,_,_,_,_,_,_,_,_,_,T,hQ,hi,hk,hf'⟩ := h₂ b
  have hs := T.step_of_uniform hQ hb.le hf'
  rw [Fintype.card_prod,hi,hk] at hs
  exact ⟨M,hM,hs⟩

end
end AsymmetricCovering.Geometry.Tower
