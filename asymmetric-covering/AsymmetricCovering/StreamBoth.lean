module
public import AsymmetricCovering.StreamFacts
public import AsymmetricCovering.ThinTables
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! Matching streams for arbitrary finite external seeds. -/
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Cells
open scoped Classical
noncomputable section

def Uniform (F I K : Type) [Field F] [Field I] [Field K] [DecidableEq I] [Fintype I]
    [Fintype Iˣ] [Fintype Fˣ] [Fintype K] (W W₀ : Finset K) (s₀ s₁ : ℕ) (p β ρ ξ Q : ℝ) :=
  ∀ (U Ω : Type) [Fintype U] [Nonempty U] [Fintype Ω] (T : Tower F I K)
    (q : Ω → ℝ) (_ : ∀ y, 0 ≤ q y) (_ : ∑ y, q y = 1)
    (g : Ω → Exclusions F I K U) (t : I × K → Set (Fˣ × U) → ℝ)
    (_ : ∀ b, ∑ u, t b u = 1) (_ : ∀ b u, 0 ≤ t b u)
    (_ : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β)
    (_ : ∀ b, Thin.push q g b = mass t b),
    Facts T W W₀ s₀ s₁ p ρ ξ Q q g

theorem both (F I : Type) [Field F] [Field I] [DecidableEq I]
    [Fintype I] [Fintype Iˣ] [Fintype Fˣ] (p β ξ : ℝ)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) 1) (hξ : 0 < ξ) :
    let ρ := density (Fintype.card Iˣ) p β
    ∃ s₀ s₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ ∃ threshold Q : ℝ, 0 < Q ∧
    ∀ (K : Type) [Field K] [Fintype K], threshold ≤ Fintype.card K →
    ∃ W W₀ : Finset K, W₀ ⊆ W ∧ W₀.Nonempty ∧ W.Nonempty ∧
      W.card = ⌊ρ * Fintype.card K⌋₊ ∧
      W₀.card = ⌊ρ * (1-p)^(Fintype.card Fˣ - 1) * Fintype.card K⌋₊ ∧
      Uniform F I K W W₀ s₀ s₁ p β ρ ξ Q := by
  intro ρ
  obtain ⟨s₀,s₁,hs₀,hs₁,D,Q,hQ,h⟩ := both_matchings F I p β ξ hp hb hξ
  refine ⟨s₀,s₁,hs₀,hs₁,D,Q,hQ,?_⟩
  intro K _ _ hK
  obtain ⟨W,W₀,hsub,hne,hne',hw,hw₀,h'⟩ := h K hK
  refine ⟨W,W₀,hsub,hne,hne',hw,hw₀,?_⟩
  intro U Ω _ _ _ T q hq hs g t ht hn ht' hg
  have hρ : ρ ∈ Set.Ioc (0:ℝ) 1 := density_bounds _ hp.1.le hb.1.le
  obtain ⟨h₀,h₁,hQ',_⟩ := h' U T t ht hn ht'
  refine facts_of_means T W W₀ hne' hne s₀ s₁ p ρ ξ Q ⟨hp.1.le,hp.2.le⟩
    ⟨sub_nonneg.mpr hρ.2,sub_le_self _ hρ.1.le⟩ q hq hs g t ht hn ?_ h₀ h₁ hQ'
  intro b
  rw [← hg b,Thin.push]
  exact sum_congr rfl fun y _ => by congr 1

end
end AsymmetricCovering.Stream
