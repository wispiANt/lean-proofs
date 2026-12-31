module
public import AsymmetricCovering.UnmarkedParameters
import Mathlib.Tactic.Linarith
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000

/-! Joint version of Ye Lemmas 7 and 10. The constants and the two target
sets precede the choice of the short alphabet and the exclusion law. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset
open scoped Classical
noncomputable section

theorem both_matchings (F I : Type) [Field F] [Field I] [DecidableEq I]
    [Fintype I] [Fintype Iˣ] [Fintype Fˣ] (p β ξ : ℝ)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) 1) (hξ : 0 < ξ) :
    let ρ := density (Fintype.card Iˣ) p β
    ∃ s₀ s₁ : ℕ, 0 < s₀ ∧ 0 < s₁ ∧ ∃ threshold Q : ℝ, 0 < Q ∧
    ∀ (K : Type) [Field K] [Fintype K], threshold ≤ Fintype.card K →
    ∃ W W₀ : Finset K, W₀ ⊆ W ∧ W₀.Nonempty ∧ W.Nonempty ∧
      W.card = ⌊ρ * Fintype.card K⌋₊ ∧
      W₀.card = ⌊ρ * (1-p)^(Fintype.card Fˣ - 1) * Fintype.card K⌋₊ ∧
    ∀ (U : Type) [Fintype U] [Nonempty U] (T : Tower F I K)
      (t : I × K → Set (Fˣ × U) → ℝ) (_ : ∀ b, ∑ u, t b u = 1)
      (_ : ∀ b u, 0 ≤ t b u) (_ : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β),
      let d := capSize I K
      let n := Fintype.card (Point I K U)
      let o := fun z : Draw F I K U => T.secondOffers (seed W z) U d
      let S := fun z : Draw F I K U => T.liveSet (seed W z) z.2.2
      let μ := world (fun _ => trial p) t (trial (1-ρ))
      (∑ z, μ z * First.missed T.frame W₀ s₀ (base z)) ≤ ξ * Fintype.card (First.Pt I K) ∧
      (∑ z, μ z * Board.mean univ (s₁*n) ((o z).unmatched (S z) z.2.2)) ≤ ξ*n ∧
      (∀ z v, Board.mean univ (s₁*n) (fun es => (((o z).queries es {v}).card : ℝ)) ≤ Q) ∧
      (∀ z v es u u', (∀ b ∈ (o z).queries es {v}, u b = u' b) →
          (o z).run u es v = (o z).run u' es v) := by
  intro ρ
  let d := Fintype.card Fˣ - 1
  have hρ : ρ ∈ Set.Ioc (0:ℝ) 1 := density_bounds _ hp.1.le hb.1.le
  have hl : 1-ρ ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hρ.2,sub_le_self _ hρ.1.le⟩
  have hq : 1-p ∈ Set.Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_le_self _ hp.1.le⟩
  have hnp := trial_pos (p := p) ⟨hp.1.le,hp.2.le⟩
  obtain ⟨s₀,hs₀,D₀,h₀⟩ := unreserved_matching F I (1-p) ρ ξ hq hρ hξ
  obtain ⟨s₁,hs₁,D₁,Q,hQ,h₁⟩ := reserved_matching F I p β ρ ξ ⟨hp.1,hp.2.le⟩ hb hρ hξ
  refine ⟨s₀,s₁,hs₀,hs₁,max (max D₀ D₁) (ρ*(1-p)^d)⁻¹,Q,hQ,?_⟩
  intro K _ _ hk
  obtain ⟨hD,hk⟩ := max_le_iff.mp hk
  obtain ⟨W,W₀,hsub,hne,hne',hw,hw₀,he,he₀⟩ := targets K d ρ p hρ ⟨hp.1.le,hp.2⟩ hk
  refine ⟨W,W₀,hsub,hne,hne',hw,hw₀,?_⟩
  intro U _ _ T t ht hn ht'
  have hfalse : trial (1-ρ) false = ρ := by simp [trial]
  have htrue : trial (1-ρ) true = Fintype.card Iˣ*ρ*p*β := density_balance _ hp.1.le hb.1.le
  exact ⟨h₀ K U T W₀ (fun _ => trial p) (fun _ => trial_sum _) t ht (trial (1-ρ))
    (trial_sum _) (fun _ => hnp) (trial_pos hl) (fun _ => rfl) hfalse he₀ (max_le_iff.mp hD).1,
    h₁ K U T W (fun _ => trial p) (fun _ => trial_sum _) t ht (trial (1-ρ)) (trial_sum _)
      (fun _ => hnp) hn (trial_pos hl) (fun _ => rfl) ht' he htrue (max_le_iff.mp hD).2⟩

end
end AsymmetricCovering.Geometry.Tower
