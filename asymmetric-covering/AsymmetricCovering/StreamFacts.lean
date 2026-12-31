module
public import AsymmetricCovering.StreamModel
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Cells
open scoped Classical
noncomputable section
variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [DecidableEq I] [Fintype I]
  [Fintype Iˣ] [Fintype Fˣ] [Fintype U] [Fintype K] [Fintype Ω]

theorem facts_of_means [Nonempty U] (T : Tower F I K)
    (W W₀ : Finset K) (hw : W.Nonempty) (hw₀ : W₀.Nonempty)
    (s₀ s₁ : ℕ) (p ρ ξ Q : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hl : 1-ρ ∈ Set.Icc (0:ℝ) 1)
    (q : Ω → ℝ) (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y = 1)
    (g : Ω → Exclusions F I K U) (t : I × K → Set (Fˣ × U) → ℝ)
    (ht : ∀ b, ∑ u, t b u = 1) (hn : ∀ b u, 0 ≤ t b u)
    (h : ∀ b, (∑ y, if g y = b then q y else 0) = mass t b) :
    let n := Fintype.card (Point I K U)
    let o := fun z : Draw F I K U => T.secondOffers (seed W z) U (capSize I K)
    let S := fun z : Draw F I K U => T.liveSet (seed W z) z.2.2
    let μ := world (fun _ => trial p) t (trial (1-ρ))
    (∑ z, μ z * First.missed T.frame W₀ s₀ (base z)) ≤ ξ * Fintype.card (First.Pt I K) →
    (∑ z, μ z * Board.mean univ (s₁*n) ((o z).unmatched (S z) z.2.2)) ≤ ξ*n →
    (∀ z v, Board.mean univ (s₁*n) (fun es => (((o z).queries es {v}).card : ℝ)) ≤ Q) →
    Facts T W W₀ s₀ s₁ p ρ ξ Q q g := by
  intro n o S μ h₀ h₁ hQ
  let n₀ := s₀ * Fintype.card (First.Pt I K)
  let n₁ := s₁ * n
  let M := fun _ : Space I K => trial p
  let L := trial (1-ρ)
  have hM : ∀ b, ∑ u, M b u = 1 := fun _ => trial_sum p
  have hnM : ∀ b u, 0 ≤ M b u := fun _ => trial_pos hp
  have hL : ∑ u, L u = 1 := trial_sum _
  have hnL : ∀ u, 0 ≤ L u := trial_pos hl
  let : Nonempty W := hw.to_subtype
  let : Nonempty W₀ := hw₀.to_subtype
  let : Nonempty (E₀ I W₀) := ⟨Sum.inl (Classical.arbitrary _)⟩
  let : Nonempty (E₁ I U W) := ⟨Sum.inl (Classical.arbitrary _)⟩
  refine ⟨fun _ => joint_nonneg (First.nonnegative M L hnM hnL) hq _,
    joint_sum _ _ _ _ _ _ (First.normalized M hM L hL) hs,?_,?_,?_,?_⟩
  · exact (first_draw (E₀ I W₀) (E₁ I U W) n₀ n₁ M L q g t h (fun z =>
      (First.offers T.frame W₀ (base z)).unmatched (First.live T.frame W₀ (base z))
        (fun _ => ()))).le.trans h₀
  · exact (second_draw (E₀ I W₀) (E₁ I U W) n₀ n₁ M L q g t h
      (fun z => (o z).unmatched (S z) z.2.2)).le.trans h₁
  · intro v
    exact second_bound (E₀ I W₀) (E₁ I U W) n₀ n₁ M L q g t h ht hn hM hnM hL hnL
      (fun z es => (((o z).queries es {v}).card : ℝ)) Q (fun z => hQ z v)
  · intro i j a b hne
    exact joint_mark (E₀ I W₀) (E₁ I U W) n₀ n₁ L q p hL hs i j a b hne

end
end AsymmetricCovering.Stream
