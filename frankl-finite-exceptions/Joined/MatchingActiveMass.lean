module

public import Joined.CanonicalMatching
public import Joined.MatchingAverageNoise
public import Joined.MatchingCoefficientEnergy
public import Joined.MatchingSliceMoment

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The normalized phase weight of one pair of coefficients. -/
noncomputable def matchingPairWeight {n : ℕ} (c : Fin n → ℝ) (S : ℝ)
    (x y : Fin n) : ℝ :=
  let d := c x-c y
  (d-(round d : ℤ))^2/S^2

/-- The weight of pairs straddling the sampled row in a uniformly
relabelled maximum-size matching. -/
noncomputable def matchingActiveMass {n : ℕ} (c : Fin n → ℝ) (S : ℝ)
    (π : Equiv.Perm (Fin n)) (X : Row n) : ℝ :=
  ∑ i : Fin (n/2),
    let x := π (consecutiveMatchingEmbedding n (i,false))
    let y := π (consecutiveMatchingEmbedding n (i,true))
    if (x ∈ X ∧ y ∉ X) ∨ (x ∉ X ∧ y ∈ X) then matchingPairWeight c S x y else 0

/-- The active mass on the actual finite matching and slice has a
bounded second moment under the coefficient energy bound. -/
theorem matching_active_mass_second {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (c : Fin n → ℝ) (S r C D : ℝ) (hS : 1 ≤ S) (hr : 0 < r) (hD : 0 ≤ D)
    (hSparse : (k : ℝ)/n ≤ D/r) (hEnergy : (∑ x, (c x)^2) ≤ C*r*S^2) :
    (𝔼 π : Equiv.Perm (Fin n), 𝔼 X ∈ slice n k, (matchingActiveMass c S π X)^2) ≤
      (2*D)*(2*C)+(4*D^2)*(2*C)^2 := by
  apply (expect_le_expect ?_).trans_eq (expect_const univ_nonempty _)
  intro π _
  let e := (consecutiveMatchingEmbedding n).trans π.toEmbedding
  let q (i : Fin (n/2)) := matchingPairWeight c S (e (i,false)) (e (i,true))
  have hQ := matching_phase_weights_of_coefficients e c S hS
  have hMatch (i j : Fin (n/2)) (hij : i ≠ j) :
      Disjoint ({e (i,false),e (i,true)} : Row n) {e (j,false),e (j,true)} := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    simp only [mem_insert,mem_singleton] at hx hy
    have H (u v : Bool) : e (i,u) ≠ e (j,v) :=
      fun h => hij (congrArg Prod.fst (e.injective h))
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact H false false (hx.symm.trans hy)
    · exact H false true (hx.symm.trans hy)
    · exact H true false (hx.symm.trans hy)
    · exact H true true (hx.symm.trans hy)
  have hPos : 0 < S^2 := sq_pos_of_pos (by linarith)
  have h' : 2*(∑ x, (c x)^2)/S^2 ≤ (2*C)*r := by
    apply (div_le_iff₀ hPos).mpr
    linarith only [show 2*(∑ x, (c x)^2) ≤ 2*(C*r*S^2) from by gcongr]
  exact matching_slice_phase_second_moment hk hn (fun i => e (i,false))
    (fun i => e (i,true)) hMatch q r (2*C) D hr hD hSparse hQ.1 (hQ.2.trans h')

/-- Averaging over the matching and the row detects all pairwise
coefficient distances at the sparse sampling rate. -/
theorem matching_active_mass_mean_lower {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hSparse : (k : ℝ)/n ≤ 1/2) (c : Fin n → ℝ) (S : ℝ) :
    ((k : ℝ)/n)*((n/2 : ℕ) : ℝ)*(𝔼 p : DistinctLabelPair n, matchingPairWeight c S p.val.1 p.val.2) ≤
      𝔼 π : Equiv.Perm (Fin n), 𝔼 X ∈ slice n k, matchingActiveMass c S π X := by
  simpa only [Fintype.card_fin,matchingActiveMass] using
    matching_random_active_mean_lower hk hn hSparse (consecutiveMatchingEmbedding n)
      (matchingPairWeight c S) (fun _ _ => by unfold matchingPairWeight; positivity)

end WindowRanks
