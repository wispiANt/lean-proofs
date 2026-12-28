module

public import FixedProof.RowSystems
public import FixedProof.LinearReading

@[expose] public section

open Finset Last Last.Comp
open scoped BigOperators Pointwise

namespace Nonlinear
noncomputable section

variable {n m d K L r t u : ℕ}

def rowCharge (t u : ℕ) (c : Fin n → ℝ) (f : Test n m d K ((r - 1) * L) L)
    (rep : Finset ℕ) (δ α' α C₀ a κ : ℝ) (j i : Fin r)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  let H := σ • holes n m t
  let R := σ • reps n (u + t - 1)
  let Q := freeQ m c H R
  let y := freeY m c H R (σ • rowPos n m d (repN t u rep i) K)
  let z := (f.rowCut (repN t u rep i) σ : ℝ) / √m
  let w := matchedWeight j a κ Q
  √m * (distinguishedMean δ α' α i Q w y * penalty C₀ y (z - y) -
    crossMean C₀ δ α' α i Q w y z)

set_option maxHeartbeats 800000 in
/-- Combine the signed systems with the finite linear score comparison. The
nonlinear charge remains evaluated at the recentred scores in the tilted law. -/
theorem tilted_reading_comparison {c φ : Fin n → ℝ} {S h A ε ε₀ κd β : ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (g : Mildly r n t u m φ ε₀ κd β) (h2t : 2 ≤ t)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (hmom : ∀ i < r, dmean n m t u (tilt n m t u φ)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else tilt n m t u φ H R) (fun _ => 1) ≤ ε)
    {C₀ δ α' α a κ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) (hα : α < 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
    (j : Fin r) (hsmall : ∀ H R, 4 * a * freeQ m c H R ≤ 1 / 2)
    (hSL : ∀ H R, Smo (linearSystem δ α' α (matchedWeight j a κ (freeQ m c H R))) A)
    (hSN : ∀ H R i l, Smo
      (nonlinearSystem C₀ δ α' α (matchedWeight j a κ (freeQ m c H R)) i l) A)
    {W : ℝ} (W0 : 0 ≤ W) (hwW : ∀ x, wt m φ x ≤ W)
    {q η U₄ E : ℝ}
    (q1 : |((t - 1 : ℕ) : ℝ) / m - q| ≤ η)
    (q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ η)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E) :
    let lam := 2 * (a * (r / ((r : ℝ) - 1)))
    (r : ℝ) * chainTestAvg f c (linearReading lam κ) +
      (∑ i : Fin r, dmean n m t u (tilt n m t u φ)
        (rowCharge t u c f rep δ α' α C₀ a κ j i)) ≤
      -(1 - κ) * (q * ∑ x, φ x * c x) +
        (((r : ℝ) + 1) * ((r * cst r (6 * A) + r * (6 * A)) *
          (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε))) +
        scoreComparisonError r ((1 + 4 * κ) * lam) (1 - κ)
          (tiltVariance r κd ε₀ φ) U₄ (scoreEight m c) (designationGap m A κd W φ c)
          E (tiltShiftError m (n - m) κd β η φ c) := by
  intro lam
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast U.frame.hr
  have m0 : (0 : ℝ) < m := by
    have hs := pow_le_pow_left₀ zero_le_one U.hS 2
    nlinarith only [hs, U.hSm]
  have lam0 : 0 ≤ lam := by
    have hr : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
    dsimp [lam]
    positivity
  have g1 : dmean n m t u (tilt n m t u φ) (fun _ => 1) ≤ 1 := by
    obtain ⟨ρ, _, h₁, _, law⟩ := row_ratio U.frame g (D := 0) (.inr rfl)
    rw [law (fun _ => 1)]
    simpa only [mul_one, h₁] using (le_refl (1 : ℝ))
  have app := compose_gaussian_readout U f hrep hrep2 (tilt_nonneg g) g1 hmom hε
    hC₀ hδ hα' hgap hα ha hκ hκ' j hsmall hSL hSN
  have lin := linear_reading_comparison U.frame f g h2t U.cen hrep hrep2
    (by linarith [U.A1] : 0 < A) U.cb W0 hwW lam0 hκ q1 q2 hU hE
  let linearPart (i : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
    (f.rowCut (repN t u rep i) σ : ℝ) *
       linearReading lam κ (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
         (σ • rowPos n m d (repN t u rep i) K))
  have split_row (i : Fin r) (σ : Equiv.Perm (Fin n)) :
      (let H := σ • holes n m t
       let R := σ • reps n (u + t - 1)
       let Q := freeQ m c H R
       let y := freeY m c H R (σ • rowPos n m d (repN t u rep i) K)
       let z := (f.rowCut (repN t u rep i) σ : ℝ) / √m
       let w := matchedWeight j a κ Q
       √m * (z * (scalarWeight r a y - κ * scalarWeight r (4 * a) y) +
         distinguishedMean δ α' α i Q w y * penalty C₀ y (z - y) -
         crossMean C₀ δ α' α i Q w y z)) =
      linearPart i σ + rowCharge t u c f rep δ α' α C₀ a κ j i σ := by
    dsimp [linearPart, rowCharge, lam]
    rw [scalar_reading_eq]
    have hn := (Real.sqrt_pos.2 m0).ne'
    field_simp
    ring
  simp_rw [split_row, dmean_add, sum_add_distrib] at app
  have rowSum :
      (∑ i : Fin r, dmean n m t u (tilt n m t u φ) (linearPart i)) =
        ∑ i ∈ range r, dmean n m t u (tilt n m t u φ) (linearPart i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    rw [dite_eq_left (mem_range.mp hi)]
  rw [rowSum] at app
  change |(∑ i ∈ range r, dmean n m t u (tilt n m t u φ) (linearPart i)) -
    (r : ℝ) * chainTestAvg f c (linearReading lam κ) - (1 - κ) * (q * ∑ x, φ x * c x)| ≤ _ at lin
  linarith only [app, (abs_le.mp lin).1]

end
end Nonlinear
