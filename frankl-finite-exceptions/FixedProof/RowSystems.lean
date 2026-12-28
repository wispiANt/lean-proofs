module

public import FixedProof.Compose.Test57
public import FixedProof.Compose.TiltMean
public import FixedProof.GaussianComparison
public import FixedProof.Masks
public import FixedProof.Penalty
public import FixedProof.Systems
public import FixedProof.SystemSums

@[expose] public section

/-! Compose57, step 18: apply the finite Theorem 57′ to all r+1 systems.
The statement keeps the analytic Smo bounds explicit, so it can be checked
separately from the derivation of the weighted spatial derivative bounds. -/

open Finset Last Last.Comp
open scoped BigOperators Pointwise

namespace Nonlinear
noncomputable section

variable {n m d K L r t u : ℕ}

def rowBar (c : Fin n → ℝ) (f : Test n m d K ((r - 1) * L) L)
    (rep : Finset ℕ)
    (F : Finset (Fin n) → Finset (Fin n) → Fin r → ℝ → (Fin r → ℝ) → ℝ)
    (i : Fin r) (σ : Equiv.Perm (Fin n)) : ℝ :=
  let H := σ • holes n m t
  let R := σ • reps n (u + t - 1)
  let Q := freeQ m c H R
  let y := freeY m c H R (σ • rowPos n m d (repN t u rep i) K)
  let z := (f.rowCut (repN t u rep i) σ : ℝ) / √m
  √m * Last.Comp.barP i Q (F H R i z) y

private theorem dmean_sum {ι : Type*} (s : Finset ι)
    (g : Finset (Fin n) → Finset (Fin n) → ℝ) (F : ι → Equiv.Perm (Fin n) → ℝ) :
    dmean n m t u g (fun σ => ∑ i ∈ s, F i σ) =
      ∑ i ∈ s, dmean n m t u g (F i) := by
  unfold dmean
  simp only [mul_sum, avg_sum]

set_option maxHeartbeats 500000 in
theorem compose_systems {c : Fin n → ℝ} {S h A ε : ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R)
    (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    (hmom : ∀ i < r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε)
    {C₀ δ α' α : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) (hα : α < 1)
    (W : Finset (Fin n) → Finset (Fin n) → (Fin r → ℝ) → ℝ)
    (hW : ∀ H R x, 0 ≤ W H R x)
    (hSL : ∀ H R, Smo (linearSystem δ α' α (W H R)) A)
    (hSN : ∀ H R i j, Smo (nonlinearSystem C₀ δ α' α (W H R) i j) A) :
    let Ls := fun H R (_ : Fin r) => linearSystem δ α' α (W H R)
    let Ns := fun i H R j => nonlinearSystem C₀ δ α' α (W H R) i j
    ∑ i : Fin r, dmean n m t u g (fun σ =>
      rowBar (t := t) (u := u) c f rep Ls i σ + ∑ l : Fin r, rowBar (t := t) (u := u) c f rep (Ns l) i σ) ≤
      ((r : ℝ) + 1) * ((r * cst r (6 * A) + r * (6 * A)) *
        (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) := by
  intro Ls Ns
  let E := (r * cst r (6 * A) + r * (6 * A)) *
    (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)
  have hL : (∑ i : Fin r, dmean n m t u g (rowBar (t := t) (u := u) c f rep Ls i)) ≤ E :=
    theorem57_test U f hrep hrep2 g0 g1 hmom hε (fun H R _ => hSL H R)
      (fun H R x _ z hz => linear_sum hδ hα' hgap hα (hW H R) x z hz)
  have hN (l : Fin r) : (∑ i : Fin r, dmean n m t u g (rowBar (t := t) (u := u) c f rep (Ns l) i)) ≤ E :=
    theorem57_test U f hrep hrep2 g0 g1 hmom hε (fun H R i => hSN H R l i)
      (fun H R x hx z hz => nonlinear_sum (by have := U.frame.hr; omega)
        hC₀ (hW H R) l x z hx hz)
  simp_rw [dmean_add, dmean_sum]
  rw [sum_add_distrib, sum_comm (s := (univ : Finset (Fin r)))]
  have h := sum_le_sum (s := (univ : Finset (Fin r))) (fun l _ => hN l)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h
  exact (add_le_add hL h).trans_eq (by change E + r * E = (r + 1) * E; ring)

/-- Identify the expression that enters the family estimate. The two fills
are definitionally the same, so no coordinate approximation takes place
in this step. -/
theorem row_reading_identity {c : Fin n → ℝ} (f : Test n m d K ((r - 1) * L) L)
    (rep : Finset ℕ) (i j : Fin r) (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r)
    {δ α' α C₀ a κ : ℝ} (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
    (hsmall : 4 * a * freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1)) ≤ 1 / 2) :
    let W := fun H R => matchedWeight j a κ (freeQ m c H R)
    let Q := freeQ m c (σ • holes n m t) (σ • reps n (u + t - 1))
    let y := freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
      (σ • rowPos n m d (repN t u rep i) K)
    let z := (f.rowCut (repN t u rep i) σ : ℝ) / √m
    let w := matchedWeight j a κ Q
    rowBar (t := t) (u := u) c f rep (fun H R _ => linearSystem δ α' α (W H R)) i σ +
      (∑ l, rowBar (t := t) (u := u) c f rep
        (fun H R k => nonlinearSystem C₀ δ α' α (W H R) l k) i σ) =
      √m * (z * (scalarWeight r a y - κ * scalarWeight r (4 * a) y) +
        distinguishedMean δ α' α i Q w y * penalty C₀ y (z - y) -
        crossMean C₀ δ α' α i Q w y z) := by
  intro W Q y z w
  have Q0 : 0 ≤ Q := by unfold Q freeQ; positivity
  have h := reading_identity (α' := α') (α := α) hr hδ hC₀ i j ha hκ hκ' Q0 hsmall y z
  have eq := congrArg (fun v : ℝ => √(m : ℝ) * v) h
  simp only [mul_add, mul_sum] at eq
  exact eq

set_option maxHeartbeats 700000 in
theorem compose_gaussian_readout {c : Fin n → ℝ} {S h A ε : ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R)
    (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    (hmom : ∀ i < r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε)
    {C₀ δ α' α a κ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) (hα : α < 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
    (j : Fin r) (hsmall : ∀ H R, 4 * a * freeQ m c H R ≤ 1 / 2)
    (hSL : ∀ H R, Smo (linearSystem δ α' α (matchedWeight j a κ (freeQ m c H R))) A)
    (hSN : ∀ H R i l, Smo
      (nonlinearSystem C₀ δ α' α (matchedWeight j a κ (freeQ m c H R)) i l) A) :
    ∑ i : Fin r, dmean n m t u g (fun σ =>
      let H := σ • holes n m t
      let R := σ • reps n (u + t - 1)
      let Q := freeQ m c H R
      let y := freeY m c H R (σ • rowPos n m d (repN t u rep i) K)
      let z := (f.rowCut (repN t u rep i) σ : ℝ) / √m
      let w := matchedWeight j a κ Q
      √m * (z * (scalarWeight r a y - κ * scalarWeight r (4 * a) y) +
        distinguishedMean δ α' α i Q w y * penalty C₀ y (z - y) -
        crossMean C₀ δ α' α i Q w y z)) ≤
      ((r : ℝ) + 1) * ((r * cst r (6 * A) + r * (6 * A)) *
        (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) := by
  let W := fun H R => matchedWeight j a κ (freeQ m c H R)
  have hr : 2 ≤ r := by have := U.frame.hr; omega
  have hW (H R : Finset (Fin n)) (x : Fin r → ℝ) : 0 ≤ W H R x := by
    have Q0 : 0 ≤ freeQ m c H R := by unfold freeQ; positivity
    exact matchedWeight_nonneg hr j ha hκ' Q0 (hsmall H R) x
  have res := compose_systems U f hrep hrep2 g0 g1 hmom hε hC₀ hδ hα' hgap hα W hW hSL hSN
  dsimp only at res
  refine le_trans (le_of_eq ?_) res
  apply sum_congr rfl
  intro i _
  unfold dmean
  apply avg_congr
  intro σ _
  congr 1
  exact (row_reading_identity (t := t) (u := u) (C₀ := C₀) (α' := α') (α := α) f rep i j σ hr hδ hC₀ ha hκ hκ'
    (hsmall _ _)).symm

end
end Nonlinear
