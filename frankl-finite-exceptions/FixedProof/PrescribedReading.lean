module

public import FixedProof.PrescribedLinearReading
public import FixedProof.TiltedReading

@[expose] public section

open Finset Last Last.Comp
open scoped Pointwise

namespace Nonlinear

variable {r n m d K L t u : ℕ}

set_option maxHeartbeats 750000 in
/-- The nonlinear systems under a prescribed label, retaining the sum of
the true score shifts required by the rounding comparison. -/
theorem prescribed_reading {c : Fin n → ℝ} {S h A ε : ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (ht : 2 ≤ t) (p : Signs.Prescription) {G : Finset (Fin n)}
    (hG : G ⊆ p.side n m) (hnG : G.Nonempty)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (moment : (5 * (r : ℝ)) * avg n m (fun σ => (f.cut σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (exc : dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else 1)
      (fun _ => 1) ≤ ε)
    {C₀ δ α' α a κ : ℝ} (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) (hα : α < 1) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
    (j : Fin r) (hsmall : ∀ H R, 4 * a * freeQ m c H R ≤ 1 / 2)
    (hSL : ∀ H R, Smo (linearSystem δ α' α (matchedWeight j a κ (freeQ m c H R))) A)
    (hSN : ∀ H R i l, Smo
      (nonlinearSystem C₀ δ α' α (matchedWeight j a κ (freeQ m c H R)) i l) A)
    {V U₄ J₄ J₈ E : ℝ}
    (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ V)
    (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ V)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄)
    (hJ₄ : avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 4) ≤ J₄)
    (hJ₈ : avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 8) ≤ J₈)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E) :
    let lam := 2 * (a * (r / ((r : ℝ) - 1)))
    let C := (1 + 4 * κ) * lam
    let W := 16 * Signs.fourthEnvelope A V / (m : ℝ) ^ 2
    let g := Signs.pin p m G
    (r : ℝ) * chainTestAvg f c (linearReading lam κ) +
      (1 - κ) * (∑ i ∈ range r, dmean n m t u g
        (fun σ => lin c (σ • rowPos n m d (repN t u rep i) K))) +
      (∑ i : Fin r, dmean n m t u g (rowCharge t u c f rep δ α' α C₀ a κ j i)) ≤
      (((r : ℝ) + 1) * ((r * cst r (6 * A) + r * (6 * A)) *
        (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * (Signs.pinCap p n m t u * ε)))) +
      r * (√(5 * (r : ℝ) * √U₄) * √(C ^ 2 * (2 * W + 8 * (√(5 * (r : ℝ) * J₄) * √W))) +
        √(5 * (r : ℝ) / G.card) * √(2 * (1 - κ) ^ 2 * E + 2 * C ^ 2 * (√U₄ * √J₈))) := by
  intro lam C W g
  classical
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast U.frame.hr
  have hm : 0 < m := by have := U.frame.hm; omega
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hlam : 0 ≤ lam := by
    have : 0 ≤ (r : ℝ) - 1 := by linarith
    dsimp [lam]
    positivity
  let s := Signs.frameOf U.frame
  obtain ⟨g0, g1⟩ := Signs.pin_probability p s ht hG hnG
  let q := fun σ : Equiv.Perm (Fin n) => if f.NoPartition r rep
    (σ • holes n m t) (σ • reps n (u + t - 1)) then (0 : ℝ) else 1
  have eq : dmean n m t u (fun H R => if f.NoPartition r rep H R then 0 else g H R)
      (fun _ => 1) = dmean n m t u g q := by
    unfold dmean
    apply avg_congr
    intro σ _
    dsimp only [q]
    split <;> simp
  have hε := Signs.designation_event p s ht hnG q (fun σ _ => by dsimp only [q]; split <;> norm_num)
    (show avg n m q ≤ ε by simpa only [q, dmean, mul_one] using exc)
  have rowmoment (i : ℕ) (_ : i < r) : dmean n m t u g
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16 := by
    have hd : repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := by
      rw [repN_cases]
      split <;> simp
    obtain ⟨T, ch, ro, _⟩ := cutoff_score_observable U.frame f (repN t u rep i)
    have a := Signs.prescribed_row_moment p s ht hd hG hnG
      (fun X => T X ^ 16) (fun _ => by positivity)
      (show avg n m (fun σ => T (chainSets n m d K L r σ) ^ 16) ≤ _ by
        simp only [ch]; exact le_rfl)
    have ro' (σ : Equiv.Perm (Fin n)) :
        T (Signs.rowSets n m d K L r (repN t u rep i) σ) = f.rowCut (repN t u rep i) σ := ro σ
    exact (by simpa only [g, ch, ro', signs_dmean_eq] using a : _ ≤ _).trans moment
  have app := compose_gaussian_readout U f hrep hrep2 g0 g1.le rowmoment (eq.trans_le hε)
    hC₀ hδ hα' hgap hα ha hκ hκ' j hsmall hSL hSN
  let Lp (i : ℕ) (σ : Equiv.Perm (Fin n)) :=
    (f.rowCut (repN t u rep i) σ : ℝ) * linearReading lam κ
      (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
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
      Lp i σ + rowCharge t u c f rep δ α' α C₀ a κ j i σ := by
    dsimp [Lp, rowCharge, lam]
    rw [scalar_reading_eq]
    field_simp [P0.ne']
    ring
  simp_rw [split_row, dmean_add, sum_add_distrib] at app
  have rowSum : (∑ i : Fin r, dmean n m t u g (Lp i)) =
      ∑ i ∈ range r, dmean n m t u g (Lp i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    rw [dite_eq_left (mem_range.mp hi)]
  rw [rowSum] at app
  have lin := sum_le_sum (s := range r) (fun i _ => by
    have hd : repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := by
      rw [repN_cases]
      split <;> simp
    have b := prescribed_linear_reading U.frame f ht p hG hnG hd U.cen
      (by linarith [U.A1] : 0 ≤ A) U.cb hlam hκ Vi Vo hU hJ₄ hJ₈ hE
    exact (abs_le.mp b).1)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at lin
  change _ ≤ _ at app
  linarith only [app, lin]

end Nonlinear
