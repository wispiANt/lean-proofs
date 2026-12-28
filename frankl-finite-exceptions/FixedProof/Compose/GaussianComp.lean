module

public import FixedProof.Compose.LinearComp
public import FixedProof.Compose.ScoreComparison
public import FixedProof.Compose.GaussianUniformBound
public import FixedProof.Compose.Test57
public import FixedProof.Compose.TiltMean

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last
open Last.Comp

theorem freeQ_le_norm {n m : ℕ} (c : Fin n → ℝ) (H R : Finset (Fin n)) :
    freeQ m c H R ≤ normSq c / m := by
  unfold freeQ
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have bound (X Y : Finset (Fin n)) :
      ∑ x ∈ X \ Y, (c x - mu c (X \ Y)) ^ 2 ≤ ∑ x ∈ X, c x ^ 2 :=
    (sq_center _ c).2.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _)
  unfold normSq
  rw [← sum_add_sum_compl (inside n m) (fun x => c x ^ 2)]
  exact add_le_add (bound (inside n m) H) (bound (inside n m)ᶜ R)

noncomputable def rowScoreMean {n m d K L r t u : ℕ} (c : Fin n → ℝ)
    (f : Test n m d K ((r - 1) * L) L) (rep : Finset ℕ)
    (g : Finset (Fin n) → Finset (Fin n) → ℝ) (p : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range r, dmean n m t u g (fun σ =>
    (f.rowCut (repN t u rep i) σ : ℝ) *
      p (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
        (σ • rowPos n m d (repN t u rep i) K)))

set_option maxHeartbeats 1000000 in
/-- Apply the composition theorem to the normalized Gaussian weight at each designation. -/
theorem gaussian_comp {r : ℕ} {A lo hi : ℝ} (hl : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, lo ≤ a → a ≤ hi → ∀ {n m d K L t u : ℕ} {c : Fin n → ℝ} {S h ε : ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {g : Finset (Fin n) → Finset (Fin n) → ℝ} (g0 : ∀ H R, 0 ≤ g H R)
    (g1 : dmean n m t u g (fun _ => 1) ≤ 1)
    (hmom : ∀ i < r, dmean n m t u g
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else g H R) (fun _ => 1) ≤ ε),
    rowScoreMean (r := r) (t := t) (u := u) c f rep g (scalarGaussian r a) ≤
      C * ((r * cst r (6 * A) + r * (6 * A)) *
        (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) := by
  obtain ⟨B, B0, hwB⟩ := gw_wt_uniform (ι := Fin r) (u := hi) hl
  refine ⟨1 + Real.exp (hi * A) * B, by positivity, ?_⟩
  intro a hal hah n m d K L t u c S h ε U f rep hrep hrep2 g g0 g1 hmom hε
  have ha := hl.trans_le hal
  have hB := hwB a hal hah
  have A0 : 0 ≤ A := by linarith [U.A1]
  have hr := U.frame.hr
  have hr' : 2 ≤ r := by omega
  let j : Fin r := ⟨0, by omega⟩
  have m0 : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by have := U.frame.hm; have := U.frame.ht; omega)
  let Q := freeQ m c
  have Q0 (H R) : 0 ≤ Q H R := by unfold Q freeQ; positivity
  have QA (H R) : Q H R ≤ A := by
    refine (freeQ_le_norm c H R).trans ((div_le_iff₀ m0).mpr ?_)
    exact U.cq.trans (mul_le_mul_of_nonneg_left U.hSm (by linarith [U.A1]))
  have lower (H R) : Real.exp (-hi * A) ≤ kap j a (Q H R) := by
    calc
      _ ≤ Real.exp (-a * (Q H R)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul hah (QA H R) (Q0 H R) (ha.le.trans hah)
      _ ≤ _ := exp_le_kap j ha.le (Q0 H R)
  have kpos (H R) : 0 < kap j a (Q H R) := (Real.exp_pos _).trans_le (lower H R)
  let W := fun H R (x : Fin r → ℝ) => (kap j a (Q H R))⁻¹ * gw a x
  have w0 (H R x) : 0 ≤ W H R x :=
    mul_nonneg (inv_nonneg.mpr (kpos H R).le) (Real.exp_pos _).le
  have hw (H R) : Wt 3 (W H R) (Real.exp (hi * A) * B) := by
    refine (hB.smul ((kap j a (Q H R))⁻¹)).mono ?_
    rw [abs_of_nonneg (inv_nonneg.mpr (kpos H R).le)]
    have k := (inv_le_inv₀ (kpos H R) (Real.exp_pos (-hi * A))).mpr (lower H R)
    rw [← Real.exp_neg, neg_mul, neg_neg] at k
    exact mul_le_mul_of_nonneg_right k B0
  have mean (H R) (i : Fin r) (y : ℝ) : barP i (Q H R) (W H R) y = scalarGaussian r a y := by
    change barP i (Q H R) (fun x => (kap j a (Q H R))⁻¹ * gw a x) y = _
    simpa only [one_div, one_mul, scalarGaussian] using
      barP_linear_gaussian hr' (Q0 H R) i j (kpos H R) 1 1 y
  have res := linear_comp U f hrep hrep2 g0 g1 hmom hε W w0 hw
  change (∑ i : Fin r, dmean n m t u g (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) *
    barP i (Q (σ • holes n m t) (σ • reps n (u + t - 1)))
      (W (σ • holes n m t) (σ • reps n (u + t - 1)))
      (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
        (σ • rowPos n m d (repN t u rep i) K)))) ≤ _ at res
  simp_rw [mean] at res
  unfold rowScoreMean
  rw [← Fin.sum_univ_eq_sum_range]
  exact res

end Last
