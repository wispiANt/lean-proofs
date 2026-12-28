module

public import Joined.G4Half.Compare
public import Joined.G4Half.SetScore
public import Joined.G4Half.SuperAlg
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The near-half supersolution on the space of `r` independent rows. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The space of rows. -/
abbrev Rows (ι : Type*) (E : Type*) := PiLp 2 (fun _ : ι ↦ E)

/-- One row equal to `v`, the others zero. -/
noncomputable abbrev sg (k : ι) (v : E) : Rows ι E := PiLp.single 2 k v

/-- Rows with sum zero made from independent rows. -/
noncomputable def rot (α : ℝ) (z : Rows ι E) (i : ι) : E := ∑ k, (α * cen k i) • z k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sum_rot [Nonempty ι] (α : ℝ) (z : Rows ι E) : ∑ i, rot α z i = 0 := by
  unfold rot
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, sum_cen, mul_zero, zero_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_rot (α : ℝ) (i : ι) : Continuous fun z : Rows ι E ↦ rot α z i := by
  unfold rot; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rot_line (α : ℝ) (z : Rows ι E) (k : ι) (v : E) (t : ℝ) (i : ι) :
    rot α (z + t • sg k v) i = rot α z i + t • ((α * cen k i) • v) := by
  unfold rot
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp only [PiLp.single_apply, ite_true]; rw [smul_comm]
  · intro j _ hj
    simp [hj]
  · simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rot_zero (α : ℝ) (i : ι) : rot α (0 : Rows ι E) i = 0 := by simp [rot]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rot_smul (α c : ℝ) (z : Rows ι E) (i : ι) : rot α (c • z) i = c • rot α z i := by
  unfold rot
  simp only [PiLp.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _

/-- The supersolution. -/
noncomputable def Psi (f : E → ℝ) (α θ κ L η : ℝ) (s : ℝ) (z : Rows ι E) : ℝ :=
  rexp (θ * log (η - ∑ i, V f (1 - s) (rot α z i)) +
    κ * rexp (-(3 * L) * s) * ∑ i, V f (1 - s) (rot α z i) ^ 2 + -L * s)

/-- Rearrangement of the sum over directions. -/
lemma dir_sum {J : Type*} [Fintype J] {α : ℝ} (hα : ∀ i : ι, ∑ k : ι, (α * cen k i) ^ 2 = 1)
    (w : ι → J → ℝ) : ∑ k : ι, ∑ j, ∑ i, (α * cen k i) ^ 2 * w i j = ∑ i, ∑ j, w i j := by
  calc _ = ∑ k : ι, ∑ i, (α * cen k i) ^ 2 * ∑ j, w i j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul, hα, one_mul]

set_option maxHeartbeats 800000 in
lemma psi_super (hcard : 2 ≤ Fintype.card ι) {f : E → ℝ} (hf : Measurable f)
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) {α θ κ L η s : ℝ} (hs1 : s < 1)
    (hp : ∀ x, 0 < heat f (1 - s) x) (hp1 : ∀ x, heat f (1 - s) x < 1)
    (hα : α ^ 2 * (1 - 1 / (Fintype.card ι : ℝ)) = 1) (hL : 0 ≤ L) (hsL : 1 / (1 - s) ≤ L)
    (hsum : ∀ z : Rows ι E, ∑ i, V f (1 - s) (rot α z i) ≤ 0) (hη : 0 < η)
    (hθ0 : 0 < θ) (hθa : θ ≤ κ * rexp (-(3 * L) * s)) (hθ4 : θ ≤ 1 / 4)
    (ha4 : κ * rexp (-(3 * L) * s) ≤ 1 / (4 * (Fintype.card ι : ℝ))) (z : Rows ι E) :
    Super (Pi.orthonormalBasis fun _ : ι ↦ stdOrthonormalBasis ℝ E) (Psi f α θ κ L η) s z := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have ht : 0 < 1 - s := by linarith
  let b := stdOrthonormalBasis ℝ E
  set a := κ * rexp (-(3 * L) * s) with ha
  set u : ι → ℝ := fun i ↦ V f (1 - s) (rot α z i) with hu
  set g : ι → Fin (finrank ℝ E) → ℝ := fun i j ↦ G f (1 - s) (rot α z i) (b j) with hg
  set w : ι → Fin (finrank ℝ E) → ℝ := fun i j ↦ V2 f (1 - s) (rot α z i) (b j) with hw
  have hh : 0 < η - ∑ i, u i := by have := hsum z; simp only [hu]; linarith
  have hcs : ∀ i, ∑ k : ι, (α * cen k i) ^ 2 = 1 := by
    intro i; simp only [mul_pow, ← Finset.mul_sum, sum_cen_sq]; exact hα
  set P := Psi f α θ κ L η s z with hP
  have hP0 : 0 < P := exp_pos _
  -- time
  have ht' : HasDerivAt (fun s ↦ Psi f α θ κ L η s z)
      (P * (θ * (-∑ i, -((∑ j, w i j - u i * ∑ j, g i j ^ 2) / 2)) / (η - ∑ i, u i) +
        (κ * (rexp (-(3 * L) * s) * -(3 * L)) * ∑ i, u i ^ 2 +
          a * ∑ i, 2 * (u i * -((∑ j, w i j - u i * ∑ j, g i j ^ 2) / 2))) + -L)) s := by
    have hui : ∀ i, HasDerivAt (fun s ↦ V f (1 - s) (rot α z i))
        (-((∑ j, w i j - u i * ∑ j, g i j ^ 2) / 2)) s := fun i ↦
      (hasDerivAt_V_time hf h0 h1 b ht (hp _) (hp1 _)).comp_const_sub 1 s
    have e1 : HasDerivAt (fun s ↦ ∑ i, V f (1 - s) (rot α z i))
        (∑ i, -((∑ j, w i j - u i * ∑ j, g i j ^ 2) / 2)) s := HasDerivAt.fun_sum fun i _ ↦ hui i
    have e2 : HasDerivAt (fun s ↦ ∑ i, V f (1 - s) (rot α z i) ^ 2)
        (∑ i, 2 * (u i * -((∑ j, w i j - u i * ∑ j, g i j ^ 2) / 2))) s :=
      HasDerivAt.fun_sum fun i _ ↦ ((hui i).pow 2).congr_deriv (by simp [hu]; ring)
    have e3 : HasDerivAt (fun s : ℝ ↦ κ * rexp (-(3 * L) * s))
        (κ * (rexp (-(3 * L) * s) * -(3 * L))) s := by
      simpa using (((hasDerivAt_id s).const_mul (-(3 * L))).exp).const_mul κ
    have e4 : HasDerivAt (fun s : ℝ ↦ -L * s) (-L) s := by
      simpa using (hasDerivAt_id s).const_mul (-L)
    have e5 := ((((e1.const_sub η).log hh.ne').const_mul θ).add (e3.mul e2)).add e4
    refine e5.exp.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [show rexp (θ * log (η - ∑ i, V f (1 - s) (rot α z i)) +
      κ * rexp (-(3 * L) * s) * ∑ i, V f (1 - s) (rot α z i) ^ 2 + -L * s) = P from rfl]
    congr 1
    ring
  -- lines
  let up : (Σ _ : ι, Fin (finrank ℝ E)) → ι → ℝ → ℝ := fun e i t ↦
    V f (1 - s) (rot α z i + t • ((α * cen e.1 i) • b e.2))
  let pp : (Σ _ : ι, Fin (finrank ℝ E)) → ι → ℝ → ℝ := fun e i t ↦
    G f (1 - s) (rot α z i + t • ((α * cen e.1 i) • b e.2)) ((α * cen e.1 i) • b e.2)
  have hup : ∀ e i t, HasDerivAt (up e i) (pp e i t) t := fun e i t ↦
    hasDerivAt_V hf h0 h1 ht hp hp1 _ _ t
  have hpp : ∀ e i, HasDerivAt (pp e i) ((α * cen e.1 i) ^ 2 * w i e.2) 0 := fun e i ↦
    (hasDerivAt_G hf h0 h1 ht hp hp1 _ _).congr_deriv (V2_smul _ _ _ _)
  have hbase : ∀ e (t : ℝ), z + t • (Pi.orthonormalBasis fun _ : ι ↦ b) e =
      z + t • sg e.1 (b e.2) := by
    intro e t; rw [Pi.orthonormalBasis_apply]
  have hup0 : ∀ e i, up e i 0 = u i := fun e i ↦ by simp [up, hu]
  have hpp0 : ∀ e i, pp e i 0 = α * cen e.1 i * g i e.2 := fun e i ↦ by
    simp [pp, hg, G_smul]
  have hline : ∀ e (t : ℝ), Psi f α θ κ L η s (z + t • (Pi.orthonormalBasis fun _ : ι ↦ b) e) =
      rexp (θ * log (η - ∑ i, up e i t) + a * ∑ i, up e i t ^ 2 + -L * s) := by
    intro e t
    rw [hbase]
    simp only [Psi, rot_line, up, ha]
  have hhl : ∀ e (t : ℝ), 0 < η - ∑ i, up e i t := by
    intro e t
    have := hsum (z + t • sg e.1 (b e.2))
    simp only [rot_line] at this
    simp only [up]; linarith
  refine ⟨_, fun e t ↦ rexp (θ * log (η - ∑ i, up e i t) + a * ∑ i, up e i t ^ 2 + -L * s) *
      (θ * (-∑ i, pp e i t) / (η - ∑ i, up e i t) + 2 * a * ∑ i, up e i t * pp e i t),
    fun e ↦ P * (θ * (-∑ i, (α * cen e.1 i) ^ 2 * w i e.2) / (η - ∑ i, u i) -
          θ * (∑ i, α * cen e.1 i * g i e.2) ^ 2 / (η - ∑ i, u i) ^ 2 +
          2 * a * ∑ i, ((α * cen e.1 i * g i e.2) ^ 2 + u i * ((α * cen e.1 i) ^ 2 * w i e.2)) +
          (θ * (-∑ i, α * cen e.1 i * g i e.2) / (η - ∑ i, u i) +
            2 * a * ∑ i, u i * (α * cen e.1 i * g i e.2)) ^ 2), ht', fun e t ↦ ?_, fun e ↦ ?_, ?_⟩
  · have h2 := line_deriv (θ := θ) (a := a) (β := -L * s) (fun i ↦ hup e i t) (hhl e t)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hline e t)
  · have h2 := line_deriv2 (θ := θ) (a := a) (β := -L * s) (fun i ↦ hup e i 0) (hpp e) (hhl e 0)
    simp only [hup0, hpp0] at h2
    exact h2
  · have hsumP : ∀ (x : ℝ) (F : (Σ _ : ι, Fin (finrank ℝ E)) → ℝ),
        P * x + (∑ e, P * F e) / 2 = P * (x + (∑ e, F e) / 2) := by
      intro x F; rw [← Finset.mul_sum]; ring
    beta_reduce
    rw [hsumP]
    refine mul_nonpos_of_nonneg_of_nonpos hP0.le ?_
    have key := super_algebra (u := u) (g := g) hcard hα (hsum z) hη
      (fun i ↦ (sum_G_sq_le hf h0 h1 ht (hp _) (hp1 _) b).trans hsL) hL hθ0 hθa hθ4 ha4
    refine le_trans (le_of_eq ?_) key
    rw [Fintype.sum_sigma]
    have d1 := dir_sum hcs w
    have d2 : ∑ k : ι, ∑ j, ∑ i, u i * ((α * cen k i) ^ 2 * w i j) = ∑ i, u i * ∑ j, w i j := by
      have := dir_sum hcs (fun i j ↦ u i * w i j)
      simp only [← Finset.mul_sum] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i _ ↦ by ring
    have s1 : ∑ k : ι, ∑ j, (θ * (-∑ i, (α * cen k i) ^ 2 * w i j) / (η - ∑ i, u i) -
          θ * (∑ i, α * cen k i * g i j) ^ 2 / (η - ∑ i, u i) ^ 2 +
          2 * a * ∑ i, ((α * cen k i * g i j) ^ 2 + u i * ((α * cen k i) ^ 2 * w i j)) +
          (θ * (-∑ i, α * cen k i * g i j) / (η - ∑ i, u i) +
            2 * a * ∑ i, u i * (α * cen k i * g i j)) ^ 2) =
        (-(θ / (η - ∑ i, u i)) * ∑ i, ∑ j, w i j + 2 * a * ∑ i, u i * ∑ j, w i j) +
        ∑ k : ι, ∑ j, (-(θ * (∑ i, α * cen k i * g i j) ^ 2 / (η - ∑ i, u i) ^ 2) +
          2 * a * (∑ i, (α * cen k i * g i j) ^ 2) +
          (θ * (-∑ i, α * cen k i * g i j) / (η - ∑ i, u i) +
            2 * a * ∑ i, u i * (α * cen k i * g i j)) ^ 2) := by
      rw [← d1, ← d2]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have s2 : ∑ i, -((∑ j, w i j - u i * ∑ j, g i j ^ 2) / 2) =
        -(∑ i, ∑ j, w i j) / 2 + (∑ i, u i * ∑ j, g i j ^ 2) / 2 := by
      rw [neg_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have s3 : ∑ i, 2 * (u i * -((∑ j, w i j - u i * ∑ j, g i j ^ 2) / 2)) =
        -(∑ i, u i * ∑ j, w i j) + ∑ i, u i ^ 2 * ∑ j, g i j ^ 2 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [s1, s2, s3, show κ * (rexp (-(3 * L) * s) * -(3 * L)) = -(3 * L * a) by rw [ha]; ring]
    ring

end HalfBound
