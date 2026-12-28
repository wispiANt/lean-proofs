module

public import Chord.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Nonpositive and upper quotas in (I), including rigidity at zero quota. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem feasible_bounded {d : ℕ} {c l : ℝ} (hc : 1 ≤ c) (hl : 0 < l) :
    BddAbove (insert 0 (candidate d c l '' {k : ℕ | c * (k + l) ≤ d})) := by
  have hfinite : Set.Finite {k : ℕ | c * (k + l) ≤ (d : ℝ)} := by
    refine (Set.finite_Iic d).subset ?_
    intro k hk
    change c * ((k : ℝ) + l) ≤ (d : ℝ) at hk
    have hkl : 0 ≤ (k : ℝ) + l := by positivity
    have hbound := mul_le_mul_of_nonneg_right hc hkl
    have : (k : ℝ) ≤ d := by linarith
    exact_mod_cast this
  exact ((hfinite.image (candidate d c l)).insert 0).bddAbove

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem iid_bound_negative_quota {d : ℕ} {c l b : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (hrange : ∀ i, ∀ᵐ ω ∂P, 0 ≤ Y i ω) (hb : b < 0) :
    P.real {ω | ∑ i, Y i ω ≤ b} = 0 ∧ 0 ≤ V d c l := by
  have hnonnegative := ae_all_iff.mpr hrange
  refine ⟨(measureReal_eq_zero_iff).mpr (measure_eq_zero_iff_ae_notMem.mpr ?_), ?_⟩
  · filter_upwards [hnonnegative] with ω hω
    intro h
    have hsum : 0 ≤ ∑ i, Y i ω := Finset.sum_nonneg fun i _ => hω i
    change ∑ i, Y i ω ≤ b at h
    linarith
  · exact le_csSup (feasible_bounded hc hl) (Set.mem_insert _ _)

theorem measure_zero_le_of_unit_range {μ : ℝ}
    (y : Ω → ℝ) (hmeas : Measurable y)
    (hrange : ∀ᵐ ω ∂P, y ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∫ ω, y ω ∂P = μ) :
    let p := P.real (y ⁻¹' {0})
    p ≤ 1 - μ ∧ (p = 1 - μ → ∀ᵐ ω ∂P, y ω ∈ ({0, 1} : Set ℝ)) := by
  let A := y ⁻¹' ({0} : Set ℝ)
  have hA : MeasurableSet A := hmeas (measurableSet_singleton _)
  change P.real A ≤ 1 - μ ∧ (P.real A = 1 - μ → ∀ᵐ ω ∂P, y ω ∈ ({0, 1} : Set ℝ))
  have hy_int : Integrable y P :=
    (integrable_const (1 : ℝ)).mono_nonneg hmeas.aestronglyMeasurable
      (hrange.mono fun _ h => h.1) (hrange.mono fun _ h => h.2)
  let C := Aᶜ.indicator (1 : Ω → ℝ)
  have hC_int : Integrable C P := (integrable_const _).indicator hA.compl
  have hC : y ≤ᵐ[P] C := by
    filter_upwards [hrange] with ω hω
    by_cases h : ω ∈ A
    · have hy : y ω = 0 := h
      simp [C, hy, Set.indicator_of_notMem (show ω ∉ Aᶜ from by simpa)]
    · simpa [C, Set.indicator_of_mem (show ω ∈ Aᶜ from h)] using hω.2
  have hC_mean : ∫ ω, C ω ∂P = 1 - P.real A := by
    rw [show C = Aᶜ.indicator (1 : Ω → ℝ) from rfl,
      integral_indicator_one hA.compl, probReal_compl_eq_one_sub hA]
  have hm := integral_mono_ae hy_int hC_int hC
  rw [hC_mean, hmean] at hm
  refine ⟨by linarith, ?_⟩
  intro hp
  have heq : (∫ ω, y ω ∂P) = ∫ ω, C ω ∂P := by rw [hmean, hC_mean, hp, sub_sub_cancel]
  filter_upwards [(integral_eq_iff_of_ae_le hy_int hC_int hC).mp heq] with ω hω
  change y ω = C ω at hω
  rw [hω]
  by_cases h : ω ∈ Aᶜ
  · simp [C, Set.indicator_of_mem h]
  · simp [C, Set.indicator_of_notMem h]

theorem iid_bound_zero_quota {d : ℕ} (hd : 1 ≤ d) {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hb : (d : ℝ) * μ / c - l = 0) :
    let p := P.real {ω | ∑ i, Y i ω ≤ (0 : ℝ)}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      c * l ≤ d ∧ candidate d c l 0 = V d c l) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let A (i : Fin d) := Y i ⁻¹' ({0} : Set ℝ)
  let p := P.real {ω | ∑ i, Y i ω ≤ (0 : ℝ)}
  let q := P.real (A i₀)
  change p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      c * l ≤ d ∧ candidate d c l 0 = V d c l)
  have hq (i : Fin d) : P.real (A i) = q := by
    have h := congrArg (fun m : Measure ℝ => m {0}) (hlaw i i₀)
    rw [Measure.map_apply (hmeas i) (measurableSet_singleton _),
      Measure.map_apply (hmeas i₀) (measurableSet_singleton _)] at h
    exact congrArg ENNReal.toReal h
  have hp : p = q ^ d := by
    have hr := ae_all_iff.mpr hrange
    have hsets : {ω | ∑ i, Y i ω ≤ (0 : ℝ)} =ᵐ[P] ⋂ i ∈ (Finset.univ : Finset (Fin d)), A i := by
      filter_upwards [hr] with ω hω
      change (∑ i, Y i ω ≤ (0 : ℝ)) ↔ (ω ∈ ⋂ i ∈ (Finset.univ : Finset (Fin d)), A i)
      simp only [Set.mem_iInter, Finset.mem_univ, forall_const]
      constructor
      · intro h i
        have hle := Finset.single_le_sum (f := fun j => Y j ω) (fun j _ => (hω j).1)
          (Finset.mem_univ i)
        exact le_antisymm (hle.trans h) (hω i).1
      · intro h
        have hz : ∀ i, Y i ω = 0 := h
        simp [hz]
    have hind' := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ => ({0} : Set ℝ)) (fun _ _ => measurableSet_singleton _)
    change P (⋂ i ∈ (Finset.univ : Finset (Fin d)), A i) = ∏ i, P (A i) at hind'
    have hmeasEq := measure_congr hsets
    simp only [p, Measure.real, hmeasEq, hind', ENNReal.toReal_prod]
    change (∏ i, P.real (A i)) = q ^ d
    simp [hq]
  have hq_bound := (measure_zero_le_of_unit_range P (Y i₀) (hmeas i₀) (hrange i₀) (hmean i₀)).1
  change q ≤ 1 - μ at hq_bound
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hμ : μ ≤ 1 := by linarith
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hcpos : 0 < c := by linarith
  have hm := (div_eq_iff hcpos.ne').mp (sub_eq_zero.mp hb)
  have hfeasible : c * l ≤ d := by nlinarith [mul_le_mul_of_nonneg_left hμ hdpos.le]
  have hcandidate : candidate d c l 0 = (1 - μ) ^ d := by
    have hparam : c * l / (d : ℝ) = μ := (div_eq_iff hdpos.ne').mpr (by nlinarith)
    simp [candidate, binCDF, hparam]
  have hV : candidate d c l 0 ≤ V d c l :=
    le_csSup (feasible_bounded hc hl) (Set.mem_insert_of_mem _ ⟨0, by simpa using hfeasible, rfl⟩)
  have hp_le : p ≤ candidate d c l 0 := by
    rw [hcandidate, hp]
    exact pow_le_pow_left₀ hq0 hq_bound _
  refine ⟨hp_le.trans hV, fun _ heq => ?_⟩
  have hV_eq : candidate d c l 0 = V d c l := le_antisymm hV (heq ▸ hp_le)
  have hq_eq : q = 1 - μ := by
    apply le_antisymm hq_bound
    by_contra! h
    have hp' := pow_lt_pow_left₀ h hq0 (show d ≠ 0 by omega)
    rw [← hp, ← hcandidate, heq, hV_eq] at hp'
    exact (lt_irrefl _) hp'
  refine ⟨?_, hfeasible, hV_eq⟩
  intro i
  exact (measure_zero_le_of_unit_range P (Y i) (hmeas i) (hrange i) (hmean i)).2
    ((hq i).trans hq_eq)

theorem strict_bernoulli_sub {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) : 1 - (d : ℝ) * a < (1 - a) ^ d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hlinear : 1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show (-2 : ℝ) ≤ -a by linarith) n
  rw [pow_succ]
  apply lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hlinear (sub_nonneg.mpr ha'))
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : 0 < a ^ 2 := pow_pos ha _
  push_cast
  nlinarith [mul_pos hpos hsq]


theorem iid_bound_upper_quota {d : ℕ} (hd : 2 ≤ d) {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hb : (d : ℝ) - 1 ≤ (d : ℝ) * μ / c - l) :
    P.real {ω | ∑ i, Y i ω ≤ (d : ℝ) * μ / c - l} < V d c l := by
  let b := (d : ℝ) * μ / c - l
  let δ := (d : ℝ) * μ - b
  let A := {ω | ∑ i, Y i ω ≤ b}
  let p := P.real A
  change p < V d c l
  have hb' : (d : ℝ) - 1 ≤ b := hb
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb₀ : 0 ≤ b := by linarith
  have hc₀ : 0 < c := by linarith
  have hy_int (i : Fin d) : Integrable (Y i) P :=
    (integrable_const (1 : ℝ)).mono_nonneg (hmeas i).aestronglyMeasurable
      ((hrange i).mono fun _ h => h.1) ((hrange i).mono fun _ h => h.2)
  have hsum_int : Integrable (fun ω => ∑ i, Y i ω) P :=
    integrable_finsetSum _ fun i _ => hy_int i
  have hsum_mean : (∫ ω, ∑ i, Y i ω ∂P) = (d : ℝ) * μ := by
    rw [integral_finsetSum _ fun i _ => hy_int i]
    simp [hmean]
  have hsum_meas : Measurable (fun ω => ∑ i, Y i ω) := by fun_prop
  have hA : MeasurableSet A := measurableSet_le hsum_meas measurable_const
  have hsum_upper : ∀ᵐ ω ∂P, ∑ i, Y i ω ≤ (d : ℝ) := by
    filter_upwards [ae_all_iff.mpr hrange] with ω hω
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hω i).2)
  have hcl : 0 < c * l := mul_pos hc₀ hl
  have hx' : (d : ℝ) * μ / c = b + l := by
    dsimp [b]
    ring
  have hx : (d : ℝ) * μ = c * (b + l) := by
    simpa only [mul_comm c] using (div_eq_iff hc₀.ne').mp hx'
  have hδ : c * l ≤ δ := by
    have hcb := mul_le_mul_of_nonneg_right hc hb₀
    dsimp [δ]
    nlinarith
  have hx_upper : (d : ℝ) * μ ≤ d := by
    have h := integral_mono_ae hsum_int (integrable_const (d : ℝ)) hsum_upper
    simpa [hsum_mean, integral_const, probReal_univ] using h
  have hδ_upper : δ ≤ 1 := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := hcl.trans_le hδ
  have hcompare : A.indicator (fun _ => (d : ℝ) - b) ≤ᵐ[P]
      (fun ω => (d : ℝ) - ∑ i, Y i ω) := by
    filter_upwards [hsum_upper] with ω hω
    by_cases h : ω ∈ A
    · have hle : ∑ i, Y i ω ≤ b := h
      simpa [Set.indicator_of_mem h] using sub_le_sub_left hle (d : ℝ)
    · simpa [Set.indicator_of_notMem h] using sub_nonneg.mpr hω
  have h := integral_mono_ae ((integrable_const _).indicator hA)
    ((integrable_const (d : ℝ)).sub hsum_int) hcompare
  change (∫ ω, A.indicator (fun _ => (d : ℝ) - b) ω ∂P) ≤
    (∫ ω, (d : ℝ) - ∑ i, Y i ω ∂P) at h
  rw [integral_indicator_const _ hA, integral_sub (integrable_const _) hsum_int,
    hsum_mean, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul] at h
  have hpδ : p * ((d : ℝ) - b) ≤ (d : ℝ) - b - δ := by
    change p * ((d : ℝ) - b) ≤ (d : ℝ) - (d : ℝ) * μ at h
    dsimp [δ]
    linarith only [h]
  have hp_one : p ≤ 1 := measureReal_le_one
  have hpd : p ≤ 1 - δ := by
    have hm := mul_le_mul_of_nonneg_left (show (d : ℝ) - b ≤ 1 by linarith)
      (sub_nonneg.mpr hp_one)
    nlinarith
  have hdiv : δ / (d : ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (d : ℝ))).mpr (by linarith)
  have hdiv_pos : 0 < δ / (d : ℝ) := by positivity
  have hstrict := strict_bernoulli_sub hd hdiv_pos hdiv
  have hfactor : (d : ℝ) * (δ / (d : ℝ)) = δ := by
    field_simp
  rw [hfactor] at hstrict
  have hfeasible : c * l ≤ (d : ℝ) := by linarith
  have hV : candidate d c l 0 ≤ V d c l :=
    le_csSup (feasible_bounded hc hl) (Set.mem_insert_of_mem _ ⟨0, by simpa using hfeasible, rfl⟩)
  have hstar : (1 - δ / (d : ℝ)) ^ d ≤ candidate d c l 0 := by
    rw [show candidate d c l 0 = (1 - c * l / (d : ℝ)) ^ d by simp [candidate, binCDF]]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hdiv)
      (sub_le_sub_left (div_le_div_of_nonneg_right hδ (Nat.cast_nonneg d)) 1) _
  exact (hpd.trans_lt hstrict).trans_le (hstar.trans hV)

end Chord
