module
-- The proof of rare adapts the comparison in Lean4Human GKWTypicalCubeParts,
-- TypicalProbability.lean (Apache-2.0), to the denominator without singletons.

public import Target
public import Counts.TypicalSmall
public import Counts.CompleteLower

@[expose] public section

namespace CubeWeighted

open Filter Topology CubeTypical SquareCount
open scoped Classical BigOperators

/-- A small exceptional set controls the weighted mean, provided each weight is at most one. -/
private theorem mean_bound {ι : Type} (S : Finset ι) (bad : ι → Prop)
    (w x : ι → ℝ) (n a δ : ℝ) (hn : 0 < n)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hx : ∀ i ∈ S, |x i - a*n| ≤ n)
    (hg : ∀ i ∈ S, ¬bad i → |x i - a*n| ≤ δ*n)
    (hδ : 0 ≤ δ) (hp : 0 < ∑ i ∈ S, w i)
    (hb : ((S.filter bad).card : ℝ) ≤ δ * ∑ i ∈ S, w i) :
    |(∑ i ∈ S, w i * x i) / (∑ i ∈ S, w i) / n - a| ≤ 2*δ := by
  let Z := ∑ i ∈ S, w i
  have hZ : 0 < Z := hp
  have eq : (∑ i ∈ S, w i * x i) / Z / n - a =
      (∑ i ∈ S, w i * (x i - a*n)) / (Z*n) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change _ = ((∑ i ∈ S, w i * x i) - Z*(a*n)) / (Z*n)
    field_simp
  change |(∑ i ∈ S, w i * x i) / Z / n - a| ≤ _
  rw [eq, abs_div, abs_of_pos (mul_pos hZ hn), div_le_iff₀ (mul_pos hZ hn)]
  calc
    _ ≤ ∑ i ∈ S, |w i * (x i - a*n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (w i * (δ*n) + if bad i then n else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨wi, wi'⟩ := hw i hi
      rw [abs_mul, abs_of_nonneg wi]
      split_ifs with h
      · exact (mul_le_mul wi' (hx i hi) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul]; exact le_add_of_nonneg_left (by positivity))
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hg i hi h) wi
    _ = Z*(δ*n) + ((S.filter bad).card : ℝ)*n := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z*(δ*n) + (δ*Z)*n := by gcongr
    _ = 2*δ*(Z*n) := by ring

/-- Partitions with no singletons all have weight one, including at zero fugacity. -/
theorem weight_lower (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    gkwF 2 d {1,2} ≤
      ∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset, t ^ gkwCount P 0 := by
  let A := gkwPartitions 2 d {1,2} Set.univ
  let B := gkwPartitions 2 d {0,1,2} Set.univ
  have sub : A.toFinset ⊆ B.toFinset := by
    intro P h
    have hp := Set.mem_toFinset.mp h
    apply Set.mem_toFinset.mpr
    refine ⟨?_, hp.2⟩
    intro C hC
    obtain ⟨r,hr,hc⟩ := hp.1 C hC
    exact ⟨r, Set.mem_insert_of_mem _ hr, hc⟩
  calc
    _ = ∑ _P ∈ A.toFinset, (1:ℝ) := by
      change (A.ncard : ℝ) = _
      rw [Set.ncard_eq_toFinset_card A]
      simp
    _ = ∑ P ∈ A.toFinset, t ^ gkwCount P 0 := by
      refine Finset.sum_congr rfl fun P hp => ?_
      have empty : {C ∈ P | gkwCube C 0} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro C ⟨hC, hc⟩
        obtain ⟨r,hr,cr⟩ := (Set.mem_toFinset.mp hp).1 C hC
        have h : r = 0 := cube_dimension_unique cr hc
        simp [h] at hr
      rw [gkwCount, empty, Set.ncard_empty, pow_zero]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity

/-- The number of bad partitions is exponentially small relative to the
number of partitions without singletons. -/
private theorem rare (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ d : ℕ in atTop, 0 < gkwF 2 d {1,2} ∧
      ({P ∈ gkwPartitions 2 d {0,1,2} Set.univ | smallBad δ P}.ncard : ℝ) ≤
        δ * gkwF 2 d {1,2} := by
  obtain ⟨L,hL,hlo⟩ := CubeLower.from_few_singletons
  obtain ⟨η,hη,hsmall⟩ := small_bad_count δ hδ hδ'
  let k := η/2
  have kp : 0 < k := by unfold k; positivity
  filter_upwards [hlo,hsmall,(error_ratio hL.le).eventually_lt_const kp,
    (exp_neg_N kp).eventually_lt_const hδ] with d lo sm le dec
  refine ⟨lo.1,sm.trans ?_⟩
  have np : 0 < gkwN d := by unfold gkwN; positivity
  have lo_exp : Real.exp (gkwN d*leading d-k*gkwN d) ≤ gkwF 2 d {1,2} := by
    apply (Real.le_log_iff_exp_le lo.1).mp
    have err := mul_le_mul_of_nonneg_left le.le np.le
    change gkwN d*(L*(d:ℝ)^(-(1/3:ℝ))*(Real.log d)^(4/3:ℝ)) ≤ gkwN d*k at err
    unfold leading
    linarith only [err, lo.2]
  calc
    _ = Real.exp (-k*gkwN d)*Real.exp (gkwN d*leading d-k*gkwN d) := by
      rw [← Real.exp_add]; congr 1; unfold k; ring
    _ ≤ _ := mul_le_mul dec.le lo_exp (Real.exp_nonneg _) hδ.le

theorem square_concentration (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset,
          t ^ gkwCount P 0 * (gkwCount P 2 : ℝ)) /
        (∑ P ∈ (gkwPartitions 2 d {0,1,2} Set.univ).toFinset, t ^ gkwCount P 0) /
          gkwN d - gkwAlpha| < ε := by
  let δ := min (ε/3) 1
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [rare δ hδ (min_le_right _ _), eventually_ge_atTop (1:ℕ)] with d h hd
  intro t ht ht'
  have lo := weight_lower d t ht
  have hn : 0 < gkwN d := by unfold gkwN; positivity
  have sm : 2*δ < ε := by unfold δ; linarith only [hε,min_le_left (ε/3) 1]
  refine lt_of_le_of_lt (mean_bound _ (smallBad δ) (fun P => t ^ gkwCount P 0)
    (fun P => (gkwCount P 2 : ℝ)) _ _ _ hn ?_ ?_ ?_ hδ.le (h.1.trans_le lo) ?_) sm
  · exact fun P _ => ⟨pow_nonneg ht _, pow_le_one₀ ht ht'⟩
  · intro P hp
    have cons := conservation hd (Set.mem_toFinset.mp hp)
    have sq : (gkwCount P 2 : ℝ) ≤ gkwN d := by
      unfold gkwN
      exact_mod_cast (show gkwCount P 2 ≤ 2^(d-1) by omega)
    have al := mul_nonneg alpha_bounds.1 hn.le
    have au := mul_le_of_le_one_left hn.le alpha_bounds.2
    have nn : 0 ≤ (gkwCount P 2 : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith only [nn,au], by linarith only [sq,al]⟩
  · intro P _ hgood
    exact (lt_of_not_ge fun hbad => hgood (Or.inl hbad)).le
  · let A := gkwPartitions 2 d {0,1,2} Set.univ
    have eq : (↑(A.toFinset.filter (smallBad δ)) : Set _) = {P ∈ A | smallBad δ P} := by
      ext P
      simp
    rw [← Set.ncard_coe_finset, eq]
    exact h.2.trans (mul_le_mul_of_nonneg_left lo hδ.le)

end CubeWeighted
