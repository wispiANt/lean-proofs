module
public import Critical.Normal
public import Critical.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset MeasureTheory ProbabilityTheory Real Filter Topology
namespace Critical
variable {q : ℝ} {n : ℕ}

def cutoff (n : ℕ) (y : ℝ) : Family n :=
  univ.filter fun X => (X.card : ℝ) ≤ y

theorem cutoff_mono (n : ℕ) : Monotone (cutoff n) :=
  fun _ _ le _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans le⟩

theorem cutoff_eq {j : ℕ} : cutoff n j = ball univ j := by
  ext X; simp [cutoff]

def offset (q : ℝ) (n : ℕ) (y : ℝ) := (y-n*q)/√n

theorem cutoff_cdf (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hn : 0 < n) (y : ℝ) :
    μ q (cutoff n y) = Binomial.cdfAt q n (offset q n y / σ q) := by
  rw [Binomial.cdfAt,Measure.real,Binomial.law_apply hq n _ measurableSet_Iic,
    ENNReal.toReal_ofReal (mass_mem hq _).1]
  congr 1
  ext X
  simp only [cutoff,mem_filter,mem_univ,true_and,Set.mem_Iic,Binomial.scaled,
    Binomial.stepSum,offset]
  have A := sigma_pos hq
  have D : 0 < √n := by positivity
  field_simp
  constructor <;> intro h <;> linarith

theorem cutoff_limit (hq : q ∈ Set.Ioo (0 : ℝ) 1) {y : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => offset q n (y n)) atTop (𝓝 c)) :
    Tendsto (fun n => μ q (cutoff n (y n))) atTop (𝓝 (normalMass q c)) := by
  apply (Binomial.moving hq (h.div_const (σ q))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (cutoff_cdf hq hn (y n)).symm

theorem bounded_offset (q c : ℝ) {y : ℕ → ℝ} {D : ℝ}
    (h : ∀ᶠ n in atTop, |y n - (n*q + c*√n)| ≤ D) :
    Tendsto (fun n => offset q n (y n)) atTop (𝓝 c) := by
  have sm : Tendsto (fun n : ℕ => D / √n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ sm
  filter_upwards [h,eventually_gt_atTop 0] with n hn h₀
  have hp : 0 < √n := by positivity
  rw [Real.norm_eq_abs,offset,div_sub' hp.ne', abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  convert hn using 2
  ring

theorem fixed_offset (hq : q ∈ Set.Ioo (0 : ℝ) 1) (c d : ℝ) :
    Tendsto (fun n : ℕ => μ q (cutoff n (n*q+c*√n+d))) atTop (𝓝 (normalMass q c)) :=
  cutoff_limit hq (bounded_offset q c (D := |d|) (Eventually.of_forall fun n => by simp))

theorem rank_squeeze (hq : q ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    μ q (cutoff n (rank n q x)) ≤ x ∧ x ≤ μ q (cutoff n (rank n q x+1)) := by
  let u := rank n q x
  obtain ⟨hu,e⟩ := rank_spec n hq hx
  have m := (F_strict n hq).monotoneOn
  constructor
  · by_cases h : 0 ≤ u
    · have l := Nat.floor_le h
      have j : ⌊u⌋₊ ≤ n := by exact_mod_cast l.trans hu.2
      have H : cutoff n u = ball univ ⌊u⌋₊ := by
        ext X; simp [cutoff,Nat.le_floor_iff h]
      change μ q (cutoff n u) ≤ x
      rw [H,mass_ball hq j]
      exact (m ⟨by linarith,by exact_mod_cast j⟩ hu l).trans_eq e
    have H : cutoff n u = ∅ := by
      ext X; simp [cutoff,lt_of_lt_of_le (lt_of_not_ge h) (Nat.cast_nonneg X.card)]
    change μ q (cutoff n u) ≤ x
    simpa [H,μ] using hx.1
  have j : ⌈u⌉₊ ≤ n := Nat.ceil_le.mpr hu.2
  have hi : (⌈u⌉₊ : ℝ) ≤ u+1 := by
    by_cases h : 0 ≤ u
    · exact (Nat.ceil_lt_add_one h).le
    rw [Nat.ceil_eq_zero.mpr (le_of_not_ge h),Nat.cast_zero]
    change 0 ≤ rank n q x+1
    linarith [hu.1]
  refine le_trans ?_ (mass_mono hq (cutoff_mono n hi))
  rw [cutoff_eq,mass_ball hq j]
  exact e.ge.trans (m hu ⟨by linarith,by exact_mod_cast j⟩ (Nat.le_ceil u))

theorem rank_limit (hq : q ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => offset q n (rank n q x)) atTop (𝓝 (σ q * Function.invFun Φ x)) := by
  have p := sigma_pos hq
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have H : normalMass q b < x :=
      (Phi_strict ((div_lt_iff₀ p).mpr (by linarith : b < Function.invFun Φ x * σ q))).trans_eq (Phi_inv hx)
    filter_upwards [(fixed_offset hq b 1).eventually (gt_mem_nhds H),eventually_gt_atTop 0]
      with n hn h₀
    apply (lt_div_iff₀ (by positivity : 0 < √n)).mpr
    by_contra! e
    exact hn.not_ge ((rank_squeeze hq (Set.Ioo_subset_Icc_self hx) n).2.trans
      (mass_mono hq (cutoff_mono n (by linarith))))
  intro b hb
  have H : x < normalMass q b := (Phi_inv hx).symm.trans_lt
    (Phi_strict ((lt_div_iff₀ p).mpr (by linarith : Function.invFun Φ x * σ q < b)))
  filter_upwards [(fixed_offset hq b 0).eventually (lt_mem_nhds H),eventually_gt_atTop 0]
    with n hn h₀
  apply (div_lt_iff₀ (by positivity : 0 < √n)).mpr
  by_contra! e
  exact hn.not_ge ((mass_mono hq (cutoff_mono n (by linarith))).trans
    (rank_squeeze hq (Set.Ioo_subset_Icc_self hx) n).1)

end Critical
