module

public import Joined.WindowHomogeneous.CutoffRead
public import Joined.WindowHomogeneous.PathSpace

@[expose] public section

/-! Every shifted test with values in `[0,1]` has a cutoff on the path space. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory
open scoped BigOperators

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ} {f : Finset (Fin N) → ℝ}

/-- Count and arrangement at time `0`. -/
abbrev Start (d m N : ℕ) [NeZero d] := Fin (⌊rowRate d+rowRate d⌋₊+1) × (RowPos d m ≃ Fin N)

instance : MeasurableSpace (Start d m N) := ⊤
instance : DiscreteMeasurableSpace (Start d m N) := ⟨fun _ => trivial⟩

noncomputable def startLaw (d m N : ℕ) [NeZero d] : Measure (Start d m N) :=
  ∑ i : Start d m N, Real.toNNReal (resetCountMass (rowRate d) i.1/
    Fintype.card (RowPos d m ≃ Fin N)) • Measure.dirac i

abbrev PathSpace (d m N : ℕ) [NeZero d] := Start d m N × ((Fin d → ℝ) × ℝ)

noncomputable def pathLaw (d m N : ℕ) [NeZero d] : Measure (PathSpace d m N) :=
  (startLaw d m N).prod ((Measure.pi fun _ : Fin d => unif).prod unif)

instance : IsFiniteMeasure (startLaw d m N) := by unfold startLaw; infer_instance
instance : IsFiniteMeasure (pathLaw d m N) := by unfold pathLaw; infer_instance

theorem start_integral (F : Start d m N → ℝ) : ∫ i, F i ∂startLaw d m N =
    ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
      arrMean fun p : RowPos d m ≃ Fin N => F (n,p) := by
  unfold startLaw
  rw [integral_finsetSum_measure fun i _ => .of_finite,Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  unfold arrMean
  rw [mul_div_assoc',mul_sum,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have h₀ := reset_count_mass_nonneg (rowRate d) (rowRate_pos (d := d)).le n
  rw [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,Real.coe_toNNReal _ (by positivity),
    smul_eq_mul]
  ring

theorem path_integral {F : PathSpace d m N → ℝ} (hF : Integrable F (pathLaw d m N)) :
    ∫ ω, F ω ∂pathLaw d m N = ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
      arrMean fun p : RowPos d m ≃ Fin N => ∫ z, F ((n,p),z)
        ∂((Measure.pi fun _ : Fin d => unif).prod unif) := by
  unfold pathLaw at *
  rw [integral_prod _ hF,start_integral]

theorem unif_le {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    ∫ u, (if u ≤ q then (1:ℝ) else 0) ∂unif = q := by
  have hm : MeasurableSet {x : ℝ | x ≤ q} := measurableSet_Iic
  have e : (fun u : ℝ => if u ≤ q then (1:ℝ) else 0) = {x : ℝ | x ≤ q}.indicator 1 := by
    funext u; simp [Set.indicator_apply]
  rw [e,integral_indicator_one hm]
  unfold unif
  rw [measureReal_restrict_apply hm]
  rcases h₁.eq_or_lt with rfl | h
  · have : {x : ℝ | x ≤ 1} ∩ Set.Ico 0 1 = Set.Ico 0 1 :=
      Set.inter_eq_right.mpr fun x hx => hx.2.le
    rw [this]; simp [Measure.real]
  · have : {x : ℝ | x ≤ q} ∩ Set.Ico 0 1 = Set.Icc 0 q := by
      ext x; simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_Ico,Set.mem_Icc]
      constructor
      · rintro ⟨h,h',-⟩; exact ⟨h',h⟩
      · rintro ⟨h',h''⟩; exact ⟨h'',h',by linarith⟩
    rw [this]; simp [Measure.real,h₀]

/-- The test passes at time `s`. -/
def passes (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) (ω : PathSpace d m N) (s : ℝ) : Prop :=
  ω.2.2 ≤ f (poolAt v ω.1.1 ω.1.2 ω.2.1 s)

/-- The last time in `(-R,R]` at which the test passes, `-R` if there is none. -/
noncomputable def cutoffOf (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) (R : ℝ)
    (ω : PathSpace d m N) : ℝ := sSup {s | s = -R ∨ s ∈ Set.Ioc (-R) R ∧ passes v f ω s}

theorem measurable_marks (v : Fin N → ℝ) (n : ℕ) (p : RowPos d m ≃ Fin N) (s : ℝ) :
    Measurable fun w : Fin d → ℝ => marksAt v n p w s := by
  classical
  refine measurable_pi_iff.mpr fun i => ?_
  unfold marksAt
  refine measurable_to_bool ?_
  have e : (fun w : Fin d → ℝ => decide (|w i.val| < swapProb (pathRate d s) v i.val.val p)) ⁻¹'
      {true} = {w | |w i.val| < swapProb (pathRate d s) v i.val.val p} := by ext w; simp
  rw [e]
  exact measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply i.val))
    measurable_const

theorem measurable_test (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) (s : ℝ) :
    Measurable fun ω : PathSpace d m N => f (poolAt v ω.1.1 ω.1.2 ω.2.1 s) := by
  refine measurable_from_prod_countable_right fun i => ?_
  exact ((measurable_of_countable fun b : Marks d i.1 =>
    f (referencePool (swapped b i.2))).comp (measurable_marks v i.1 i.2 s)).comp measurable_fst

theorem measurable_passes (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) (s : ℝ) :
    MeasurableSet {ω : PathSpace d m N | passes v f ω s} :=
  measurableSet_le (measurable_snd.comp measurable_snd) (measurable_test v f s)

theorem passes_anti (hf : ShiftUp d v f) (ω : PathSpace d m N) {s s' : ℝ} (hs : s ≤ s')
    (h : passes v f ω s') : passes v f ω s :=
  h.trans (poolAt_anti hf _ _ _ hs)

theorem cutoff_bdd (hR : 0 ≤ R) (ω : PathSpace d m N) :
    BddAbove {s | s = -R ∨ s ∈ Set.Ioc (-R) R ∧ passes v f ω s} :=
  ⟨R,fun s hs => hs.elim (fun h => by linarith) fun h => h.1.2⟩

theorem lt_cutoff (hR : 0 ≤ R) (hf : ShiftUp d v f) (ω : PathSpace d m N) {a : ℝ}
    (ha : -R ≤ a) : a < cutoffOf v f R ω ↔
      ∃ q : ℚ, a < q ∧ (q:ℝ) ≤ R ∧ passes v f ω q := by
  unfold cutoffOf
  rw [lt_csSup_iff (cutoff_bdd hR ω) ⟨-R,Or.inl rfl⟩]
  constructor
  · rintro ⟨s,hs | ⟨hs,hp⟩,has⟩
    · linarith
    · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn has
      exact ⟨q,h₁,h₂.le.trans hs.2,passes_anti hf ω h₂.le hp⟩
  · rintro ⟨q,h₁,h₂,h₃⟩
    exact ⟨q,Or.inr ⟨⟨by linarith,h₂⟩,h₃⟩,h₁⟩

theorem cutoffOf_mem (hR : 0 ≤ R) (ω : PathSpace d m N) :
    -R ≤ cutoffOf v f R ω ∧ cutoffOf v f R ω ≤ R :=
  ⟨le_csSup (cutoff_bdd hR ω) (Or.inl rfl),
    csSup_le ⟨-R,Or.inl rfl⟩ fun s hs => hs.elim (fun h => by linarith) fun h => h.1.2⟩

theorem cutoff_measurable (hR : 0 ≤ R) (hf : ShiftUp d v f) :
    Measurable (cutoffOf (d := d) (m := m) v f R) := by
  refine measurable_of_Ioi fun a => ?_
  by_cases ha : -R ≤ a
  · have : cutoffOf (d := d) (m := m) v f R ⁻¹' Set.Ioi a =
        ⋃ q : ℚ, {ω | (a < q ∧ (q:ℝ) ≤ R) ∧ passes v f ω q} := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_iUnion,Set.mem_ofPred_eq,
        lt_cutoff hR hf ω ha,and_assoc]
    rw [this]
    exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (measurable_passes v f q)
  · have : cutoffOf (d := d) (m := m) v f R ⁻¹' Set.Ioi a = Set.univ :=
      Set.eq_univ_of_forall fun ω => (not_le.mp ha).trans_le (cutoffOf_mem hR ω).1
    rw [this]; exact MeasurableSet.univ

theorem path_test (h : PathOk d N v τ s) (hf₀ : ∀ U : Finset (Fin N), U.card = d → 0 ≤ f U)
    (hf₁ : ∀ U : Finset (Fin N), U.card = d → f U ≤ 1) (H : ℕ → Finset (Fin N) → ℝ) :
    Integrable (fun ω : PathSpace d m N => open Classical in
      if passes v f ω s then H ω.1.1 (referencePool ω.1.2) else 0) (pathLaw d m N) ∧
    ∫ ω : PathSpace d m N, (open Classical in
      if passes v f ω s then H ω.1.1 (referencePool ω.1.2) else 0) ∂pathLaw d m N =
      pathMean d m v s fun n p p' => H n (referencePool p)*f (referencePool p') := by
  classical
  have hm : Measurable fun ω : PathSpace d m N =>
      if passes v f ω s then H ω.1.1 (referencePool ω.1.2) else 0 :=
    Measurable.ite (measurable_passes v f s)
      ((measurable_of_countable fun i : Start d m N => H i.1 (referencePool i.2)).comp measurable_fst)
      measurable_const
  have hi : Integrable (fun ω : PathSpace d m N =>
      if passes v f ω s then H ω.1.1 (referencePool ω.1.2) else 0) (pathLaw d m N) := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      (∑ i : Start d m N, |H i.1 (referencePool i.2)|) (.of_forall fun ω => ?_)
    have h₁ : |H ω.1.1 (referencePool ω.1.2)| ≤ ∑ i : Start d m N, |H i.1 (referencePool i.2)| :=
      single_le_sum (f := fun i : Start d m N => |H i.1 (referencePool i.2)|)
        (fun _ _ => abs_nonneg _) (mem_univ ω.1)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact h₁
    · rw [abs_zero]; exact (abs_nonneg _).trans h₁
  refine ⟨hi,?_⟩
  rw [path_integral hi]
  unfold pathMean
  refine sum_congr rfl fun n _ => ?_
  congr 2; funext p
  have hm₁ : Measurable fun z : (Fin d → ℝ) × ℝ =>
      if passes v f ((n,p),z) s then H n (referencePool p) else 0 :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hi₁ : Integrable (fun z : (Fin d → ℝ) × ℝ =>
      if passes v f ((n,p),z) s then H n (referencePool p) else 0)
      ((Measure.pi fun _ : Fin d => unif).prod unif) := by
    refine Integrable.of_bound hm₁.aestronglyMeasurable |H n (referencePool p)|
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  change ∫ z, (if passes v f ((n,p),z) s then H n (referencePool p) else 0)
    ∂((Measure.pi fun _ : Fin d => unif).prod unif) = _
  rw [integral_prod _ hi₁]
  rw [← marks_law h n p fun b => H n (referencePool p)*f (referencePool (swapped b p))]
  congr 1; funext w
  have hc : (poolAt v n p w s).card = d := by
    unfold poolAt; unfold referencePool
    rw [card_image_of_injective _ fun i j hij => Sum.inl_injective ((Equiv.injective _) hij)]; simp
  have e (u : ℝ) : (if passes v f ((n,p),(w,u)) s then H n (referencePool p) else 0) =
      H n (referencePool p)*(if u ≤ f (poolAt v n p w s) then 1 else 0) := by
    change (if u ≤ f (poolAt v n p w s) then _ else _) = _
    split_ifs <;> simp
  simp only [e]
  rw [integral_const_mul,unif_le (hf₀ _ hc) (hf₁ _ hc)]
  rfl

/-- The cutoff of a shifted test. -/
theorem cutoff_read (h : RowScores d m N v τ) (hR : 0 ≤ R) (hRτ : 80*(R*τ) ≤ 1)
    (hf : ShiftUp d v f) (hf₀ : ∀ U : Finset (Fin N), U.card = d → 0 ≤ f U)
    (hf₁ : ∀ U : Finset (Fin N), U.card = d → f U ≤ 1) :
    CutoffRead d m v R f (pathLaw d m N) (fun ω => ω.1.1) (fun ω => referencePool ω.1.2)
      (cutoffOf v f R) := by
  classical
  have ok {s : ℝ} (hs : |s| ≤ R) : PathOk d N v τ s := h.path (by
    have := mul_le_mul_of_nonneg_right hs h.pos.le; linarith)
  have hstart (H : ℕ → Finset (Fin N) → ℝ) : ∫ ω : PathSpace d m N, H ω.1.1 (referencePool ω.1.2)
      ∂pathLaw d m N = ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
        arrMean fun p : RowPos d m ≃ Fin N => H n (referencePool p) := by
    unfold pathLaw
    rw [← start_integral (fun i : Start d m N => H i.1 (referencePool i.2))]
    have := integral_prod_mul (μ := startLaw d m N)
      (ν := (Measure.pi fun _ : Fin d => unif).prod unif)
      (fun i : Start d m N => H i.1 (referencePool i.2)) (fun _ => (1:ℝ))
    simpa using this
  have hne := h.nonempty
  have hp : IsProbabilityMeasure (pathLaw d m N) := by
    have h₁ := hstart fun _ _ => 1
    have h₃ : ∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n = 1 :=
      reset_count_mass_sum (rowRate d)
    simp only [arrMean_const,mul_one,h₃,integral_const,smul_eq_mul] at h₁
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((pathLaw d m N).real Set.univ) = 1
    rw [h₁,ENNReal.ofReal_one]
  have hT := cutoff_measurable (d := d) (m := m) hR hf
  refine ⟨hp,fun H => (measurable_of_countable fun i : Start d m N =>
      H i.1 (referencePool i.2)).comp measurable_fst,hT,
    fun ω => abs_le.mpr (cutoffOf_mem hR ω),hstart,?_,fun ω => count_le ω.1.1⟩
  have hc : Set.Countable {s : ℝ | 0 < pathLaw d m N {ω | cutoffOf v f R ω = s}} :=
    Measure.countable_meas_level_set_pos hT
  filter_upwards [hc.ae_notMem volume] with s hs hsR H
  have h₀ : pathLaw d m N {ω | cutoffOf v f R ω = s} = 0 := by
    by_contra h₁; exact hs (pos_iff_ne_zero.mpr h₁)
  rw [← (path_test (ok (abs_le.mpr ⟨hsR.1.le,hsR.2⟩)) hf₀ hf₁ H).2]
  refine integral_congr_ae ?_
  have h₁ : ∀ᵐ ω ∂pathLaw d m N, cutoffOf v f R ω ≠ s := by
    rw [ae_iff]; simpa using h₀
  filter_upwards [h₁] with ω hω
  have e : s ≤ cutoffOf v f R ω ↔ passes v f ω s := by
    constructor
    · intro h₂
      obtain ⟨q,h₃,-,h₄⟩ := (lt_cutoff hR hf ω hsR.1.le).mp (lt_of_le_of_ne h₂ hω.symm)
      exact passes_anti hf ω h₃.le h₄
    · exact fun h₂ => le_csSup (cutoff_bdd hR ω) (Or.inr ⟨hsR,h₂⟩)
  simp only [e]

end WindowHomogeneous
