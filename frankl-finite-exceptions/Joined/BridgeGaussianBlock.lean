module

public import Joined.BridgeGaussianMax
public import Joined.BridgeInfiniteCoordinates

@[expose] public section

/-! The maximal Gaussian bridge fluctuation in a terminal block (§3.2). -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

def bridgeBlockPartial {M : ℕ} (g : Vec M) (α i : ℕ) : ℝ :=
  ∑ j ∈ range i, ext0 g.ofLp (α+j)

def bridgeBlockGaussian {M : ℕ} (g : Vec M) (α l i : ℕ) : ℝ :=
  bridgeBlockPartial g α i - (i : ℝ)/l*bridgeBlockPartial g α l

private theorem bridgeIndependentBlockTail (α l : ℕ) (hl : 0 < l) (v : ℝ) (hv : 0 < v) :
    Measure.infinitePi gams
      {w | ∃ i ≤ l, Real.sqrt (l : ℝ)*v ≤ |∑ j ∈ range i, w (α+j)|} ≤
      ENNReal.ofReal (2*Real.exp (-(v^2/2))) := by
  let X (j : ℕ) (w : ℕ → ℝ) := w (α+j)
  have hInd : iIndepFun X (Measure.infinitePi gams) := by
    exact (iIndepFun_infinitePi (P := gams) (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)).precomp
      (show Function.Injective (fun j : ℕ => α+j) from fun _ _ => Nat.add_left_cancel)
  have hX (j : ℕ) : HasLaw (X j) (gaussianReal 0 1) (Measure.infinitePi gams) :=
    ⟨(measurable_pi_apply _).aemeasurable,Measure.infinitePi_map_eval _ _⟩
  have hXmeas (j : ℕ) : Measurable (X j) := measurable_pi_apply _
  have hℓ : (0 : ℝ) < l := by exact_mod_cast hl
  have hx : 0 < Real.sqrt (l : ℝ)*v := mul_pos (Real.sqrt_pos.mpr hℓ) hv
  have hs : {w : ℕ → ℝ | ∃ i ≤ l, Real.sqrt (l : ℝ)*v ≤ |∑ j ∈ range i, w (α+j)|} ⊆
      {w | ∃ i ≤ l-1, Real.sqrt (l : ℝ)*v ≤ |∑ j ∈ range (i+1), X j w|} := by
    rintro w ⟨i,hi,hw⟩
    cases i with
    | zero => exfalso; apply not_le_of_gt hx; simpa using hw
    | succ i => exact ⟨i,by omega,hw⟩
  have h := bridge_gaussian_walk_absolute (Measure.infinitePi gams) X hXmeas hX hInd
    (l-1) (Real.sqrt (l : ℝ)*v) hx
  refine (measure_mono hs).trans (h.trans_eq ?_)
  rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one,sub_add_cancel,mul_pow,Real.sq_sqrt hℓ.le]
  field_simp [hℓ.ne']

private theorem firstGaussianLaw (M : ℕ) :
    MeasurePreserving (fun w : ℕ → ℝ => WithLp.toLp 2 (fun i : Fin M => w i.val))
      (Measure.infinitePi gams) (stdGaussian (Vec M)) := by
  let f (w : ℕ → ℝ) (i : Fin M) := w i.val
  have hf : Measurable f := by fun_prop
  have hg : Measurable (WithLp.toLp 2 : (Fin M → ℝ) → Vec M) := by fun_prop
  refine ⟨hg.comp hf,?_⟩
  change (Measure.infinitePi gams).map ((WithLp.toLp 2) ∘ f) = _
  rw [← Measure.map_map hg hf, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi,map_pi_eq_stdGaussian]

theorem bridge_block_gaussian_event_measurable (M α l : ℕ) (v : ℝ) :
    MeasurableSet {g : Vec M | ∃ i ≤ l, 2*Real.sqrt (l:ℝ)*v ≤ |bridgeBlockGaussian g α l i|} := by
  have hmeasExt : Measurable (ext0 : (Fin M → ℝ) → ℕ → ℝ) := measurable_ext0
  have he : ({g : Vec M | ∃ i ≤ l, 2*Real.sqrt (l:ℝ)*v ≤ |bridgeBlockGaussian g α l i|}) = ⋃ i ∈ Set.Iic l, {g : Vec M | 2*Real.sqrt (l:ℝ)*v ≤ |bridgeBlockGaussian g α l i|} := by
    ext g
    simp
  rw [he]
  refine MeasurableSet.biUnion (Set.to_countable _) (fun i _ => measurableSet_le measurable_const ?_)
  have hLp : Measurable (WithLp.ofLp : Vec M → (Fin M → ℝ)) := by fun_prop
  have hf : ∀ j : ℕ, Measurable (fun g : Vec M => ext0 g.ofLp (α+j)) :=
    fun j => by
      have he : Measurable (fun f : ℕ → ℝ => f (α+j)) := measurable_pi_apply (α+j)
      change Measurable ((fun f : ℕ → ℝ => f (α+j)) ∘ (ext0 ∘ WithLp.ofLp))
      exact he.comp (hmeasExt.comp hLp)
  have hsum (m : ℕ) : Measurable (fun g : Vec M => bridgeBlockPartial g α m) :=
    Finset.measurable_sum _ fun t _ => hf t
  exact continuous_abs.measurable.comp ((hsum i).sub ((hsum l).const_mul ((i:ℝ)/l)))

/-- The whole centered bridge in an interval of length (l) has a
Gaussian maximal bound with scale (2sqrt l). -/
theorem bridge_gaussian_block_max (M α l : ℕ) (hl : 0 < l) (hM : α+l ≤ M)
    (v : ℝ) (hv : 0 < v) :
    stdGaussian (Vec M) {g | ∃ i ≤ l, 2*Real.sqrt (l : ℝ)*v ≤
      |bridgeBlockGaussian g α l i|} ≤ ENNReal.ofReal (2*Real.exp (-(v^2/2))) := by
  let A := {g : Vec M | ∃ i ≤ l, 2*Real.sqrt (l : ℝ)*v ≤ |bridgeBlockGaussian g α l i|}
  have hA : MeasurableSet A := bridge_block_gaussian_event_measurable M α l v
  have hp := firstGaussianLaw M
  change stdGaussian (Vec M) A ≤ _
  rw [← hp.map_eq,Measure.map_apply hp.measurable hA]
  refine (measure_mono ?_).trans (bridgeIndependentBlockTail α l hl v hv)
  intro w hw
  obtain ⟨i,hi,herr⟩ := hw
  have he (j : ℕ) (hj : j ≤ l) :
      bridgeBlockPartial (WithLp.toLp 2 (fun k : Fin M => w k.val)) α j =
        ∑ t ∈ range j, w (α+t) := by
    refine sum_congr rfl fun t ht => ?_
    have he : α+t < M := by have := mem_range.mp ht; omega
    simp [ext0,he]
  by_contra! hn
  change ¬ (∃ i ≤ l, Real.sqrt (l:ℝ)*v ≤ |∑ j ∈ range i, w (α+j)|) at hn
  push Not at hn
  have h₁ := hn i hi
  have h₂ := hn l le_rfl
  change 2*Real.sqrt (l:ℝ)*v ≤ |bridgeBlockGaussian (WithLp.toLp 2 (fun k : Fin M => w k.val)) α l i| at herr
  rw [bridgeBlockGaussian,he i hi,he l le_rfl] at herr
  have hr : 0 ≤ (i:ℝ)/l ∧ (i:ℝ)/l ≤ 1 := by
    refine ⟨by positivity,(div_le_one (by exact_mod_cast hl)).mpr (by exact_mod_cast hi)⟩
  have ha := abs_sub (∑ t ∈ range i, w (α+t)) (((i:ℝ)/l)*∑ t ∈ range l, w (α+t))
  rw [abs_mul,abs_of_nonneg hr.1] at ha
  have hb := mul_le_of_le_one_left (abs_nonneg (∑ t ∈ range l, w (α+t))) hr.2
  linarith only [herr,h₁,h₂,ha,hb]

end Diffuse
