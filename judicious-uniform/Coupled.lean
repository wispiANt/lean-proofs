module

public import Tails

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

/-- A bound for one incidence, with the late multiplier already
divided by the number of incidences. -/
def PairLimit (C : Clock r) (a : ℕ) {E : ℝ → ℝ → ℝ} (hE : Regular E)
    (H : ℝ → ℝ) (d : ℝ) :=
  ∀ l p p' : ℝ, 0 < l → l ≤ p → ∀ hp : p ∈ Set.Ioo (0:ℝ) 1,
    l ≤ p' → p' ∈ Set.Ioo (0:ℝ) 1 →
    C.earlyRate a l p (hE.measure hp l) + C.lateRate H a p' ≤ d

def paired (C : Clock r) (T : Family V) (w π : Finset V → ℝ)
    (U : Finset V) (L : List V) (J : Finset V) (i : V) (E : ℝ → ℝ → ℝ)
    (H : ℝ → ℝ) (S : Finset V) (t : V → ℝ) :=
  C.portion T w π U L J i E S t + C.term H w π S (forced π U L t (insert i J))

lemma integrable_term (C : Clock r) (w π : Finset V → ℝ) (U : Finset V)
    (L : List V) (J : Finset V) (H : ℝ → ℝ) (S : Finset V) :
    Integrable (fun t => C.term H w π S (forced π U L t J)) (iid C.distribution.measure) := by
  let g := C.term H w π S
  have hm : Measurable (fun t => g (forced π U L t J)) :=
    schedule_meas (L.filter fun i => decide (i ∉ U)) (fun l t => g (run π t J l))
      (fun l => run_meas π l J g)
  apply (integrable_const (∑ Q : Finset V, ‖g Q‖)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t =>
    single_le_sum (f := fun Q => ‖g Q‖) (fun _ _ => norm_nonneg _) (mem_univ _)

theorem Roots.coupled (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {S : Finset V} (hs : S ∈ T) (ht : S.card < r) (U : Finset V) (L : List V)
    {J : Finset V} (hj : J ⊆ U) {i : V} (hi : i ∈ U \ J)
    {E : ℝ → ℝ → ℝ} (hE : Regular E) {H : ℝ → ℝ}
    (hn : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H p) {d : ℝ}
    (hd : C.PairLimit (S ∩ U).card hE H d) :
    (∫ t, C.paired T w π U L J i E H S t ∂iid C.distribution.measure) ≤ w S * d := by
  let F := S \ U
  let B := L.filter (fun a => decide (a ∉ U))
  let μ := C.distribution.measure
  let f := C.portion T w π U L J i E S
  let g := fun t => C.term H w π S (forced π U L t (insert i J))
  have hf : Integrable f (iid μ) := hπ.integrable_portion hw U L hj hi hE hs
  have hg : Integrable g (iid μ) := C.integrable_term w π U L _ H S
  have a := ((resample_preserving μ F).integrable_comp hf.aestronglyMeasurable).mpr hf
  have b := ((resample_preserving μ F).integrable_comp hg.aestronglyMeasurable).mpr hg
  unfold Function.comp at a b
  change (∫ t, f t + g t ∂iid μ) ≤ _
  rw [integral_add hf hg,resample_integral μ F f hf,resample_integral μ F g hg,
    ← integral_add a.integral_prod_left b.integral_prod_left]
  refine le_trans (b := ∫ _σ : V → ℝ, w S * d ∂iid μ)
    (integral_mono_ae (a.integral_prod_left.add b.integral_prod_left) (integrable_const _) ?_)
    (by simp)
  filter_upwards [a.prod_right_ae,b.prod_right_ae] with σ ha hb
  let p := π (forced π F B σ (F ∪ J))
  let p' := π (forced π F B σ (F ∪ insert i J))
  let l := threshold π σ i (F ∪ J) (outsideOrder F B σ)
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hl : 0 < l := threshold_pos (fun A => (hπ A).1.1) _ _ _
  have hle : l ≤ p := threshold_le_root (hπ.anti hw) (schedule_ordered _ _) _ _
  have he := hπ.pay_active hw hs ht U L hj hi σ E (ν := hE.measure hp l)
    (fun _ _ h1 h2 h3 => hE.nonneg ⟨h1.trans h3,h2⟩ ⟨h1.le,h3.le⟩)
    (ae_restrict_mem measurableSet_Icc) (fun _ h => (hE.tail hp hl.le ⟨h.1,h.2.le⟩).ge) ha
  have hm := hπ.pay_late hw hs U L (insert_subset (mem_sdiff.mp hi).1 hj) σ H hn hb
  have hz := hd l p p' hl hle hp (hπ.common_endpoint hw F J B σ i) (hπ _).1
  exact (add_le_add he hm).trans ((mul_add _ _ _).ge.trans
    (mul_le_mul_of_nonneg_left hz (hw S hs)))

end TwoColours.Clock
