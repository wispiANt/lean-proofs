module

public import TraceRun
public import Average
public import Partition

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
open Greedy Clock
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
  {w : Finset V → ℝ} {T : Family V} {π : Finset V → ℝ}

def W (r : ℕ) (v : ℝ) := (2:ℝ)^r*(1-v)^r

def baseCost (C : Clock r) (w : Finset V → ℝ) (π : Finset V → ℝ)
    (S Q : Finset V) :=
  let v := π Q
  W r v * mass r w Q v (C.h v) (C.τ v) S

lemma base_scaled (budget : ∀ p ∈ Set.Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p)
    {S Q : Finset V} (hw : 0 ≤ w S) (hp : π Q ∈ Set.Ioo (0:ℝ) 1) (hs : S ⊆ Q) :
    C.h (π Q)^S.card * baseCost C w π S Q ≤ w S := by
  have hh := C.hpos (Set.Ioo_subset_Icc_self hp)
  have hτ := (C.budget _ hp).1
  have he := mul_le_mul_of_nonneg_left (budget _ hp) hw
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_pow,mul_pow] at he
  unfold baseCost W
  dsimp only
  rw [mass,ite_eq_left hs]
  field_simp
  linarith only [he]

lemma base_nn' {S Q : Finset V} (hw : 0 ≤ w S) (hp : π Q ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ baseCost C w π S Q := by
  have hh := C.hpos (Set.Ioo_subset_Icc_self hp)
  have hτ := (C.budget _ hp).1
  have := hp.1
  have := sub_pos.mpr hp.2
  unfold baseCost W
  dsimp only
  unfold mass
  split <;> positivity

variable [Fintype V]

lemma average_base_one (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (budget : ∀ p ∈ Set.Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p)
    (L : List V) {S : Finset V} (hs : S ∈ T) (cover : ∀ i ∈ S, i ∈ L) :
    (∫ t, baseCost C w π S (outcome π L t) ∂iid C.distribution.measure) ≤ w S := by
  let μ := C.distribution.measure
  have hf := integrable_outcome μ π L (baseCost C w π S)
  have hi := ((resample_preserving μ S).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [resample_integral μ S _ hf]
  refine le_trans (b := ∫ _σ : V → ℝ, w S ∂iid μ)
    (integral_mono hi.integral_prod_left (integrable_const _) ?_) (by simp)
  intro σ
  change (∫ t, baseCost C w π S (outcome π L (resample S σ t)) ∂iid μ) ≤ w S
  rw [partition π μ (hπ.anti hw) S L cover, sum_eq_single_of_mem S (mem_powerset.mpr Subset.rfl)]
  · let Q := forced π S L σ S
    have hQ : S ⊆ Q := run_sub _ _ _ _
    have hp := (hπ Q).1
    have h := conditional_run hπ hw S S σ L cover
    simp only [sdiff_self,bot_eq_empty,prod_empty,mul_one] at h
    exact (mul_le_mul_of_nonneg_right h (base_nn' (C := C) (hw S hs) hp)).trans
      (base_scaled budget (hw S hs) hp hQ)
  · intro J hj hn
    have he : ¬ S ⊆ forced π S L σ J := by
      intro h
      exact hn ((forced_inter π S L σ (mem_powerset.mp hj)).symm.trans (inter_eq_right.mpr h))
    simp [baseCost,mass,he]


/-- The expected constant term of the late pairing is paid entirely by
the red traces disjoint from U. -/
theorem disjoint_payment (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (ht : ∀ S ∈ T, S.card < r)
    (budget : ∀ p ∈ Set.Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p)
    (U : Finset V) (L : List V) (cover : ∀ S ∈ T, ∀ i ∈ S, i ∈ L) :
    (∫ σ, W r (π (forced π U L σ ∅)) ∂iid C.distribution.measure) ≤
      ∑ S ∈ T with Disjoint S U, w S := by
  let l := L.filter (fun i => decide (i ∉ U))
  let μ := C.distribution.measure
  have he (σ : V → ℝ) :
      W r (π (forced π U L σ ∅)) =
        ∑ S ∈ T, baseCost C w π S (outcome π l σ) := by
    let Q := outcome π l σ
    change W r (π Q) = ∑ S ∈ T, baseCost C w π S Q
    simp only [baseCost, ← mul_sum, hπ.mass_one ht Q,mul_one]
  simp_rw [he]
  rw [integral_finsetSum _ (fun S _ => integrable_outcome μ π l (baseCost C w π S)),sum_filter]
  refine sum_le_sum fun S hs => ?_
  by_cases hd : Disjoint S U
  · rw [ite_eq_left hd]
    exact average_base_one hπ hw budget l hs (fun i hi =>
      List.mem_filter.mpr ⟨cover S hs i hi,decide_eq_true (disjoint_left.mp hd hi)⟩)
  · rw [ite_eq_right hd]
    obtain ⟨i,hS,hU⟩ := not_disjoint_iff.mp hd
    have hv (σ : V → ℝ) : ¬ S ⊆ outcome π l σ := by
      intro h
      have ho := forced_inter π U L σ (empty_subset U)
      have : i ∈ (∅ : Finset V) := ho ▸ (show i ∈ forced π U L σ ∅ ∩ U from
        mem_inter.mpr ⟨h hS,hU⟩)
      contradiction
    simp [baseCost,mass,hv]

end TwoColours
