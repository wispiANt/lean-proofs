module

public import Active

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

theorem Roots.common_endpoint (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (F J : Finset V) (B : List V) (σ : V → ℝ) (i : V) :
    threshold π σ i (F ∪ J) (outsideOrder F B σ) ≤
      π (forced π F B σ (F ∪ insert i J)) := by
  rw [union_insert]
  exact threshold_le_forced (hπ.anti hw) (schedule_ordered _ _) _ _

def lateRate (C : Clock r) (H : ℝ → ℝ) (a : ℕ) (p : ℝ) :=
  H p * (2^r * p^r / (C.τ p * C.h p^a))

def term (C : Clock r) (H : ℝ → ℝ) (w : Finset V → ℝ) (π : Finset V → ℝ)
    (S Q : Finset V) :=
  let p := π Q
  H p * mass r w Q p (C.h p) (C.τ p) S

theorem Roots.pay_late [Fintype V] (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {S : Finset V} (hs : S ∈ T) (U : Finset V) (L : List V)
    {J : Finset V} (hj : J ⊆ U) (σ : V → ℝ) (H : ℝ → ℝ)
    (hn : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H p) :
    let F := S \ U
    let B := L.filter (fun a => decide (a ∉ U))
    let p := π (forced π F B σ (F ∪ J))
    let q := fun t => C.term H w π S (forced π U L (resample F σ t) J)
    Integrable q (iid C.distribution.measure) →
    (∫ t, q t ∂iid C.distribution.measure) ≤ w S * C.lateRate H (S ∩ U).card p := by
  intro F B p q hq
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hh := C.hpos (Set.Ioo_subset_Icc_self hp)
  have ht := (C.budget p hp).1
  let K := H p * (2^r * w S * p^r / (C.τ p * C.h p^S.card))
  have hK : 0 ≤ K := by
    have := hn p hp
    have := hw S hs
    have := hp.1
    unfold K
    positivity
  refine le_trans (b := ∫ t, (byTime F p).indicator (fun _ => K) t ∂iid C.distribution.measure)
    (integral_mono hq ((integrable_const K).indicator (byTime_meas F p)) ?_) ?_
  · intro t
    let τ := resample F σ t
    let D := schedule τ B
    let Q := run π τ J D
    change C.term H w π S Q ≤ _
    by_cases ha : S ⊆ Q
    · have hf : F ⊆ Q := sdiff_subset.trans ha
      have ord : Ordered τ D := schedule_ordered _ _
      have hr := force (hπ.anti hw) ord J F ∅ hf (by simp)
      simp only [union_empty] at hr
      have he : π Q = p :=
        congrArg π (hr.1.symm.trans (resampled_order π B F (F ∪ J) σ t).1)
      have hm : t ∈ byTime F p := by
        intro a h
        have h' : a ∉ J := fun hJ => (mem_sdiff.mp h).2 (hj hJ)
        exact (ite_eq_left h : τ a = t a).symm.le.trans
          ((accepted_time ord (hf h) h').trans_eq he)
      simp [Set.indicator_of_mem hm,term,mass,ha,he,K]
    · simp only [term,mass,ite_eq_right ha,mul_zero]
      exact Set.indicator_nonneg (fun _ _ => hK) _
  · rw [integral_indicator_const _ (byTime_meas F p),smul_eq_mul,
      C.byTime_prob F (Set.Ioo_subset_Icc_self hp)]
    unfold K lateRate
    rw [show C.h p ^ S.card = C.h p ^ F.card * C.h p ^ (S ∩ U).card by
      rw [← pow_add,card_sdiff_add_card_inter]]
    exact le_of_eq (by field_simp)

end TwoColours.Clock
