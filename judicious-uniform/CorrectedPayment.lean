module

public import Coupled
public import CorrectedLink

@[expose] public section

/- Adapted from Payment, Active and Coupled in the two-colour proof. -/
open Finset MeasureTheory
noncomputable section
namespace TwoColours.Clock
open Greedy
section
variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ} (C : Clock r)

def correctedRate (a : ℕ) (l p : ℝ) (ν : Measure ℝ) :=
  ∫ v, (2:ℝ)^r * C.h v ^ (r-1-a) / (C.corrected l - C.corrected p) ∂ν

theorem corrected_trace (S U : Finset V) {w : Finset V → ℝ}
    (hw : 0 ≤ w S) (ht : S.card < r)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {l p : ℝ}
    (hl : l ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hle : l ≤ p)
    (hs : ∀ᵐ v ∂ν, v ∈ Set.Icc l p)
    {q : (V → ℝ) → ℝ} (hq : Integrable q (iid C.distribution.measure))
    (bound : ∀ t, 0 < q t → ∃ b k : ℝ,
      q t ≤ ν.real (Set.Icc b p) * k ∧
      ∀ v ∈ Set.Icc b p, t ∈ byTime (S \ U) v ∧
        k ≤ C.coeff w S v / (C.corrected l - C.corrected p)) :
    (∫ t, q t ∂iid C.distribution.measure) ≤
      w S * C.correctedRate (S ∩ U).card l p ν := by
  let g := fun v => C.coeff w S v / (C.corrected l - C.corrected p)
  have sub : Set.Icc l p ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc hl.1.le hp.2.le
  have hc : ContinuousOn g (Set.Icc l p) :=
    (continuousOn_const.mul ((C.hc.mono sub).pow _)).div_const _
  have hi : Integrable g ν := by
    have ha : IntegrableOn g (Set.Icc l p) ν := hc.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at ha
  have nn (v) (hv : v ∈ Set.Icc l p) : 0 ≤ g v := by
    have hd := sub_nonneg.mpr (C.corrected_decreasing.antitoneOn hl hp hle)
    have hh := C.hpos (sub hv)
    unfold g coeff
    positivity
  refine (C.pay_interval _ hl.1.le hp.2.le hs hq hi nn bound).trans_eq ?_
  unfold correctedRate
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have he : r-1-(S ∩ U).card = (S \ U).card + (r-1-S.card) := by
    have := card_sdiff_add_card_inter S U
    omega
  unfold g coeff
  rw [he,pow_add]
  ring

end
section
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

theorem Roots.corrected_active (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (he0 : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
    {S : Finset V} (hs : S ∈ T) (U : Finset V) (L : List V)
    {J : Finset V} (hj : J ⊆ U) {i : V} (hi : i ∈ U \ J) (σ t : V → ℝ) :
    let F := S \ U
    let B := L.filter (fun a => decide (a ∉ U))
    let τ := resample F σ t
    let D := outsideOrder U L τ
    let b := threshold π τ i J D
    let P := before π τ J b D
    let x := π (run π τ J D)
    let p := π (forced π F B σ (F ∪ J))
    let l := threshold π σ i (F ∪ J) (outsideOrder F B σ)
    let k := C.share T w i P b S
    0 < k → b < x →
      i ∈ S ∩ U ∧ S ∩ U ⊆ insert i J ∧ x = p ∧ l ≤ b ∧
      ∀ v ∈ Set.Icc b p, t ∈ byTime F v ∧ k ≤ C.coeff w S v / (C.corrected l - C.corrected p) := by
  intro F B τ D b P x p l k hk hb
  obtain ⟨hiu,hij⟩ := mem_sdiff.mp hi
  have ha : S ⊆ insert i P ∧ ¬ S ⊆ P := by
    by_contra hh
    simp [k,share,hh] at hk
  have has : i ∈ S := by
    by_contra h
    exact ha.2 fun a h' => (mem_insert.mp (ha.1 h')).resolve_left (by grind)
  have hP : P ⊆ run π τ J D := before_sub _ _ _ _ _
  have he : run π τ J D ∩ U = J := forced_inter π U L τ hj
  have hn : i ∉ run π τ J D := fun h => hij (he ▸ mem_inter.mpr ⟨h,hiu⟩)
  have hf : F ⊆ P := by
    intro a h
    obtain ⟨haS,haU⟩ := mem_sdiff.mp h
    exact (mem_insert.mp (ha.1 haS)).resolve_left (by grind)
  have hd : Disjoint F J := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hj h')
  have ord : Ordered τ D := schedule_ordered _ _
  have hr := force (hπ.anti hw) ord J F ∅ (hf.trans hP) (by simp)
  simp only [union_empty] at hr
  obtain ⟨hr',ht⟩ := resampled_order π B F (F ∪ J) σ t
  have hx : x = p := congrArg π (hr.1.symm.trans hr')
  have H := hπ.corrected_share hw he0 heavy ord i J F hn hd hs hf hb
  refine ⟨mem_inter.mpr ⟨has,hiu⟩,?_,hx,?_,?_⟩
  · intro a h
    obtain ⟨hS,hU⟩ := mem_inter.mp h
    rcases mem_insert.mp (ha.1 hS) with h'|h'
    · exact mem_insert.mpr (.inl h')
    · exact mem_insert.mpr (.inr (he ▸ mem_inter.mpr ⟨hP h',hU⟩))
  · exact (ht i).symm.le.trans (H b ⟨le_rfl,hb.le⟩).1
  · intro v hv
    obtain ⟨_,h1,h2⟩ := H v ⟨hv.1,hv.2.trans_eq hx.symm⟩
    refine ⟨fun a h => ?_,?_⟩
    · exact (ite_eq_left h : τ a = t a).symm.le.trans (h1 a h)
    · unfold l
      rw [← ht i,← hx]
      exact h2

/-- E b x is the early cost from b to x. For a fixed forced root p
only the tails of the measure on [l,p] are needed. -/
theorem Roots.corrected_pay_active [Fintype V] (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (he0 : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
    {S : Finset V} (hs : S ∈ T) (ht : S.card < r) (U : Finset V) (L : List V)
    {J : Finset V} (hj : J ⊆ U) {i : V} (hi : i ∈ U \ J) (σ : V → ℝ)
    (E : ℝ → ℝ → ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν] :
    let F := S \ U
    let B := L.filter (fun a => decide (a ∉ U))
    let p := π (forced π F B σ (F ∪ J))
    let l := threshold π σ i (F ∪ J) (outsideOrder F B σ)
    let q := fun t =>
      let τ := resample F σ t
      let D := outsideOrder U L τ
      let b := threshold π τ i J D
      let P := before π τ J b D
      let x := π (run π τ J D)
      if b < x then E b x * C.share T w i P b S else 0
    (∀ b x, 0 < b → x < 1 → b < x → 0 ≤ E b x) →
    (∀ᵐ v ∂ν, v ∈ Set.Icc l p) →
    (∀ b ∈ Set.Ico l p, E b p ≤ ν.real (Set.Icc b p)) →
    Integrable q (iid C.distribution.measure) →
    (∫ t, q t ∂iid C.distribution.measure) ≤
      w S * C.correctedRate (S ∩ U).card l p ν := by
  intro F B p l q hn hν hE hq
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hle : l ≤ p := threshold_le_root (hπ.anti hw) (schedule_ordered _ _) _ _
  have hl : l ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨threshold_pos (fun A => (hπ A).1.1) _ _ _,hle.trans_lt hp.2⟩
  refine C.corrected_trace S U (hw S hs) ht hl hp hle hν hq ?_
  intro t h
  let τ := resample F σ t
  let D := outsideOrder U L τ
  let b := threshold π τ i J D
  let P := before π τ J b D
  let x := π (run π τ J D)
  let k := C.share T w i P b S
  have eq : q t = if b < x then E b x * k else 0 := rfl
  rw [eq] at h ⊢
  split at h
  next hb =>
    have hk := pos_of_mul_pos_right h (hn b x (threshold_pos (fun A => (hπ A).1.1) i J D) (hπ (run π τ J D)).1.2 hb)
    obtain ⟨_,_,hx,hlb,hv⟩ := hπ.corrected_active hw he0 heavy hs U L hj hi σ t hk hb
    refine ⟨b,k,?_,hv⟩
    rw [ite_eq_left hb,show x = p from hx]
    exact mul_le_mul_of_nonneg_right (hE b ⟨hlb,hb.trans_eq hx⟩) hk.le
  next => exact (lt_irrefl _ h).elim

end
section
variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

def CorrectedLimit (C : Clock r) (a : ℕ) {E : ℝ → ℝ → ℝ} (hE : Regular E)
    (H : ℝ → ℝ) (d : ℝ) :=
  ∀ l p p' : ℝ, 0 < l → l ≤ p → ∀ hp : p ∈ Set.Ioo (0:ℝ) 1,
    l ≤ p' → p' ∈ Set.Ioo (0:ℝ) 1 →
    C.correctedRate a l p (hE.measure hp l) + C.lateRate H a p' ≤ d

theorem Roots.corrected_coupled (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (he0 : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
    {S : Finset V} (hs : S ∈ T) (ht : S.card < r) (U : Finset V) (L : List V)
    {J : Finset V} (hj : J ⊆ U) {i : V} (hi : i ∈ U \ J)
    {E : ℝ → ℝ → ℝ} (hE : Regular E) {H : ℝ → ℝ}
    (hn : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H p) {d : ℝ}
    (hd : C.CorrectedLimit (S ∩ U).card hE H d) :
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
  have he := hπ.corrected_pay_active hw he0 heavy hs ht U L hj hi σ E (ν := hE.measure hp l)
    (fun _ _ h1 h2 h3 => hE.nonneg ⟨h1.trans h3,h2⟩ ⟨h1.le,h3.le⟩)
    (ae_restrict_mem measurableSet_Icc) (fun _ h => (hE.tail hp hl.le ⟨h.1,h.2.le⟩).ge) ha
  have hm := hπ.pay_late hw hs U L (insert_subset (mem_sdiff.mp hi).1 hj) σ H hn hb
  have hz := hd l p p' hl hle hp (hπ.common_endpoint hw F J B σ i) (hπ _).1
  exact (add_le_add he hm).trans ((mul_add _ _ _).ge.trans
    (mul_le_mul_of_nonneg_left hz (hw S hs)))

end
end TwoColours.Clock
