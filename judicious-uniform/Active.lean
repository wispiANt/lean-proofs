module

public import Payment
public import TraceRun

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

lemma resampled_order (π : Finset V → ℝ) (L : List V) (F J : Finset V) (σ t : V → ℝ) :
    let τ := resample F σ t
    let D := (schedule τ L).filter (fun a => decide (a ∉ F))
    let B := outsideOrder F L σ
    run π τ J D = run π σ J B ∧ ∀ i, threshold π τ i J D = threshold π σ i J B := by
  intro τ D B
  have h (a : V) (ha : a ∈ L.filter (fun i => decide (i ∉ F))) : τ a = σ a :=
    ite_eq_right (of_decide_eq_true (List.mem_filter.mp ha).2)
  unfold D
  rw [schedule_filter,schedule_congr _ h]
  exact outside π _ (fun a ha => h a ((schedule_mem _ _ _).mp ha)) J

theorem Roots.active (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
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
      ∀ v ∈ Set.Icc b p, t ∈ byTime F v ∧ k ≤ C.coeff w S v / (C.β l - C.β p) := by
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
  have H := hπ.forced_share hw ord i J F hn hd hs hf hb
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
theorem Roots.pay_active [Fintype V] (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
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
      w S * C.earlyRate (S ∩ U).card l p ν := by
  intro F B p l q hn hν hE hq
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hle : l ≤ p := threshold_le_root (hπ.anti hw) (schedule_ordered _ _) _ _
  have hl : l ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨threshold_pos (fun A => (hπ A).1.1) _ _ _,hle.trans_lt hp.2⟩
  refine C.pay_trace S U (hw S hs) ht hl hp hle hν hq ?_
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
    obtain ⟨_,_,hx,hlb,hv⟩ := hπ.active hw hs U L hj hi σ t hk hb
    refine ⟨b,k,?_,hv⟩
    rw [ite_eq_left hb,show x = p from hx]
    exact mul_le_mul_of_nonneg_right (hE b ⟨hlb,hb.trans_eq hx⟩) hk.le
  next => exact (lt_irrefl _ h).elim

end TwoColours.Clock
