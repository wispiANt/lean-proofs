module

public import Joined.WindowPair.Cell
public import Joined.WindowPair.CutPart
public import Joined.WindowPair.Mesh
public import Joined.WindowPair.PathMoment
public import Joined.WindowPair.RowMono

@[expose] public section

/-! The functions of the claim in 17.1: what is seen of `A` from one side of a cell, and the
relative path of `B`. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology ENNReal

attribute [local instance] finsetMeasurable

variable {d k N : ℕ} {l R u κ τ : ℝ} {v : Fin N → ℝ} {f : Finset (Fin N) → ℝ}

theorem score_measurable {I : Set ℝ} (t : I) : Measurable fun z : ℝ × (I → Finset (Fin N)) =>
    setScore v (z.2 t) :=
  (setScore_measurable v).comp ((measurable_pi_apply t).comp measurable_snd)

theorem good_ae (h : PairWindow d k N v κ τ l R u) :
    ∀ᵐ ω ∂trialLaw d k v κ l u, StateGood v u ω.1 := by
  have := h.probState
  exact (measurePreserving_fst (μ := continuousResetMergeLaw (K := d) (A := Fin 0)
    (B := Fin 0) (O := Fin k) v κ l u) (ν := coinLaw.prod coinLaw)).quasiMeasurePreserving.ae
      (state_good h.κ0.le h.u0.le h.hv h.clip)

section Sees
variable {P : Measure (Trial d k N l)} {I : Set ℝ}

theorem Sees.sum {ι : Type*} (S : Finset ι) {φ : ι → Trial d k N l → ℝ}
    (h : ∀ i ∈ S, Sees P I (φ i)) : Sees P I fun ω => ∑ i ∈ S, φ i ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Sees.const (P := P) (I := I) 0
  | insert i S hi ih =>
    have h₁ := (h i (mem_insert_self _ _)).sub (((Sees.const (P := P) (I := I) 0)).sub
      (ih fun j hj => h j (mem_insert_of_mem hj)))
    refine h₁.congr (Eventually.of_forall fun ω => ?_)
    change ∑ i ∈ insert i S, φ i ω = _
    rw [sum_insert hi]; ring

theorem sees_score (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) {t : ℝ} (ht : t ∈ I) :
    Sees P I fun ω => setScore v (stateA ω.1 t) :=
  ⟨fun _ y => setScore v (y.2 ⟨t,ht⟩),fun _ => score_measurable _,
    ⟨N*τ,fun _ _ => setScore_le hv hτ _⟩,Eventually.of_forall fun _ => rfl⟩

/-- `g(max(b,T))` sees `A` from `b` on. -/
theorem sees_max {b : ℝ} (hb : b ∈ Set.Icc (-R) R) {g : ℝ → ℝ} (hg : Measurable g) {D : ℝ}
    (hD : ∀ x ∈ Set.Icc (-R) R, |g x| ≤ D) :
    Sees P (Set.Icc b R) fun ω => g (max b (cutA R f ω)) :=
  ⟨fun _ y => g (cutOn b R f y.1 y.2),fun _ => hg.comp (cutOn_measurable hb.2 f),
    ⟨D,fun _ y => hD _ ⟨hb.1.trans (cutOn_mem hb.2 _).1,(cutOn_mem hb.2 _).2⟩⟩,
    Eventually.of_forall fun ω => by
      have := cutOn_top (f := f) (θ := ω.2.1) hb (stateA_left ω.1)
      exact congrArg g this.symm⟩

/-- `b ≤ T` sees `A` from `b` on. -/
theorem sees_ge {b : ℝ} (hb : b ∈ Set.Icc (-R) R) (hb' : -R < b) :
    Sees P (Set.Icc b R) fun ω => if b ≤ cutA R f ω then (1:ℝ) else 0 := by
  classical
  have hbI : b ∈ Set.Icc b R := ⟨le_rfl,hb.2⟩
  refine ⟨fun _ y => if y.1 ≤ f (y.2 ⟨b,hbI⟩) ∨ b < cutOn b R f y.1 y.2 then (1:ℝ) else 0,
    fun _ => ?_,⟨1,fun _ y => by dsimp only; split_ifs <;> simp⟩,Eventually.of_forall fun ω => ?_⟩
  · have m₁ : MeasurableSet {y : ℝ × (Set.Icc b R → Finset (Fin N)) | y.1 ≤ f (y.2 ⟨b,hbI⟩)} :=
      measurableSet_le measurable_fst ((measurable_of_finite f).comp
        ((measurable_pi_apply _).comp measurable_snd))
    have m₂ : MeasurableSet {y : ℝ × (Set.Icc b R → Finset (Fin N)) | b < cutOn b R f y.1 y.2} :=
      measurableSet_lt measurable_const (cutOn_measurable hb.2 f)
    exact Measurable.ite (m₁.union m₂) measurable_const measurable_const
  · have := le_cutoff_iff (f := f) (θ := ω.2.1) hb hb' (stateA_left ω.1)
    change (if b ≤ cutoff R f ω.2.1 (stateA ω.1) then (1:ℝ) else 0) = _
    simp only [this]
    rfl

/-- `g(min(a,T))` sees `A` up to `a`. -/
theorem sees_min (h : PairWindow d k N v κ τ l R u) (hf : ShiftUp d v f) {a : ℝ}
    (ha : a ∈ Set.Icc (-R) R) {g : ℝ → ℝ} (hg : Measurable g) {D : ℝ}
    (hD : ∀ x ∈ Set.Icc (-R) R, |g x| ≤ D) :
    Sees (trialLaw d k v κ l u) (Set.Icc (-R) a) fun ω => g (min a (cutA R f ω)) := by
  have hRu : R ≤ u := by have := h.R0; have := h.Ru; linarith
  refine ⟨fun _ y => g (cutOn (-R) a f y.1 y.2),fun _ => hg.comp (cutOn_measurable ha.1 f),
    ⟨D,fun _ y => hD _ ⟨(cutOn_mem ha.1 _).1,(cutOn_mem ha.1 _).2.trans ha.2⟩⟩,?_⟩
  filter_upwards [good_ae h] with ω hω
  have := cutOn_low (f := f) (θ := ω.2.1) ha (stateA_left ω.1) fun s hs s' hs' hle =>
    hω.monoA hf ((abs_le.mpr hs).trans hRu) ((abs_le.mpr hs').trans hRu) hle
  exact congrArg g this.symm
end Sees

/-- `K(Q^s,V_B^s)`. -/
noncomputable def relK (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ) (K : ℝ × ℝ → ℝ) (s : ℝ)
    (ω : Trial d k N l) : ℝ := K (cutB R f ω s,setScore v (stateB ω.1 s s))

theorem relK_relative (h : PairWindow d k N v κ τ l R u) {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    {D : ℝ} (hD : ∀ a b, |a| ≤ R → |b| ≤ N*τ → |K (a,b)| ≤ D) {P : Measure (Trial d k N l)} :
    Relative P R (relK R f v K) := by
  have hR := h.R0
  have hR' : -R ≤ R := by linarith
  have h₀ : (0:ℝ) ∈ Set.Icc (-R) R := ⟨by linarith,hR⟩
  refine ⟨fun _ y => K (cutOn (-R) R f y.1 y.2,setScore v (y.2 ⟨0,h₀⟩)),
    fun _ => hK.comp ((cutOn_measurable hR' f).prodMk (score_measurable _)),
    ⟨D,fun _ y => hD _ _ (abs_le.mpr (cutOn_mem hR' _)) (setScore_le h.hv h.τ0.le _)⟩,
    fun s _ => Eventually.of_forall fun ω => ?_⟩
  have h₁ := cutOn_top (f := f) (θ := ω.2.2) (a := -R) (R := R) ⟨le_rfl,hR'⟩ (stateB_left ω.1 s)
  rw [max_eq_right (cutoff_mem hR _ _ _).1] at h₁
  unfold relK cutB
  rw [← h₁]
  refine congrArg K (Prod.ext rfl ?_)
  change setScore v (stateB ω.1 s s) = setScore v (stateB ω.1 s (s+0))
  rw [add_zero]

theorem relK_measurable (hR : 0 ≤ R) {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    {s : Trial d k N l → ℝ} (hs : Measurable s) : Measurable fun ω => relK R f v K (s ω) ω :=
  hK.comp ((cutB_measurable hR hs).prodMk ((setScore_measurable v).comp
    (stateB_measurable measurable_fst hs hs)))

theorem relK_le (h : PairWindow d k N v κ τ l R u) {K : ℝ × ℝ → ℝ}
    {D : ℝ} (hD : ∀ a b, |a| ≤ R → |b| ≤ N*τ → |K (a,b)| ≤ D) (s : ℝ) (ω : Trial d k N l) :
    |relK R f v K s ω| ≤ D := hD _ _ (cutB_le h.R0 ω s) (setScore_le h.hv h.τ0.le _)

/-- `s ↦ K(Q^s,V_B^s)` is left continuous. -/
theorem relK_left (h : PairWindow d k N v κ τ l R u) (hf : ShiftUp d v f) {K : ℝ × ℝ → ℝ}
    (hK : Continuous K) {ω : Trial d k N l} (hω : StateGood v u ω.1) {t : ℝ}
    (ht : t ∈ Set.Icc (-R) R) :
    ContinuousWithinAt (fun s => relK R f v K s ω) (Set.Icc (-R) t) t := by
  have hR := h.R0
  have hu := h.Ru
  have hsub : 𝓝[Set.Icc (-R) t] t ≤ 𝓝[≤] t := nhdsWithin_mono t Set.Icc_subset_Iic_self
  have e₁ : ∀ᶠ s in 𝓝[Set.Icc (-R) t] t, ∀ z, stateB ω.1 s z = stateB ω.1 t z := by
    filter_upwards [hsub (movedSlots_left (fun i => (ω.1.2 i).1) t)] with s hs z
    simp only [stateB,pathMid,hs]
  have e₂ : ∀ᶠ s in 𝓝[Set.Icc (-R) t] t, stateB ω.1 t s = stateB ω.1 t t := by
    filter_upwards [hsub (movedSlots_left (fun i => (ω.1.2 i).2) t)] with s hs
    simp only [stateB,pathMid,hs]
  have e₃ : ∀ᶠ s in 𝓝[Set.Icc (-R) t] t, |cutB R f ω s-cutB R f ω t| ≤ t-s := by
    filter_upwards [e₁,self_mem_nhdsWithin] with s hs hs'
    unfold cutB
    simp only [hs]
    refine cutoff_shift hR hs'.2 fun z hz z' hz' hle => hω.monoB hf
      ((abs_le.mpr ht).trans (by linarith)) (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) hle <;>
      linarith [hz.1,hz.2,hz'.1,hz'.2,hs'.1,hs'.2,ht.1,ht.2]
  have l₁ : Tendsto (fun s => cutB R f ω s) (𝓝[Set.Icc (-R) t] t) (𝓝 (cutB R f ω t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun s => t-s) ?_ ?_
    · filter_upwards [e₃] with s hs; rwa [Real.dist_eq]
    · have : Tendsto (fun s : ℝ => t-s) (𝓝 t) (𝓝 (t-t)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
  have l₂ : Tendsto (fun s => setScore v (stateB ω.1 s s)) (𝓝[Set.Icc (-R) t] t)
      (𝓝 (setScore v (stateB ω.1 t t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [e₁,e₂] with s h₁ h₂
    rw [h₁,h₂]
  exact (hK.tendsto _).comp (l₁.prodMk_nhds l₂)

theorem relK_mesh (h : PairWindow d k N v κ τ l R u) (hR : 0 < R) (hf : ShiftUp d v f)
    {K : ℝ × ℝ → ℝ} (hK : Continuous K) {D : ℝ}
    (hD : ∀ a b, |a| ≤ R → |b| ≤ N*τ → |K (a,b)| ≤ D) :
    MeshData (trialLaw d k v κ l u) (cutA R f) (relK R f v K) R D :=
  ⟨hR,cutA_measurable hR.le,fun ω => cutA_le hR.le ω,
    fun s => relK_measurable hR.le hK.measurable (measurable_const (a := s)),relK_le h hD,by
      filter_upwards [good_ae h] with ω hω
      exact relK_left h hf hK hω (abs_le.mp (cutA_le hR.le ω))⟩

end WindowPair
