module

public import Joined.WindowMerge.ClipBounds

@[expose] public section

open MeasureTheory Set Classical
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem slot_A_bound (S : Set Ω) (i : Fin (n+1)) (F : (Fin (n+1) → Fin 3) → ℝ)
    (Z : Ω → Fin n → StartOneTriple) (s : Ω → ℝ) (a : Ω → Fin 3)
    (hz : Measurable Z) (hs : Measurable s) (ha : Measurable a) :
    ClipBound S (fun p => startATestInSlot i F (Z p) (s p) (a p)) := by
  let r (p : Ω) (j : Fin n) := startOneTripleA (Z p j) (s p)
  have hr : Measurable r := Measurable.of_eval fun j =>
    (actual_A_read_measurable _ _ ((measurable_pi_apply j).comp hz) hs).2
  exact ClipBound.of_finite S (fun x : Fin 3 × (Fin n → Fin 3) => F (i.insertNth x.1 x.2))
    (fun p => (a p,r p)) (ha.prodMk hr)

theorem slot_B_bound (S : Set Ω) (i : Fin (n+1)) (G : (Fin (n+1) → Fin 3) → ℝ)
    (Z : Ω → Fin n → StartOneTriple) (s t : Ω → ℝ) (a : Ω → Fin 3)
    (hz : Measurable Z) (hs : Measurable s) (ht : Measurable t) (ha : Measurable a) :
    ClipBound S (fun p => startBTestInSlot i G (Z p) (t p) (s p) (a p)) := by
  let r (p : Ω) (j : Fin n) := startOneTripleBStrict (s p) (Z p j) (t p)
  have hr : Measurable r := Measurable.of_eval fun j =>
    actual_B_read_measurable _ _ _ ((measurable_pi_apply j).comp hz) hs ht
  exact ClipBound.of_finite S (fun x : Fin 3 × (Fin n → Fin 3) => G (i.insertNth x.1 x.2))
    (fun p => (a p,r p)) (ha.prodMk hr)

theorem mixed_slot_bound (S : Set Ω) (i : Fin (n+1)) (v : Fin 3 → ℝ) (κ : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (G : (Fin (n+1) → Fin 3) → ℝ)
    (Z : Ω → Fin n → StartOneTriple) (s t : Ω → ℝ)
    (hz : Measurable Z) (hs : Measurable s) (ht : Measurable t) :
    ClipBound S (fun p => actualMixedKernelSlot i v κ (t p) A G (Z p) (s p)) := by
  let r (p : Ω) (j : Fin n) := startOneTripleA (Z p j) (s p)
  let u (p : Ω) (j : Fin n) := startOneTripleBStrict (s p) (Z p j) (t p)
  have hr : Measurable r := Measurable.of_eval fun j =>
    (actual_A_read_measurable _ _ ((measurable_pi_apply j).comp hz) hs).2
  have hu : Measurable u := Measurable.of_eval fun j =>
    actual_B_read_measurable _ _ _ ((measurable_pi_apply j).comp hz) hs ht
  let F (x : (Fin n → Fin 3) × (Fin n → Fin 3)) :=
    let U (a : Fin 3) : ℝ := if A (i.insertNth a x.1) then 1 else 0
    let V (a : Fin 3) := G (i.insertNth a x.2)
    (∑ e : StartLetters, κ*max (v (e tripleFirst)-v (e tripleSecond)) 0*
      (U (e tripleFirst)-U (e tripleSecond))*(V (e tripleSecond)-V (e tripleThird))) /
      (Fintype.card StartLetters:ℝ)
  exact ClipBound.of_finite S F (fun p => (r p,u p)) (hr.prodMk hu)

theorem actual_jump_integrable (i : Fin (n+1)) (a b t : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (G : (Fin (n+1) → Fin 3) → ℝ)
    (W : ℝ → ℝ) (hW : Continuous W)
    (ν : Measure (StartOneTriple × (Fin n → StartOneTriple))) [IsFiniteMeasure ν] :
    Integrable (fun q => actualSlotJumpObservable i a b t A G W q.2 q.1) ν := by
  let X := StartOneTriple × (Fin n → StartOneTriple)
  let F (x : Fin (n+1) → Fin 3) : ℝ := if A x then 1 else 0
  let r (p : X) := p.1.2.2
  let j (p : X) := p.1.2.1
  let e (k : Fin 3) (p : X) := p.1.1 k
  have hr : Measurable r := measurable_fst.snd.snd
  have hj : Measurable j := measurable_fst.snd.fst
  have he (k) : Measurable (e k) :=
    (measurable_of_finite (fun y : StartLetters => y k)).comp measurable_fst.fst
  let H (s : X → ℝ) (c d f : Fin 3) (p : X) :=
    W (s p)*startATestInSlot i F p.2 (s p) (e c p)*
      (startBTestInSlot i G p.2 t (s p) (e d p)-startBTestInSlot i G p.2 t (s p) (e f p))
  have hH (S : Set X) (s : X → ℝ) (hs : Measurable s) (h : ∀ p ∈ S, s p ∈ Icc a b)
      (c d f : Fin 3) : ClipBound S (H s c d f) :=
    ((ClipBound.continuous_read S a b W hW s hs h).mul
      (slot_A_bound S i F Prod.snd s _ measurable_snd hs (he c))).mul
      ((slot_B_bound S i G Prod.snd s (fun _ => t) _ measurable_snd hs measurable_const (he d)).sub
        (slot_B_bound S i G Prod.snd s (fun _ => t) _ measurable_snd hs measurable_const (he f)))
  let P (k : Fin 3) := {p : X | j p = k}
  have hp (k) : MeasurableSet (P k) := measurableSet_eq_fun hj measurable_const
  let fr (p : X) := (Ioc a b).indicator (fun y => W y*startATestInSlot i F p.2 y (e 1 p)*
      (startBTestInSlot i G p.2 t y (e 0 p)-startBTestInSlot i G p.2 t y (e 1 p))) (r p)
  let gr (p : X) := (Ioc (a+t) (b+t)).indicator (fun y => W (y-t)*startATestInSlot i F p.2 (y-t) (e 0 p)*
      (startBTestInSlot i G p.2 t (y-t) (e 2 p)-startBTestInSlot i G p.2 t (y-t) (e 1 p))) (r p)
  have hf : ClipBound (univ ∩ P 1) fr := by
    have heq : fr = (r ⁻¹' Ioc a b).indicator (H r 1 0 1) := by
      funext p
      simp only [fr,H,indicator,mem_preimage]
    rw [heq]
    exact ClipBound.indicator _ (hr measurableSet_Ioc) (hH (univ ∩ P 1 ∩ r ⁻¹' Ioc a b) r hr
      (fun _ h => Ioc_subset_Icc_self h.2) _ _ _)
  have hg : ClipBound (univ ∩ P 2) gr := by
    have heq : gr = (r ⁻¹' Ioc (a+t) (b+t)).indicator (H (fun p => r p-t) 0 2 1) := by
      funext p
      simp only [gr,H,indicator,mem_preimage]
    rw [heq]
    refine ClipBound.indicator _ (hr measurableSet_Ioc)
      (hH _ _ (hr.sub measurable_const) ?_ _ _ _)
    intro p h
    have ht : r p ∈ Ioc (a+t) (b+t) := h.2
    change r p-t ∈ Icc a b
    constructor <;> linarith [ht.1,ht.2]
  have h₀ : ClipBound (univ : Set X) (fun _ => (0:ℝ)) :=
    ⟨measurable_const,0,le_rfl,fun _ _ => by simp⟩
  exact (ClipBound.ite (fun p => j p = 1) (hp 1) hf
    (ClipBound.ite (fun p => j p = 2) (hp 2) hg h₀)).all_integrable ν
end
end WindowMerge
