module

public import Joined.WindowPair.Experiment

@[expose] public section

/-! Measurability and bounds of the functions of a trial. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

attribute [local irreducible] pathAt pathMid

variable {d k N : ℕ} {l R : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}

theorem marks_measurable {ι : Type*} (j : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (hj : Measurable j) :
    Measurable fun (x : ι → (ℝ × ℝ) × (ℝ × ℝ)) i => j (x i) :=
  Measurable.of_eval fun i => hj.comp (measurable_pi_apply i)

theorem state_prod_measurable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (F : PState d k N l → β → γ)
    (h : ∀ r, Measurable fun z : (ContinuousPoolSlots d r.1 → (ℝ × ℝ) × (ℝ × ℝ)) × β =>
      F ⟨r,z.1⟩ z.2) : Measurable fun z : PState d k N l × β => F z.1 z.2 :=
  sigma_prod_measurable (F := fun z : PState d k N l × β => F z.1 z.2) h

theorem read_measurable {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {F : PState d k N l → β → γ}
    (hF : Measurable fun z : PState d k N l × β => F z.1 z.2) {x : Ω → PState d k N l}
    {s : Ω → β} (hx : Measurable x) (hs : Measurable s) : Measurable fun ω => F (x ω) (s ω) :=
  hF.comp (hx.prodMk hs)

theorem stateA_measurable' :
    Measurable fun z : PState d k N l × ℝ => stateA z.1 z.2 := by
  refine state_prod_measurable (fun x s => stateA x s) fun r => ?_
  have hx : Measurable fun z : (ContinuousPoolSlots d r.1 → (ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      fun i => (z.1 i).1 := (marks_measurable Prod.fst measurable_fst).comp measurable_fst
  exact pathAt_measurable (rowA d k) aPos bPos r.2 hx measurable_snd

theorem stateU_measurable' :
    Measurable fun z : PState d k N l × ℝ => stateU z.1 z.2 := by
  refine state_prod_measurable (fun x s => stateU x s) fun r => ?_
  have hx : Measurable fun z : (ContinuousPoolSlots d r.1 → (ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      fun i => (z.1 i).2 := (marks_measurable Prod.snd measurable_snd).comp measurable_fst
  exact pathAt_measurable (rowA d k ∪ rowB d k) bPos oPos r.2 hx measurable_snd

theorem stateB_measurable' :
    Measurable fun z : PState d k N l × (ℝ × ℝ) => stateB z.1 z.2.1 z.2.2 := by
  refine state_prod_measurable (fun x (s : ℝ × ℝ) => stateB x s.1 s.2) fun r => ?_
  have hx : Measurable fun z : (ContinuousPoolSlots d r.1 → (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      z.1 := measurable_fst
  exact pathMid_measurable (rowB d k) aPos bPos oPos r.2 hx
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

section
variable {Ω : Type*} [MeasurableSpace Ω] {x : Ω → PState d k N l} {s z : Ω → ℝ}

theorem stateA_measurable (hx : Measurable x) (hs : Measurable s) :
    Measurable fun ω => stateA (x ω) (s ω) :=
  read_measurable (F := stateA) stateA_measurable' hx hs

theorem stateU_measurable (hx : Measurable x) (hs : Measurable s) :
    Measurable fun ω => stateU (x ω) (s ω) :=
  read_measurable (F := stateU) stateU_measurable' hx hs

theorem stateB_measurable (hx : Measurable x) (hs : Measurable s) (hz : Measurable z) :
    Measurable fun ω => stateB (x ω) (s ω) (z ω) :=
  read_measurable (F := fun x (s : ℝ × ℝ) => stateB x s.1 s.2) stateB_measurable' hx
    (hs.prodMk hz)
end

theorem stateA_left (x : PState d k N l) : LeftCont (stateA x) := pathAt_left _ _ _ _ _

theorem stateU_left (x : PState d k N l) : LeftCont (stateU x) := pathAt_left _ _ _ _ _

theorem stateB_left (x : PState d k N l) (s : ℝ) : LeftCont fun t => stateB x s (s+t) :=
  pathMid_left _ _ _ _ _ _ _

theorem cutA_measurable (hR : 0 ≤ R) : Measurable (cutA (d := d) (k := k) (l := l) R f) :=
  cutoff_measurable hR f (measurable_fst.comp measurable_snd)
    (fun _ => stateA_measurable measurable_fst measurable_const) fun ω => stateA_left ω.1

theorem cutB_measurable (hR : 0 ≤ R) {s : Trial d k N l → ℝ} (hs : Measurable s) :
    Measurable fun ω => cutB R f ω (s ω) :=
  cutoff_measurable hR f (measurable_snd.comp measurable_snd)
    (fun t => stateB_measurable measurable_fst hs (hs.add_const t)) fun ω => stateB_left ω.1 _

theorem setScore_measurable (v : Fin N → ℝ) : Measurable (setScore v) := measurable_of_finite _

theorem trialSum_measurable (hR : 0 ≤ R) :
    Measurable (trialSum (d := d) (k := k) (l := l) R f) :=
  (cutA_measurable hR).add (cutB_measurable hR (cutA_measurable hR))

theorem trialZ_measurable (hR : 0 ≤ R) :
    Measurable (trialZ (d := d) (k := k) (l := l) R f v) :=
  (cutA_measurable hR).sub ((setScore_measurable v).comp
    (stateA_measurable measurable_fst measurable_const))

theorem trialZB_measurable (hR : 0 ≤ R) {s : Trial d k N l → ℝ} (hs : Measurable s) :
    Measurable fun ω => trialZB R f v ω (s ω) :=
  (cutB_measurable hR hs).sub ((setScore_measurable v).comp
    (stateB_measurable measurable_fst hs hs))

theorem trialU_measurable : Measurable (trialU (d := d) (k := k) (N := N) (l := l) R) := by
  refine Measurable.prodMk ?_ (Measurable.of_eval fun z =>
    stateU_measurable measurable_fst measurable_const)
  have h : Measurable fun x : PState d k N l => x.1.1 :=
    state_measurable (F := fun x : PState d k N l => x.1.1) fun r => by
      change Measurable fun _ => r.1
      exact measurable_const
  exact h.comp measurable_fst

theorem scoreU_measurable (hR : 0 ≤ R) : Measurable (scoreU (l := l) hR v) :=
  (setScore_measurable v).comp ((measurable_pi_apply _).comp measurable_snd)

section Bounds
variable {τ : ℝ}

theorem setScore_le (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) (X : Finset (Fin N)) :
    |setScore v X| ≤ N*τ := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ τ fun x _ => hv x).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hτ
  exact_mod_cast (card_le_univ X).trans_eq (Fintype.card_fin N)

theorem cutA_le (hR : 0 ≤ R) (ω : Trial d k N l) : |cutA R f ω| ≤ R :=
  abs_le.mpr (cutoff_mem hR _ _ _)

theorem cutB_le (hR : 0 ≤ R) (ω : Trial d k N l) (s : ℝ) : |cutB R f ω s| ≤ R :=
  abs_le.mpr (cutoff_mem hR _ _ _)

theorem trialSum_le (hR : 0 ≤ R) (ω : Trial d k N l) : |trialSum R f ω| ≤ 2*R :=
  (abs_add_le _ _).trans (by linarith [cutA_le (f := f) hR ω,cutB_le (f := f) hR ω (cutA R f ω)])

theorem trialZ_le (hR : 0 ≤ R) (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) (ω : Trial d k N l) :
    |trialZ R f v ω| ≤ R+N*τ :=
  (abs_sub _ _).trans (add_le_add (cutA_le hR ω) (setScore_le hv hτ _))

theorem trialZB_le (hR : 0 ≤ R) (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) (ω : Trial d k N l) (s : ℝ) :
    |trialZB R f v ω s| ≤ R+N*τ :=
  (abs_sub _ _).trans (add_le_add (cutB_le hR ω s) (setScore_le hv hτ _))
end Bounds
end WindowPair
