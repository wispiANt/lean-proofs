module

public import Joined.WindowPair.PairCounts

@[expose] public section

/-! At time zero the cutoff and the score of the row `B` have the joint law of those of `A`. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

section Row
variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- A function of the cutoff and of the score at time zero, for the private variable `θ`. -/
noncomputable def rowK (S : Finset P) (p q : ι → P) (R : ℝ) (f : Finset (Fin N) → ℝ)
    (v : Fin N → ℝ) (K : ℝ × ℝ → ℝ) (e : P ≃ Fin N) (x : ι → ℝ × ℝ) (θ : ℝ) : ℝ :=
  K (cutoff R f θ (pathAt S p q e x),setScore v (pathAt S p q e x 0))

variable {S : Finset P} {p q : ι → P} {R τ D : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}
  {K : ℝ × ℝ → ℝ}

theorem rowK_measurable (hR : 0 ≤ R) (hK : Measurable K) (e : P ≃ Fin N) :
    Measurable fun z : (ι → ℝ × ℝ) × ℝ => rowK S p q R f v K e z.1 z.2 := by
  refine hK.comp (Measurable.prodMk ?_ ((setScore_measurable v).comp
    (pathAt_measurable S p q e measurable_fst measurable_const)))
  exact cutoff_measurable hR f measurable_snd
    (fun s => pathAt_measurable S p q e measurable_fst measurable_const)
    fun z => pathAt_left S p q e z.1

theorem rowK_le (hR : 0 ≤ R) (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ)
    (hD : ∀ a b, |a| ≤ R → |b| ≤ N*τ → |K (a,b)| ≤ D) (e : P ≃ Fin N) (x : ι → ℝ × ℝ) (θ : ℝ) :
    |rowK S p q R f v K e x θ| ≤ D :=
  hD _ _ (abs_le.mpr (cutoff_mem hR _ _ _)) (setScore_le hv hτ _)
end Row

section
attribute [local irreducible] pathAt pathMid markLaw

variable {d k N : ℕ} {l R u κ τ : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}

theorem rowK_rotate {J : Finset (Fin d)} (K : ℝ × ℝ → ℝ) (e : PPos d k ≃ Fin N)
    (x : J → ℝ × ℝ) (θ : ℝ) :
    rowK (rowB d k) bPos oPos R f v K ((rotate d k).trans e) x θ =
      rowK (rowA d k) aPos bPos R f v K e x θ := by
  unfold rowK
  rw [funext (pathB_rotate e x)]

theorem readA_eq (K : ℝ × ℝ → ℝ) (x : PState d k N l) (θ : ℝ × ℝ) :
    K (cutA R f (x,θ),setScore v (stateA x 0)) =
      rowK (rowA d k) aPos bPos R f v K x.1.2 (marks₁ x.2) θ.1 := by
  unfold rowK; rfl

theorem readB_eq (K : ℝ × ℝ → ℝ) {x : PState d k N l} (hx : StateGood v u x) (hu : 0 ≤ u)
    (θ : ℝ × ℝ) : K (cutB R f (x,θ) 0,setScore v (stateB x 0 0)) =
      rowK (rowB d k) bPos oPos R f v K x.1.2 (marks₂ x.2) θ.2 := by
  unfold rowK cutB
  simp only [hx.stateB_zero hu,zero_add]
  rfl

/-- The joint law of `(Q⁰,V(B))` is that of `(T,V(A))`. -/
theorem law_swap (h : PairWindow d k N v κ τ l R u) {K : ℝ × ℝ → ℝ} (hK : Measurable K) {D : ℝ}
    (hD : ∀ a b, |a| ≤ R → |b| ≤ N*τ → |K (a,b)| ≤ D) :
    (∫ ω, K (cutB R f ω 0,setScore v (stateB ω.1 0 0)) ∂trialLaw d k v κ l u) =
      ∫ ω, K (cutA R f ω,setScore v (stateA ω.1 0)) ∂trialLaw d k v κ l u := by
  have mA : Measurable fun ω : Trial d k N l => K (cutA R f ω,setScore v (stateA ω.1 0)) :=
    hK.comp ((cutA_measurable h.R0).prodMk ((setScore_measurable v).comp
      (stateA_measurable measurable_fst measurable_const)))
  have mB : Measurable fun ω : Trial d k N l => K (cutB R f ω 0,setScore v (stateB ω.1 0 0)) :=
    hK.comp ((cutB_measurable h.R0 measurable_const).prodMk ((setScore_measurable v).comp
      (stateB_measurable measurable_fst measurable_const measurable_const)))
  rw [trial_integral h mA (D := D) fun ω => hD _ _ (cutA_le h.R0 ω) (setScore_le h.hv h.τ0.le _),
    trial_integral h mB (D := D) fun ω => hD _ _ (cutB_le h.R0 ω 0) (setScore_le h.hv h.τ0.le _)]
  have e₁ (x : PState d k N l) : (∫ θ, K (cutA R f (x,θ),setScore v (stateA x 0)) ∂coinLaw.prod coinLaw) =
      ∫ θ, rowK (rowA d k) aPos bPos R f v K x.1.2 (marks₁ x.2) θ ∂coinLaw := by
    simp only [readA_eq]
    rw [integral_fun_fst (fun θ => rowK (rowA d k) aPos bPos R f v K x.1.2 (marks₁ x.2) θ)]
    simp
  have e₂ : ∀ᵐ x : PState d k N l ∂continuousResetMergeLaw v κ l u,
      (∫ θ, K (cutB R f (x,θ) 0,setScore v (stateB x 0 0)) ∂coinLaw.prod coinLaw) =
        ∫ θ, rowK (rowB d k) bPos oPos R f v K x.1.2 (marks₂ x.2) θ ∂coinLaw := by
    filter_upwards [state_good h.κ0.le h.u0.le h.hv h.clip] with x hx
    simp only [readB_eq K hx h.u0.le]
    rw [integral_fun_snd (fun θ => rowK (rowB d k) bPos oPos R f v K x.1.2 (marks₂ x.2) θ)]
    simp
  rw [integral_congr_ae e₂]
  simp only [e₁]
  have mm {S : Finset (PPos d k)} {J : Finset (Fin d)} {p q : J → PPos d k} (e : PPos d k ≃ Fin N) :
      Measurable fun x => ∫ θ, rowK S p q R f v K e x θ ∂coinLaw :=
    (rowK_measurable h.R0 hK e).stronglyMeasurable.integral_prod_right'.measurable
  have bb {S : Finset (PPos d k)} {J : Finset (Fin d)} {p q : J → PPos d k} (e : PPos d k ≃ Fin N)
      (x : J → ℝ × ℝ) : |∫ θ, rowK S p q R f v K e x θ ∂coinLaw| ≤ D :=
    mean_le_of_abs fun θ => rowK_le h.R0 h.hv h.τ0.le hD e x θ
  refine (state_mean₂ h (fun J e x => ∫ θ, rowK (rowB d k) bPos oPos R f v K e x θ ∂coinLaw)
    (fun _ e => mm e) fun _ e x => bb e x).trans ?_
  refine Eq.trans ?_ (state_mean₁ h (fun J e x => ∫ θ, rowK (rowA d k) aPos bPos R f v K e x θ ∂coinLaw)
    (fun _ e => mm e) fun _ e x => bb e x).symm
  refine sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) ?_
  exact mean_rotate (J := slotSet d (range n.val)) (edgeLaw v κ u)
    (F := fun e x => ∫ θ, rowK (rowA d k) aPos bPos R f v K e x θ ∂coinLaw)
    (G := fun e x => ∫ θ, rowK (rowB d k) bPos oPos R f v K e x θ ∂coinLaw)
    fun e x => by simp only [rowK_rotate]
end
end WindowPair
