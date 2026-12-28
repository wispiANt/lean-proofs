module

public import Joined.WindowPair.PairLemma

@[expose] public section

/-! The integrals of a trial as sums over the counts, and `EZ'² = EZ²`. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable
attribute [local irreducible] pathAt rowZ rowZ₀

variable {d k N : ℕ} {l R u κ τ : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}

theorem marks₁_mean (h : PairWindow d k N v κ τ l R u) {J : Finset (Fin d)}
    (e : PPos d k ≃ Fin N) {K : (J → ℝ × ℝ) → ℝ} (hK : Measurable K) :
    (∫ x, K (marks₁ x) ∂markLaw v κ u e) =
      ∫ x, K x ∂Measure.pi fun i : J => edgeLaw v κ u (e (aPos i)) (e (bPos i)) := by
  have hm := triple_marginals (v := v) h.κ0.le h.u0.le h.hv h.clip
  have hp := triple_probability (v := v) h.κ0.le h.u0.le h.hv h.clip
  have hE (i : J) : IsProbabilityMeasure (edgeLaw v κ u (e (aPos i)) (e (bPos i))) := by
    rw [← (hm _ _ (e (oPos i))).1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have m : MeasurePreserving (marks₁ (J := J)) (markLaw v κ u e)
      (Measure.pi fun i : J => edgeLaw v κ u (e (aPos i)) (e (bPos i))) :=
    measurePreserving_pi _ _ fun i => ⟨measurable_fst,(hm _ _ _).1⟩
  rw [← m.map_eq,integral_map m.measurable.aemeasurable hK.aestronglyMeasurable]

theorem marks₂_mean (h : PairWindow d k N v κ τ l R u) {J : Finset (Fin d)}
    (e : PPos d k ≃ Fin N) {K : (J → ℝ × ℝ) → ℝ} (hK : Measurable K) :
    (∫ x, K (marks₂ x) ∂markLaw v κ u e) =
      ∫ x, K x ∂Measure.pi fun i : J => edgeLaw v κ u (e (bPos i)) (e (oPos i)) := by
  have hm := triple_marginals (v := v) h.κ0.le h.u0.le h.hv h.clip
  have hp := triple_probability (v := v) h.κ0.le h.u0.le h.hv h.clip
  have hE (i : J) : IsProbabilityMeasure (edgeLaw v κ u (e (bPos i)) (e (oPos i))) := by
    rw [← (hm (e (aPos i)) _ _).2]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have m : MeasurePreserving (marks₂ (J := J)) (markLaw v κ u e)
      (Measure.pi fun i : J => edgeLaw v κ u (e (bPos i)) (e (oPos i))) :=
    measurePreserving_pi _ _ fun i => ⟨measurable_snd,(hm _ _ _).2⟩
  rw [← m.map_eq,integral_map m.measurable.aemeasurable hK.aestronglyMeasurable]

/-- The mean of a function of the order and the first marks. -/
theorem state_mean₁ (h : PairWindow d k N v κ τ l R u)
    (K : ∀ J : Finset (Fin d), (PPos d k ≃ Fin N) → (J → ℝ × ℝ) → ℝ)
    (hK : ∀ J e, Measurable (K J e)) {D : ℝ} (hD : ∀ J e x, |K J e x| ≤ D) :
    (∫ x : PState d k N l, K (slotSet d (range x.1.1.val)) x.1.2 (marks₁ x.2) ∂continuousResetMergeLaw v κ l u) =
      ∑ n, resetCountMass l n*av fun e : PPos d k ≃ Fin N =>
        ∫ x, K (slotSet d (range n.val)) e x
          ∂Measure.pi fun i => edgeLaw v κ u (e (aPos i)) (e (bPos i)) := by
  let F (x : PState d k N l) : ℝ := K (slotSet d (range x.1.1.val)) x.1.2 (marks₁ x.2)
  have hr (r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l) :
      Measurable fun y => F ⟨r,y⟩ := by
    have h₁ : Measurable (marks₁ (J := slotSet d (range r.1.val))) := marks₁_measurable
    exact Measurable.comp (g := K (slotSet d (range r.1.val)) r.2) (hK _ _) h₁
  have hm : Measurable F := state_measurable hr
  have hF (x) : |F x| ≤ D := hD _ _ _
  refine (state_integral (F := F) h.l0 h.κ0.le h.u0.le h.hv h.clip hm hF).trans ?_
  refine sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) (av_congr fun e => ?_)
  exact marks₁_mean h (J := slotSet d (range n.val)) e (K := K _ e) (hK _ e)

/-- The mean of a function of the order and the second marks. -/
theorem state_mean₂ (h : PairWindow d k N v κ τ l R u)
    (K : ∀ J : Finset (Fin d), (PPos d k ≃ Fin N) → (J → ℝ × ℝ) → ℝ)
    (hK : ∀ J e, Measurable (K J e)) {D : ℝ} (hD : ∀ J e x, |K J e x| ≤ D) :
    (∫ x : PState d k N l, K (slotSet d (range x.1.1.val)) x.1.2 (marks₂ x.2) ∂continuousResetMergeLaw v κ l u) =
      ∑ n, resetCountMass l n*av fun e : PPos d k ≃ Fin N =>
        ∫ x, K (slotSet d (range n.val)) e x
          ∂Measure.pi fun i => edgeLaw v κ u (e (bPos i)) (e (oPos i)) := by
  let F (x : PState d k N l) : ℝ := K (slotSet d (range x.1.1.val)) x.1.2 (marks₂ x.2)
  have hr (r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l) :
      Measurable fun y => F ⟨r,y⟩ := by
    have h₁ : Measurable (marks₂ (J := slotSet d (range r.1.val))) := marks₂_measurable
    exact Measurable.comp (g := K (slotSet d (range r.1.val)) r.2) (hK _ _) h₁
  have hm : Measurable F := state_measurable hr
  have hF (x) : |F x| ≤ D := hD _ _ _
  refine (state_integral (F := F) h.l0 h.κ0.le h.u0.le h.hv h.clip hm hF).trans ?_
  refine sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) (av_congr fun e => ?_)
  exact marks₂_mean h (J := slotSet d (range n.val)) e (K := K _ e) (hK _ e)

/-- `Z²` averaged over the private variable. -/
noncomputable def rowSq {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]
    (S : Finset P) (p q : ι → P) (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ)
    (e : P ≃ Fin N) (x : ι → ℝ × ℝ) : ℝ := ∫ θ, rowZ₀ S p q R f v e x θ^2 ∂coinLaw

section
variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]
  {S : Finset P} {p q : ι → P}

theorem rowSq_measurable (hR : 0 ≤ R) (e : P ≃ Fin N) : Measurable (rowSq S p q R f v e) :=
  ((rowZ₀_measurable hR e).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem rowSq_le (hR : 0 ≤ R) (hv : ∀ x, |v x| ≤ τ) (hτ : 0 ≤ τ) (e : P ≃ Fin N)
    (x : ι → ℝ × ℝ) : |rowSq S p q R f v e x| ≤ (R+N*τ)*(R+N*τ) :=
  mean_le_of_abs fun θ => abs_sq_le (rowZ₀_le hR hv hτ e x θ)
end

/-- `H₂` at a fixed count. -/
noncomputable def countSq (k : ℕ) (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ) (κ u : ℝ)
    (J : Finset (Fin d)) : ℝ :=
  av fun e : PPos d k ≃ Fin N => ∫ x, rowSq (rowA d k) aPos bPos R f v e x
    ∂Measure.pi fun i : J => edgeLaw v κ u (e (aPos i)) (e (bPos i))

theorem sq_counts (h : PairWindow d k N v κ τ l R u) :
    (∫ ω, trialZ R f v ω^2 ∂trialLaw d k v κ l u) =
      ∑ n, resetCountMass l n*countSq k R f v κ u (slotSet d (range n.val)) := by
  have b₁ (ω : Trial d k N l) := trialZ_le (f := f) h.R0 h.hv h.τ0.le ω
  rw [trial_integral h (F := fun ω => trialZ R f v ω^2) ((trialZ_measurable h.R0).pow_const 2)
    fun ω => abs_sq_le (b₁ ω)]
  have e₁ (x : PState d k N l) : (∫ θ, trialZ R f v (x,θ)^2 ∂coinLaw.prod coinLaw) =
      rowSq (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2) := by
    have h (θ : ℝ × ℝ) : trialZ R f v (x,θ) =
        rowZ₀ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2) θ.1 := by
      unfold rowZ₀; rfl
    simp only [h]
    rw [integral_fun_fst (fun θ => rowZ₀ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2) θ^2)]
    unfold rowSq; simp
  simp only [e₁]
  exact state_mean₁ h (fun J e x => rowSq (rowA d k) aPos bPos R f v e x)
    (fun _ e => rowSq_measurable h.R0 e) fun _ => rowSq_le h.R0 h.hv h.τ0.le

/-- `EZ'² = EZ²`. -/
theorem sq_counts' (h : PairWindow d k N v κ τ l R u) :
    (∫ ω, trialZB R f v ω 0^2 ∂trialLaw d k v κ l u) =
      ∫ ω, trialZ R f v ω^2 ∂trialLaw d k v κ l u := by
  rw [sq_counts h]
  have b₂ (ω : Trial d k N l) := trialZB_le (f := f) h.R0 h.hv h.τ0.le ω 0
  rw [trial_integral h (F := fun ω => trialZB R f v ω 0^2)
    ((trialZB_measurable h.R0 measurable_const).pow_const 2) fun ω => abs_sq_le (b₂ ω)]
  have e₁ : ∀ᵐ x : PState d k N l ∂continuousResetMergeLaw v κ l u,
      (∫ θ, trialZB R f v (x,θ) 0^2 ∂coinLaw.prod coinLaw) =
        rowSq (rowB d k) bPos oPos R f v x.1.2 (marks₂ x.2) := by
    filter_upwards [state_good h.κ0.le h.u0.le h.hv h.clip] with x hx
    simp only [trialZB_zero hx h.u0.le]
    rw [integral_fun_snd (fun θ => rowZ₀ (rowB d k) bPos oPos R f v x.1.2 (marks₂ x.2) θ^2)]
    unfold rowSq; simp
  rw [integral_congr_ae e₁]
  refine (state_mean₂ h (fun J e x => rowSq (rowB d k) bPos oPos R f v e x)
    (fun _ e => rowSq_measurable h.R0 e) fun _ => rowSq_le h.R0 h.hv h.τ0.le).trans ?_
  refine sum_congr rfl fun n _ => congrArg _ ?_
  exact mean_rotate (J := slotSet d (range n.val)) (edgeLaw v κ u)
    (F := rowSq (rowA d k) aPos bPos R f v) (G := rowSq (rowB d k) bPos oPos R f v)
    fun e x => by unfold rowSq; simp only [rowZ₀_rotate]

/-- `(16.3)` given the count: `q n` bounds the linear part of `Z` at the count `n`, and the
mean of `q` is at most `Q`. -/
def LinearCounts (k : ℕ) (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ) (κ l u : ℝ)
    (d : ℕ) (Q : ℝ) : Prop :=
  ∃ q : Fin (⌊l+l⌋₊+1) → ℝ, (∀ n, 0 ≤ q n) ∧ (∑ n, resetCountMass l n*q n ≤ Q) ∧
    ∀ n, LinearPart (edgeLaw v κ u) (rowA d k) (aPos (J := slotSet d (range n.val))) bPos
      (rowZ (rowA d k) aPos bPos R f v) (q n)

theorem rowZ_markSq (h : PairWindow d k N v κ τ l R u) (J : Finset (Fin d)) :
    markSq (edgeLaw v κ u) (aPos (J := J)) bPos (rowZ (rowA d k) aPos bPos R f v) ≤
      countSq k R f v κ u J := by
  refine av_mono fun e => ?_
  have hE (i : J) : IsProbabilityMeasure (edgeLaw v κ u (e (aPos i)) (e (bPos i))) :=
    edge_probability h.κ0.le h.u0.le h.hv (by
      have := h.clip; have := h.κ0; have := h.τ0; have := h.u0
      have : 0 ≤ κ*τ*u := by positivity
      linarith) _ _
  refine integral_mono
    (integrable_of_abs_le ((rowZ_measurable h.R0 e).pow_const 2)
      fun x => abs_sq_le (rowZ_le h.R0 h.hv h.τ0.le e x))
    (integrable_of_abs_le (rowSq_measurable h.R0 e) fun x => rowSq_le h.R0 h.hv h.τ0.le e x)
    fun x => ?_
  unfold rowSq
  exact rowZ_sq_le h.R0 h.hv h.τ0.le e x

theorem rowZ_markSq' (J : Finset (Fin d)) :
    markSq (edgeLaw v κ u) (bPos (J := J)) oPos (rowZ (rowB d k) bPos oPos R f v) =
      markSq (edgeLaw v κ u) (aPos (J := J)) bPos (rowZ (rowA d k) aPos bPos R f v) :=
  mean_rotate (edgeLaw v κ u) fun e x => by
    unfold rowZ; simp only [rowZ₀_rotate]

end WindowPair
