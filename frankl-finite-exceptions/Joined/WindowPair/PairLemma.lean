module

public import Joined.WindowPair.GoodMarks
public import Joined.WindowPair.SwapRows

@[expose] public section

/-! Lemma 17.2 for the pair of rows. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable
attribute [local irreducible] pathAt rowZ

variable {d k N : ℕ} {l R u κ τ : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}

/-- The parameters of the pair: `N = 3d+k`, window `[-u,u]` for the marks with `2R ≤ u`. -/
structure PairWindow (d k N : ℕ) (v : Fin N → ℝ) (κ τ l R u : ℝ) : Prop where
  card : 3*d+k = N
  d0 : 0 < d
  l0 : 0 ≤ l
  κ0 : 0 < κ
  τ0 : 0 < τ
  R0 : 0 ≤ R
  u0 : 0 < u
  Ru : 2*R ≤ u
  hv : ∀ x, |v x| ≤ τ
  clip : 4*κ*τ*u ≤ 1

theorem PairWindow.orders (h : PairWindow d k N v κ τ l R u) : Nonempty (PPos d k ≃ Fin N) :=
  ⟨Fintype.equivOfCardEq (by rw [card_PPos,h.card,Fintype.card_fin])⟩

theorem PairWindow.prob (h : PairWindow d k N v κ τ l R u) :
    IsProbabilityMeasure (trialLaw d k v κ l u) := by
  have := h.orders
  exact trialLaw_probability h.l0 h.κ0.le h.u0.le h.hv h.clip

theorem PairWindow.probState (h : PairWindow d k N v κ τ l R u) :
    IsProbabilityMeasure (continuousResetMergeLaw (K := d) (A := Fin 0) (B := Fin 0)
      (O := Fin k) v κ l u) := by
  have := h.orders
  exact mergeLaw_probability h.l0 h.κ0.le h.u0.le h.hv h.clip

theorem PairWindow.slotLaw (h : PairWindow d k N v κ τ l R u) :
    SlotLaw (2*κ*τ*u) (2*(2*κ*τ*u)) (noMark u) (tripleLaw v κ u) (edgeLaw v κ u)
      (edgeLaw v (κ/(2*κ*τ*u)) u) (edgeLaw v κ u) (edgeLaw v (κ/(2*κ*τ*u)) u) :=
  triple_slotLaw (v := v) h.κ0.le h.u0.le h.hv
    (by have := h.κ0; have := h.τ0; have := h.u0; positivity) h.clip

/-- The first marks of the slots of a state. -/
def marks₁ {J : Finset (Fin d)} (x : J → (ℝ × ℝ) × (ℝ × ℝ)) (i : J) : ℝ × ℝ := (x i).1
def marks₂ {J : Finset (Fin d)} (x : J → (ℝ × ℝ) × (ℝ × ℝ)) (i : J) : ℝ × ℝ := (x i).2

/-- `Z` of the row `A` as a function of the state, averaged over the private variable. -/
noncomputable def meanZ (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ) (x : PState d k N l) : ℝ :=
  rowZ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2)

/-- The same for the row `B` started at zero. -/
noncomputable def meanZ' (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ) (x : PState d k N l) :
    ℝ := rowZ (rowB d k) bPos oPos R f v x.1.2 (marks₂ x.2)

theorem marks₁_measurable {J : Finset (Fin d)} : Measurable (marks₁ (J := J)) :=
  marks_measurable Prod.fst measurable_fst
theorem marks₂_measurable {J : Finset (Fin d)} : Measurable (marks₂ (J := J)) :=
  marks_measurable Prod.snd measurable_snd

theorem meanZ_measurable (hR : 0 ≤ R) : Measurable (meanZ (d := d) (k := k) (l := l) R f v) :=
  state_measurable fun r => Measurable.comp (g := rowZ (rowA d k) aPos bPos R f v r.2)
    (rowZ_measurable hR r.2) marks₁_measurable

theorem meanZ'_measurable (hR : 0 ≤ R) : Measurable (meanZ' (d := d) (k := k) (l := l) R f v) :=
  state_measurable fun r => Measurable.comp (g := rowZ (rowB d k) bPos oPos R f v r.2)
    (rowZ_measurable hR r.2) marks₂_measurable

theorem trialZ_mean (x : PState d k N l) :
    (∫ θ, trialZ R f v (x,θ) ∂coinLaw.prod coinLaw) = meanZ R f v x := by
  have h (θ : ℝ × ℝ) : trialZ R f v (x,θ) =
      rowZ₀ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2) θ.1 := rfl
  simp only [h]
  rw [integral_fun_fst (fun θ => rowZ₀ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2) θ)]
  unfold meanZ rowZ; simp

theorem trialZB_zero {x : PState d k N l} (hx : StateGood v u x) (hu : 0 ≤ u) (θ : ℝ × ℝ) :
    trialZB R f v (x,θ) 0 = rowZ₀ (rowB d k) bPos oPos R f v x.1.2 (marks₂ x.2) θ.2 := by
  unfold trialZB cutB rowZ₀
  simp only [hx.stateB_zero hu,zero_add]
  rfl

/-- The mean over the private variables of a product. -/
theorem trial_integral (h : PairWindow d k N v κ τ l R u) {F : Trial d k N l → ℝ}
    (hF : Measurable F) {D : ℝ} (hD : ∀ ω, |F ω| ≤ D) :
    (∫ ω, F ω ∂trialLaw d k v κ l u) =
      ∫ x, ∫ θ, F (x,θ) ∂coinLaw.prod coinLaw ∂continuousResetMergeLaw v κ l u := by
  have := h.probState
  have := h.prob
  exact integral_prod F (integrable_of_abs_le (μ := trialLaw d k v κ l u) hF hD)

theorem cov_mean (h : PairWindow d k N v κ τ l R u) :
    (∫ ω, trialZ R f v ω*trialZB R f v ω 0 ∂trialLaw d k v κ l u) =
      ∫ x : PState d k N l, meanZ R f v x*meanZ' R f v x ∂continuousResetMergeLaw v κ l u := by
  have b₁ (ω : Trial d k N l) := trialZ_le (f := f) h.R0 h.hv h.τ0.le ω
  have b₂ (ω : Trial d k N l) := trialZB_le (f := f) h.R0 h.hv h.τ0.le ω 0
  rw [trial_integral h (F := fun ω => trialZ R f v ω*trialZB R f v ω 0)
    ((trialZ_measurable h.R0).mul (trialZB_measurable h.R0 measurable_const))
    fun ω => abs_mul_le_mul (b₁ ω) (b₂ ω)]
  refine integral_congr_ae ?_
  filter_upwards [state_good h.κ0.le h.u0.le h.hv h.clip] with x hx
  have e (θ : ℝ × ℝ) : trialZ R f v (x,θ)*trialZB R f v (x,θ) 0 =
      rowZ₀ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2) θ.1*
        rowZ₀ (rowB d k) bPos oPos R f v x.1.2 (marks₂ x.2) θ.2 := by
    rw [trialZB_zero hx h.u0.le]; rfl
  simp only [e]
  unfold meanZ meanZ' rowZ
  exact integral_prod_mul (μ := coinLaw) (ν := coinLaw)
    (rowZ₀ (rowA d k) aPos bPos R f v x.1.2 (marks₁ x.2))
    (rowZ₀ (rowB d k) bPos oPos R f v x.1.2 (marks₂ x.2))

theorem test_mean (h : PairWindow d k N v κ τ l R u) {ψ : UData N l R → ℝ} (hψ : Measurable ψ)
    {D : ℝ} (hD : ∀ y, |ψ y| ≤ D) :
    (∫ ω, trialZ R f v ω*ψ (trialU R ω) ∂trialLaw d k v κ l u) =
      ∫ x : PState d k N l, meanZ R f v x*ψ (trialU R (x,(0,0))) ∂continuousResetMergeLaw v κ l u := by
  have b₁ (ω : Trial d k N l) := trialZ_le (f := f) h.R0 h.hv h.τ0.le ω
  rw [trial_integral h (F := fun ω => trialZ R f v ω*ψ (trialU R ω))
    ((trialZ_measurable h.R0).mul (hψ.comp trialU_measurable))
    fun ω => abs_mul_le_mul (b₁ ω) (hD _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e (θ : ℝ × ℝ) : trialU R (x,θ) = trialU R (x,(0,0)) := rfl
  simp only [e]
  rw [integral_mul_const,trialZ_mean]

end WindowPair
