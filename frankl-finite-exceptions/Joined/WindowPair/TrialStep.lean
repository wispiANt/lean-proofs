module

public import Joined.WindowPair.OrderStep

@[expose] public section

/-! 13.4 for a trial: one step of the start of `B`, against a function of `A` on one side. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

attribute [local instance] startLettersMeasurable startLettersSingleton finsetMeasurable
attribute [local irreducible] pathAt pathMid readA readB markLaw

variable {d k N : ℕ} {l R u κ τ : ℝ} {v : Fin N → ℝ} {T U : Type*}

/-- The factor of 13.4 for a step from `lo` to `hi`. -/
noncomputable def stepRate (κ τ lo hi : ℝ) : ℝ := 80*κ*τ*(hi-lo)

section Order
variable {J : Finset (Fin d)}

theorem slotScores_le (h : PairWindow d k N v κ τ l R u) (e : PPos d k ≃ Fin N) (i : Fin J.card)
    (a : Fin 3) : |slotScores J v e i a| ≤ τ := h.hv _

theorem order_marginal (h : PairWindow d k N v κ τ l R u) (r : U → ℝ) {lo hi : ℝ}
    (hl : -u ≤ lo) (hlh : lo ≤ hi) (hh : hi ≤ u) (hr₁ : ∀ i, -u-lo ≤ r i) (hr₂ : ∀ i, r i ≤ u-hi)
    {γ : (U → Finset (Fin N)) → ℝ} (hγ : Measurable γ) {D : ℝ} (hD : ∀ y, |γ y| ≤ D) :
    (av fun e : PPos d k ≃ Fin N => ∫ x : J → (ℝ × ℝ) × (ℝ × ℝ), γ (readB r hi e x)
        ∂markLaw v κ u e) =
      av fun e : PPos d k ≃ Fin N => ∫ x : J → (ℝ × ℝ) × (ℝ × ℝ), γ (readB r lo e x)
        ∂markLaw v κ u e := by
  have h₁ := read_start (J := J) h (fun _ : Unit => (0:ℝ)) r (s := hi)
    (fun _ => by rw [abs_zero]; exact h.u0.le) (abs_le.mpr ⟨by linarith,hh⟩)
    (fun j => abs_le.mpr ⟨by linarith [hr₁ j],by linarith [hr₂ j]⟩)
    (H := fun z => γ z.2) (hγ.comp measurable_snd) fun z => hD _
  have h₂ := read_start (J := J) h (fun _ : Unit => (0:ℝ)) r (s := lo)
    (fun _ => by rw [abs_zero]; exact h.u0.le) (abs_le.mpr ⟨hl,by linarith⟩)
    (fun j => abs_le.mpr ⟨by linarith [hr₁ j],by linarith [hr₂ j]⟩)
    (H := fun z => γ z.2) (hγ.comp measurable_snd) fun z => hD _
  refine h₁.trans (Eq.trans (av_congr fun e => ?_) h₂.symm)
  have hu (i : Fin J.card) (σ : StartLetters) : 0 ≤ startUnmarkedMass (slotScores J v e i) κ (-u) u
      (σ 0) (σ 1) (σ 2) :=
    (show 0 ≤ 1-4*κ*τ*u by linarith [h.clip]).trans (by
      have g (x y : Fin 3) := gap_add_le (fun a => slotScores_le (J := J) h e i a) x y
      have e₁ (x y : Fin 3) : -slotScores J v e i x- -slotScores J v e i y =
        slotScores J v e i y-slotScores J v e i x := by ring
      simp only [e₁] at g
      have h₁ := mul_le_mul_of_nonneg_left (g (σ 0) (σ 1)) (mul_pos h.κ0 h.u0).le
      have h₂ := mul_le_mul_of_nonneg_left (g (σ 1) (σ 2)) (mul_pos h.κ0 h.u0).le
      unfold startUnmarkedMass
      linarith)
  have hm := strict_start_right_marginal J.card (slotScores J v e) r κ (-u) u lo hi h.κ0.le hu hl
    hlh hh hr₁ hr₂
  have hB (z : ℝ) : Measurable (startPathBStrict (n := J.card) r z) := .of_eval fun j =>
    .of_eval fun i => (start_B_strict_measurable z (r j)).comp (measurable_pi_apply i)
  have hf : Measurable fun y => γ (lettersOf (rowB d k) (bPos (J := J)) e y) :=
    hγ.comp (lettersOf_measurable _ _ e)
  have := congrArg (fun μ => ∫ y, γ (lettersOf (rowB d k) (bPos (J := J)) e y) ∂μ) hm
  rwa [integral_map (hB hi).aemeasurable hf.aestronglyMeasurable,
    integral_map (hB lo).aemeasurable hf.aestronglyMeasurable] at this

theorem order_step [Nonempty T] [Nonempty U] (h : PairWindow d k N v κ τ l R u)
    (hs : 8*κ*τ*u ≤ 1/4096) (t : T → ℝ) (r : U → ℝ) {lo hi : ℝ}
    (hl : -u ≤ lo) (hlh : lo ≤ hi) (hh : hi ≤ u) (ht : ∀ j, |t j| ≤ u)
    (hr₁ : ∀ i, -u-lo ≤ r i) (hr₂ : ∀ i, r i ≤ u-hi) (side : Bool)
    (hside : if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)
    {φ : (T → Finset (Fin N)) → ℝ} {γ : (U → Finset (Fin N)) → ℝ} (hφ : Measurable φ)
    (hγ : Measurable γ) {D : ℝ} (hφD : ∀ y, |φ y| ≤ D) (hγD : ∀ y, |γ y| ≤ D) :
    |(av fun e : PPos d k ≃ Fin N => ∫ x : J → (ℝ × ℝ) × (ℝ × ℝ),
        φ (readA t e x)*γ (readB r hi e x) ∂markLaw v κ u e)-
      av fun e : PPos d k ≃ Fin N => ∫ x : J → (ℝ × ℝ) × (ℝ × ℝ),
        φ (readA t e x)*γ (readB r lo e x) ∂markLaw v κ u e| ≤
      stepRate κ τ lo hi*
        Real.sqrt (av fun e : PPos d k ≃ Fin N => ∫ x : J → (ℝ × ℝ) × (ℝ × ℝ),
          φ (readA t e x)^2 ∂markLaw v κ u e)*
        Real.sqrt (av fun e : PPos d k ≃ Fin N => ∫ x : J → (ℝ × ℝ) × (ℝ × ℝ),
          γ (readB r lo e x)^2 ∂markLaw v κ u e) := by
  have a₁ : |hi| ≤ u := abs_le.mpr ⟨by linarith,hh⟩
  have a₂ : |lo| ≤ u := abs_le.mpr ⟨hl,by linarith⟩
  have b₁ (j : U) : |hi+r j| ≤ u := abs_le.mpr ⟨by linarith [hr₁ j],by linarith [hr₂ j]⟩
  have b₂ (j : U) : |lo+r j| ≤ u := abs_le.mpr ⟨by linarith [hr₁ j],by linarith [hr₂ j]⟩
  have mp : Measurable fun z : (T → Finset (Fin N)) × (U → Finset (Fin N)) => φ z.1*γ z.2 :=
    (hφ.comp measurable_fst).mul (hγ.comp measurable_snd)
  rw [read_start (J := J) h t r ht a₁ b₁ (H := fun z => φ z.1*γ z.2) mp
      fun z => abs_mul_le_mul (hφD _) (hγD _),
    read_start (J := J) h t r ht a₂ b₂ (H := fun z => φ z.1*γ z.2) mp
      fun z => abs_mul_le_mul (hφD _) (hγD _),
    read_start (J := J) h t r ht a₂ b₂ (H := fun z => φ z.1^2) ((hφ.comp measurable_fst).pow_const 2)
      fun z => abs_sq_le (hφD _),
    read_start (J := J) h t r ht a₂ b₂ (H := fun z => γ z.2^2) ((hγ.comp measurable_snd).pow_const 2)
      fun z => abs_sq_le (hγD _),← av_sub]
  have hu := h.u0
  have hc : 0 ≤ stepRate κ τ lo hi := by
    have := h.κ0; have := h.τ0; have : 0 ≤ hi-lo := by linarith
    unfold stepRate; positivity
  have key (e : PPos d k ≃ Fin N) := start_step J.card (slotScores J v e) t r h.τ0.le
    (slotScores_le h e) h.κ0.le (by linarith) hu.le (by linarith) hl hlh hh hr₁ hr₂ side hside
    (hφ.comp (lettersOf_measurable (rowA d k) (aPos (J := J)) e))
    (hγ.comp (lettersOf_measurable (rowB d k) (bPos (J := J)) e))
    (fun y => hφD _) fun y => hγD _
  refine (av_abs _).trans ((av_mono key).trans ?_)
  let a (e : PPos d k ≃ Fin N) := ∫ y, φ (lettersOf (rowA d k) (aPos (J := J)) e
    (startPathAStrict t y))^2 ∂startTripleProduct J.card (slotScores J v e) κ (-u) u
  let b (e : PPos d k ≃ Fin N) := ∫ y, γ (lettersOf (rowB d k) (bPos (J := J)) e
    (startPathBStrict r lo y))^2 ∂startTripleProduct J.card (slotScores J v e) κ (-u) u
  have ha (e) : 0 ≤ a e := integral_nonneg fun _ => sq_nonneg _
  have hb (e) : 0 ≤ b e := integral_nonneg fun _ => sq_nonneg _
  change av (fun e => stepRate κ τ lo hi*Real.sqrt (a e)*Real.sqrt (b e)) ≤
    stepRate κ τ lo hi*Real.sqrt (av a)*Real.sqrt (av b)
  have hcs := av_cauchy (fun e => Real.sqrt (a e)) fun e => Real.sqrt (b e)
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at hcs
  simp only [mul_assoc]
  rw [av_mul_left]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) hc
end Order

section State
theorem weighted_cauchy {I : Type*} [Fintype I] {w a b : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, w i*(Real.sqrt (a i)*Real.sqrt (b i)) ≤
      Real.sqrt (∑ i, w i*a i)*Real.sqrt (∑ i, w i*b i) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (w i*a i))
    (fun i => Real.sqrt (w i*b i))
  have e₁ (i) : Real.sqrt (w i*a i)^2 = w i*a i := Real.sq_sqrt (mul_nonneg (hw i) (ha i))
  have e₂ (i) : Real.sqrt (w i*b i)^2 = w i*b i := Real.sq_sqrt (mul_nonneg (hw i) (hb i))
  have e₃ (i) : Real.sqrt (w i*a i)*Real.sqrt (w i*b i) =
      w i*(Real.sqrt (a i)*Real.sqrt (b i)) := by
    rw [Real.sqrt_mul (hw i),Real.sqrt_mul (hw i),mul_mul_mul_comm,Real.mul_self_sqrt (hw i)]
  simpa only [e₁,e₂,e₃] using h

/-- The paths of a state. -/
noncomputable def pathA (t : T → ℝ) (x : PState d k N l) : T → Finset (Fin N) :=
  readA t x.1.2 x.2
noncomputable def pathB (r : U → ℝ) (s : ℝ) (x : PState d k N l) : U → Finset (Fin N) :=
  readB r s x.1.2 x.2

theorem pathA_mk (t : T → ℝ) (n : Fin (⌊l+l⌋₊+1)) (e : PPos d k ≃ Fin N)
    (x : ContinuousPoolSlots d n → (ℝ × ℝ) × (ℝ × ℝ)) :
    pathA t (⟨(n,e),x⟩ : PState d k N l) = readA (J := slotSet d (range n.val)) t e x := rfl

theorem pathB_mk (r : U → ℝ) (s : ℝ) (n : Fin (⌊l+l⌋₊+1)) (e : PPos d k ≃ Fin N)
    (x : ContinuousPoolSlots d n → (ℝ × ℝ) × (ℝ × ℝ)) :
    pathB r s (⟨(n,e),x⟩ : PState d k N l) = readB (J := slotSet d (range n.val)) r s e x := rfl

theorem pathA_measurable (t : T → ℝ) : Measurable (pathA (d := d) (k := k) (N := N) (l := l) t) :=
  state_measurable fun r => readA_measurable t r.2

theorem pathB_measurable (r : U → ℝ) (s : ℝ) :
    Measurable (pathB (d := d) (k := k) (N := N) (l := l) r s) :=
  state_measurable fun i => readB_measurable r s i.2

/-- Functions of the count and a path are measurable in the state. -/
theorem count_measurable {V : Type*} [MeasurableSpace V] {F : Fin (⌊l+l⌋₊+1) → V → ℝ}
    (hF : ∀ n, Measurable (F n)) {p : PState d k N l → V} (hp : Measurable p) :
    Measurable fun x => F x.1.1 (p x) :=
  state_measurable fun r => (hF r.1).comp (hp.comp (measurable_sigma_mk_path r))

theorem state_sum (h : PairWindow d k N v κ τ l R u) {F : PState d k N l → ℝ} (hF : Measurable F)
    {D : ℝ} (hD : ∀ x, |F x| ≤ D) : (∫ x, F x ∂continuousResetMergeLaw v κ l u) =
      ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*av fun e : PPos d k ≃ Fin N =>
        ∫ x, F ⟨(n,e),x⟩ ∂markLaw v κ u e :=
  state_integral h.l0 h.κ0.le h.u0.le h.hv h.clip hF hD

variable [Nonempty T] [Nonempty U]

theorem state_marginal (h : PairWindow d k N v κ τ l R u) (r : U → ℝ) {lo hi : ℝ}
    (hl : -u ≤ lo) (hlh : lo ≤ hi) (hh : hi ≤ u) (hr₁ : ∀ i, -u-lo ≤ r i) (hr₂ : ∀ i, r i ≤ u-hi)
    {γ : Fin (⌊l+l⌋₊+1) → (U → Finset (Fin N)) → ℝ} (hγ : ∀ n, Measurable (γ n)) {D : ℝ}
    (hD : ∀ n y, |γ n y| ≤ D) :
    (∫ x : PState d k N l, γ x.1.1 (pathB r hi x) ∂continuousResetMergeLaw v κ l u) =
      ∫ x : PState d k N l, γ x.1.1 (pathB r lo x) ∂continuousResetMergeLaw v κ l u := by
  rw [state_sum h (F := fun x => γ x.1.1 (pathB r hi x))
      (count_measurable hγ (pathB_measurable r hi)) fun x => hD _ _,
    state_sum h (F := fun x => γ x.1.1 (pathB r lo x))
      (count_measurable hγ (pathB_measurable r lo)) fun x => hD _ _]
  refine sum_congr rfl fun n _ => ?_
  simp only [pathB_mk]
  exact congrArg (resetCountMass l n * ·)
    (order_marginal (J := slotSet d (range n.val)) h r hl hlh hh hr₁ hr₂ (hγ n) (hD n))

theorem state_step (h : PairWindow d k N v κ τ l R u) (hs : 8*κ*τ*u ≤ 1/4096) (t : T → ℝ)
    (r : U → ℝ) {lo hi : ℝ} (hl : -u ≤ lo) (hlh : lo ≤ hi) (hh : hi ≤ u) (ht : ∀ j, |t j| ≤ u)
    (hr₁ : ∀ i, -u-lo ≤ r i) (hr₂ : ∀ i, r i ≤ u-hi) (side : Bool)
    (hside : if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)
    {φ : Fin (⌊l+l⌋₊+1) → (T → Finset (Fin N)) → ℝ}
    {γ : Fin (⌊l+l⌋₊+1) → (U → Finset (Fin N)) → ℝ} (hφ : ∀ n, Measurable (φ n))
    (hγ : ∀ n, Measurable (γ n)) {D : ℝ} (hφD : ∀ n y, |φ n y| ≤ D) (hγD : ∀ n y, |γ n y| ≤ D) :
    |(∫ x : PState d k N l, φ x.1.1 (pathA t x)*γ x.1.1 (pathB r hi x)
        ∂continuousResetMergeLaw v κ l u)-
      ∫ x : PState d k N l, φ x.1.1 (pathA t x)*γ x.1.1 (pathB r lo x)
        ∂continuousResetMergeLaw v κ l u| ≤
      stepRate κ τ lo hi*
        Real.sqrt (∫ x : PState d k N l, φ x.1.1 (pathA t x)^2 ∂continuousResetMergeLaw v κ l u)*
        Real.sqrt (∫ x : PState d k N l, γ x.1.1 (pathB r lo x)^2
          ∂continuousResetMergeLaw v κ l u) := by
  have mA := count_measurable hφ (pathA_measurable (d := d) (k := k) (l := l) t)
  have mB (s : ℝ) := count_measurable hγ (pathB_measurable (d := d) (k := k) (l := l) r s)
  rw [state_sum h (F := fun x => φ x.1.1 (pathA t x)*γ x.1.1 (pathB r hi x)) (mA.mul (mB hi))
      fun x => abs_mul_le_mul (hφD _ _) (hγD _ _),
    state_sum h (F := fun x => φ x.1.1 (pathA t x)*γ x.1.1 (pathB r lo x)) (mA.mul (mB lo))
      fun x => abs_mul_le_mul (hφD _ _) (hγD _ _),
    state_sum h (F := fun x => φ x.1.1 (pathA t x)^2) (mA.pow_const 2) fun x => abs_sq_le (hφD _ _),
    state_sum h (F := fun x => γ x.1.1 (pathB r lo x)^2) ((mB lo).pow_const 2)
      fun x => abs_sq_le (hγD _ _),← sum_sub_distrib]
  have hc : 0 ≤ stepRate κ τ lo hi := by
    have := h.κ0; have := h.τ0; have : 0 ≤ hi-lo := by linarith
    unfold stepRate; positivity
  have hw (n) := reset_count_mass_nonneg l h.l0 n
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => ?_).trans
    ((mul_sum _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_left (weighted_cauchy hw
      (fun n => av_nonneg fun e => integral_nonneg fun x => sq_nonneg _)
      fun n => av_nonneg fun e => integral_nonneg fun x => sq_nonneg _) hc).trans_eq
        (mul_assoc _ _ _).symm)))
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw n)]
  refine (mul_le_mul_of_nonneg_left (order_step (J := slotSet d (range n.val)) h hs t r hl hlh hh ht
    hr₁ hr₂ side hside (hφ n) (hγ n) (hφD n) (hγD n)) (hw n)).trans_eq ?_
  rw [mul_assoc (stepRate κ τ lo hi)]
  exact mul_left_comm _ _ _
end State
end WindowPair
