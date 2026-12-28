module

public import Joined.WindowPair.MarkFlags
public import Joined.WindowPair.PairBound
public import Joined.WindowPair.Tensor

@[expose] public section

/-! Lemma 17.2 at a fixed number of pairs, for functions of the uniform order and of rare
exclusive marks at the pairs. -/

namespace WindowPair

open MeasureTheory Finset
open scoped BigOperators ENNReal

variable {P Λ ι X : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- `f e x` depends on the order through the set `e(S)`, the labels at `W`, and the labels at
the positions `a i`, `b i` of the slots with a mark. -/
def MarkLocal (W S : Finset P) (a b : ι → P) (x₀ : X) (f : (P ≃ Λ) → (ι → X) → ℝ) : Prop :=
  ∀ e e' x, (∀ p ∈ W, e p = e' p) → S.map e.toEmbedding = S.map e'.toEmbedding →
    (∀ i, x i ≠ x₀ → e (a i) = e' (a i) ∧ e (b i) = e' (b i)) → f e x = f e' x

/-- The law of the mark at a slot is a rare mark that depends on the two labels. -/
structure RareMarks (p : ℝ) (x₀ : X) (a b : ι → P) (μ ν : (P ≃ Λ) → ι → Measure X) :
    Prop where
  prob : ∀ e i, IsProbabilityMeasure (ν e i)
  thin : ∀ e i, μ e i = ENNReal.ofReal p • ν e i+ENNReal.ofReal (1-p) • Measure.dirac x₀
  labels : ∀ e e' i, e (a i) = e' (a i) → e (b i) = e' (b i) → ν e i = ν e' i

variable {p : ℝ} {x₀ : X} {a b : ι → P} {μ ν : (P ≃ Λ) → ι → Measure X}

/-- The mean over the marks given the flagged slots. -/
noncomputable def flaggedMean (ν : (P ≃ Λ) → ι → Measure X) (x₀ : X)
    (f : (P ≃ Λ) → (ι → X) → ℝ) (F : Finset ι) (e : P ≃ Λ) : ℝ :=
  ∫ x, f e x ∂flaggedLaw (ν e) x₀ F

theorem flaggedMean_reads [MeasurableSingletonClass X] (h : RareMarks p x₀ a b μ ν)
    {W S : Finset P} {f : (P ≃ Λ) → (ι → X) → ℝ} (hf : MarkLocal W S a b x₀ f) (F : Finset ι) :
    ReadsSet (W ∪ (F.image a ∪ F.image b)) S (flaggedMean ν x₀ f F) := by
  intro e e' hW hS
  haveI := h.prob e
  have hab (i) (hi : i ∈ F) : e (a i) = e' (a i) ∧ e (b i) = e' (b i) :=
    ⟨hW _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem a hi))),
      hW _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem b hi)))⟩
  have hν : flaggedLaw (ν e) x₀ F = flaggedLaw (ν e') x₀ F := by
    unfold flaggedLaw
    congr 1
    funext i
    split_ifs with hi
    · exact h.labels e e' i (hab i hi).1 (hab i hi).2
    · rfl
  unfold flaggedMean
  rw [← hν]
  refine integral_congr_ae ?_
  filter_upwards [flagged_off (ν e) x₀ F] with x hx
  refine hf e e' x (fun q hq => hW q (mem_union_left _ hq)) hS fun i hi => ?_
  exact hab i (by by_contra hn; exact hi (hx i hn))

theorem mean_sq_le_of_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂P)^2 ≤ ∫ x, f x^2 ∂P := by
  have h := var2_nonneg (μ := P) hf hB
  unfold var2 at h; linarith

theorem rare_prob (hp : 0 ≤ p) (hp₁ : p ≤ 1) (h : RareMarks p x₀ a b μ ν) (e : P ≃ Λ) (i : ι) :
    IsProbabilityMeasure (μ e i) := by
  haveI := h.prob e i
  rw [h.thin]
  refine ⟨?_⟩
  have : ENNReal.ofReal p+ENNReal.ofReal (1-p) = 1 := by
    rw [← ENNReal.ofReal_add hp (by linarith)]; simp
  simpa using this

theorem rare_mix (hp : 0 ≤ p) (hp₁ : p ≤ 1) (h : RareMarks p x₀ a b μ ν)
    {f : (P ≃ Λ) → (ι → X) → ℝ} (hf : ∀ e, Measurable (f e)) {B : ℝ}
    (hB : ∀ e x, |f e x| ≤ B) (e : P ≃ Λ) :
    (∫ x, f e x ∂Measure.pi (μ e)) = ∑ F, flagWeight p F*flaggedMean ν x₀ f F e := by
  haveI := h.prob e
  rw [show μ e = fun i => ENNReal.ofReal p • ν e i+ENNReal.ofReal (1-p) • Measure.dirac x₀ from
    funext (h.thin e)]
  exact integral_flags hp hp₁ (ν e) x₀ (hf e) (hB e)

theorem rare_sq (hp : 0 ≤ p) (hp₁ : p ≤ 1) (h : RareMarks p x₀ a b μ ν)
    {f : (P ≃ Λ) → (ι → X) → ℝ} (hf : ∀ e, Measurable (f e)) {B : ℝ}
    (hB : ∀ e x, |f e x| ≤ B) :
    ∑ F, flagWeight p F*(av fun e => flaggedMean ν x₀ f F e^2) ≤
      av fun e => ∫ x, f e x^2 ∂Measure.pi (μ e) := by
  have h₁ (e : P ≃ Λ) : (∫ x, f e x^2 ∂Measure.pi (μ e)) =
      ∑ F, flagWeight p F*∫ x, f e x^2 ∂flaggedLaw (ν e) x₀ F :=
    rare_mix hp hp₁ h (f := fun e x => f e x^2) (fun e => (hf e).pow_const 2)
      (fun e x => abs_sq_le (hB e x)) e
  simp only [h₁]
  rw [av_sum]
  refine sum_le_sum fun F _ => ?_
  rw [av_mul_left]
  refine mul_le_mul_of_nonneg_left (av_mono fun e => ?_) (flagWeight_nonneg hp hp₁ F)
  haveI := h.prob e
  exact mean_sq_le_of_abs (hf e) (hB e)

/-- Step (1) for one order. -/
theorem correlation_one {Y : Type*} [MeasurableSpace Y] {J : ι → Measure (X × Y)}
    [∀ i, IsProbabilityMeasure (J i)] {μ : ι → Measure X} {μ' : ι → Measure Y}
    (h₁ : ∀ i, (J i).map Prod.fst = μ i) (h₂ : ∀ i, (J i).map Prod.snd = μ' i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : ∀ i, CorrLe (J i) Prod.fst Prod.snd ρ)
    {f : (ι → X) → ℝ} {g : (ι → Y) → ℝ} {B : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ x, |f x| ≤ B) (hgB : ∀ y, |g y| ≤ B) :
    |(∫ z, f (fun i => (z i).1)*g (fun i => (z i).2) ∂Measure.pi J)-
      (∫ x, f x ∂Measure.pi μ)*∫ y, g y ∂Measure.pi μ'| ≤
        ρ*(Real.sqrt (∫ x, f x^2 ∂Measure.pi μ)*Real.sqrt (∫ y, g y^2 ∂Measure.pi μ')) := by
  have hμ (i) : IsProbabilityMeasure (μ i) := by
    rw [← h₁ i]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hμ' (i) : IsProbabilityMeasure (μ' i) := by
    rw [← h₂ i]; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have m₁ : MeasurePreserving (fun (z : ι → X × Y) i => (z i).1) (Measure.pi J)
      (Measure.pi μ) := measurePreserving_pi _ _ fun i => ⟨measurable_fst,h₁ i⟩
  have m₂ : MeasurePreserving (fun (z : ι → X × Y) i => (z i).2) (Measure.pi J)
      (Measure.pi μ') := measurePreserving_pi _ _ fun i => ⟨measurable_snd,h₂ i⟩
  have t₁ {k : (ι → X) → ℝ} (hk : Measurable k) :
      (∫ z, k (fun i => (z i).1) ∂Measure.pi J) = ∫ x, k x ∂Measure.pi μ := by
    rw [← m₁.map_eq,integral_map m₁.measurable.aemeasurable hk.aestronglyMeasurable]
  have t₂ {k : (ι → Y) → ℝ} (hk : Measurable k) :
      (∫ z, k (fun i => (z i).2) ∂Measure.pi J) = ∫ x, k x ∂Measure.pi μ' := by
    rw [← m₂.map_eq,integral_map m₂.measurable.aemeasurable hk.aestronglyMeasurable]
  have q₁ : (∫ z, f (fun i => (z i).1)^2 ∂Measure.pi J) = ∫ x, f x^2 ∂Measure.pi μ :=
    t₁ (k := fun x => f x^2) (hf.pow_const 2)
  have q₂ : (∫ z, g (fun i => (z i).2)^2 ∂Measure.pi J) = ∫ x, g x^2 ∂Measure.pi μ' :=
    t₂ (k := fun x => g x^2) (hg.pow_const 2)
  have h := CorrLe.pi hρ measurable_fst measurable_snd J hJ f g B hf hg hfB hgB
  rw [t₁ hf,t₂ hg] at h
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)) hρ)
  · refine Real.sqrt_le_sqrt ((var2_le _).trans ?_)
    rw [← q₁]; exact le_rfl
  · refine Real.sqrt_le_sqrt ((var2_le _).trans ?_)
    rw [← q₂]; exact le_rfl

/-- Step (1) averaged over the orders. -/
theorem correlation_step {Y : Type*} [MeasurableSpace Y] {J : (P ≃ Λ) → ι → Measure (X × Y)}
    [∀ e i, IsProbabilityMeasure (J e i)] {μ : (P ≃ Λ) → ι → Measure X}
    {μ' : (P ≃ Λ) → ι → Measure Y}
    (h₁ : ∀ e i, (J e i).map Prod.fst = μ e i) (h₂ : ∀ e i, (J e i).map Prod.snd = μ' e i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : ∀ e i, CorrLe (J e i) Prod.fst Prod.snd ρ)
    {f : (P ≃ Λ) → (ι → X) → ℝ} {g : (P ≃ Λ) → (ι → Y) → ℝ} {B : ℝ}
    (hf : ∀ e, Measurable (f e)) (hg : ∀ e, Measurable (g e)) (hfB : ∀ e x, |f e x| ≤ B)
    (hgB : ∀ e y, |g e y| ≤ B) :
    |av fun e => (∫ z, f e (fun i => (z i).1)*g e (fun i => (z i).2) ∂Measure.pi (J e))-
      (∫ x, f e x ∂Measure.pi (μ e))*∫ y, g e y ∂Measure.pi (μ' e)| ≤
        ρ*(Real.sqrt (av fun e => ∫ x, f e x^2 ∂Measure.pi (μ e))*
          Real.sqrt (av fun e => ∫ y, g e y^2 ∂Measure.pi (μ' e))) := by
  refine (av_abs _).trans ((av_mono fun e => correlation_one (h₁ e) (h₂ e) hρ (hJ e) (hf e)
    (hg e) (hfB e) (hgB e)).trans ?_)
  rw [av_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  refine (le_abs_self _).trans ((av_cauchy _ _).trans_eq ?_)
  have s₁ (e : P ≃ Λ) := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f e x) :
    0 ≤ ∫ x, f e x^2 ∂Measure.pi (μ e))
  have s₂ (e : P ≃ Λ) := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (g e x) :
    0 ≤ ∫ x, g e x^2 ∂Measure.pi (μ' e))
  simp only [s₁,s₂]

/-- The two sides of 17.2 at a fixed count: `f` lives on the row `A` and the first marks,
`g` on `V`, the slots `b`, `o` and the second marks. -/
theorem fixed_count_bound {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] [Nonempty (P ≃ Λ)] {A V : Finset P} {a b o : ι → P}
    {T : Finset ι → Finset P} {x₀ : X} {y₀ : Y}
    (hs : Slots3 A a b o) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {J : (P ≃ Λ) → ι → Measure (X × Y)} [∀ e i, IsProbabilityMeasure (J e i)]
    {μ ν : (P ≃ Λ) → ι → Measure X} {μ' ν' : (P ≃ Λ) → ι → Measure Y}
    (h₁ : ∀ e i, (J e i).map Prod.fst = μ e i) (h₂ : ∀ e i, (J e i).map Prod.snd = μ' e i)
    (hμ : RareMarks p x₀ a b μ ν) (hμ' : RareMarks p y₀ b o μ' ν')
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : ∀ e i, CorrLe (J e i) Prod.fst Prod.snd ρ)
    {f : (P ≃ Λ) → (ι → X) → ℝ} {g : (P ≃ Λ) → (ι → Y) → ℝ} {B : ℝ}
    (hf : ∀ e, Measurable (f e)) (hg : ∀ e, Measurable (g e)) (hfB : ∀ e x, |f e x| ≤ B)
    (hgB : ∀ e y, |g e y| ≤ B) (hfl : MarkLocal ∅ A a b x₀ f)
    (hgT : ∀ F, ReadsAt (V ∪ T F) (flaggedMean ν' y₀ g F))
    (hgA : ReadsAt Aᶜ fun e => ∫ y, g e y ∂Measure.pi (μ' e))
    (hgs : SlotSymm a b o A fun e => ∫ y, g e y ∂Measure.pi (μ' e))
    (hVA : Disjoint A V) (hTV : ∀ F, Disjoint (T F) V) (hAT : ∀ F, Disjoint A (T F))
    (hV : V.card < Fintype.card P)
    (rate : ∀ F, disRate (Fintype.card P-V.card) (T F).card A.card ≤ F.card/Fintype.card ι)
    (hA₀ : 0 < A.card) (hA : A.card < Fintype.card P) {q : ℝ} (hq₀ : 0 ≤ q)
    (hq : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => (∫ x, f e x ∂Measure.pi (μ e))*
        ∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
      q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2) :
    let H := av fun e => ∫ x, f e x^2 ∂Measure.pi (μ e)
    let H' := av fun e => ∫ y, g e y^2 ∂Measure.pi (μ' e)
    |av fun e => ∫ z, f e (fun i => (z i).1)*g e (fun i => (z i).2) ∂Measure.pi (J e)| ≤
      (ρ*Real.sqrt H+(Real.sqrt (q+disRate (Fintype.card P) V.card A.card^2*H)+
        2*(Real.sqrt p*Real.sqrt H)))*Real.sqrt H' := by
  intro H H'
  let z (e : P ≃ Λ) := ∫ x, f e x ∂Measure.pi (μ e)
  let ψ (e : P ≃ Λ) := ∫ y, g e y ∂Measure.pi (μ' e)
  have hw := flagWeight_flags (ι := ι) hp hp₁
  have hmain : |av fun e => z e*ψ e| ≤
      (Real.sqrt (q+disRate (Fintype.card P) V.card A.card^2*H)+
        2*(Real.sqrt p*Real.sqrt H))*Real.sqrt H' :=
    pair_test_bound hs hw (rare_mix hp hp₁ hμ hf hfB)
      (fun F => by simpa only [empty_union] using flaggedMean_reads hμ hfl F)
      ⟨rare_mix hp hp₁ hμ' hg hgB,hgA,hgs,hgT,hVA,hTV,hAT,hV,rate⟩ hA₀ hA
      (rare_sq hp hp₁ hμ hf hfB) (rare_sq hp hp₁ hμ' hg hgB) hq₀ hq
  have hd := correlation_step (μ := μ) (μ' := μ') h₁ h₂ hρ hJ hf hg hfB hgB
  rw [av_sub] at hd
  refine (abs_sub_abs_le_abs_sub _ (av fun e => z e*ψ e)).trans hd |> sub_le_iff_le_add.mp |>.trans ?_
  refine (add_le_add le_rfl hmain).trans_eq ?_
  ring
end WindowPair
