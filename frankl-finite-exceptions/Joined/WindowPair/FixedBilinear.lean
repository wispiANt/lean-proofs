module

public import Joined.WindowPair.FixedTests

@[expose] public section

/-! The first part of 17.2 at a fixed count, with the linear parts of both functions. -/

namespace WindowPair

open MeasureTheory Finset
open scoped BigOperators ENNReal

variable {P Λ ι X : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

section
variable {p : ℝ}
/-- `fixed_count_bound` when the mean of `g` has linear part at most `q'` on `V`. -/
theorem fixed_count_bilinear {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass X]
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
    (hA₀ : 0 < A.card) (hA : A.card < Fintype.card P) (hV₀ : 0 < V.card) {q q' : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : 0 ≤ q')
    (hq : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => (∫ x, f e x ∂Measure.pi (μ e))*
        ∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
      q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2)
    (hq' : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => (∫ y, g e y ∂Measure.pi (μ' e))*
        ∑ x ∈ V.map e.toEmbedding, v x)^2 ≤
      q'*av fun e : P ≃ Λ => (∑ x ∈ V.map e.toEmbedding, v x)^2) :
    let H := av fun e => ∫ x, f e x^2 ∂Measure.pi (μ e)
    let H' := av fun e => ∫ y, g e y^2 ∂Measure.pi (μ' e)
    |av fun e => ∫ z, f e (fun i => (z i).1)*g e (fun i => (z i).2) ∂Measure.pi (J e)| ≤
      (ρ+disRate (Fintype.card P) V.card A.card+2*Real.sqrt p)*(Real.sqrt H*Real.sqrt H')+
        Real.sqrt q*Real.sqrt q' := by
  intro H H'
  let z (e : P ≃ Λ) := ∫ x, f e x ∂Measure.pi (μ e)
  let ψ (e : P ≃ Λ) := ∫ y, g e y ∂Measure.pi (μ' e)
  have hw := flagWeight_flags (ι := ι) hp hp₁
  have hψ := rare_mix hp hp₁ hμ' hg hgB
  have hHψ := rare_sq hp hp₁ hμ' hg hgB
  have hψψ : (av fun e => ψ e^2) ≤ H' := by
    simp only [ψ,hψ]; exact (hw.sq_le _).trans hHψ
  have hmain := pair_test_core hs hw (rare_mix hp hp₁ hμ hf hfB)
    (fun F => by simpa only [empty_union] using flaggedMean_reads hμ hfl F)
    ⟨hψ,hgA,hgs,hgT,hVA,hTV,hAT,hV,rate⟩ (rare_sq hp hp₁ hμ hf hfB) hHψ hq
    fun k hk hkk hkq => offMean_bilinear hVA hA₀ hV₀ hV hA hk hq₀ hq₁ hkk hψψ hkq hq'
  have hd := correlation_step (μ := μ) (μ' := μ') h₁ h₂ hρ hJ hf hg hfB hgB
  rw [av_sub] at hd
  refine (abs_sub_abs_le_abs_sub _ (av fun e => z e*ψ e)).trans hd |> sub_le_iff_le_add.mp |>.trans ?_
  refine (add_le_add le_rfl hmain).trans_eq ?_
  ring
end

variable {A B : Finset P} {a b o : ι → P} {p ρ : ℝ} {x₀ : X}
  {J : Λ → Λ → Λ → Measure (X × X)} {M N M' N' : Λ → Λ → Measure X}

section
variable [MeasurableSingletonClass X] [Nonempty (P ≃ Λ)]
  {f g : (P ≃ Λ) → (ι → X) → ℝ} {D q q' : ℝ}

theorem row_test_bilinear (h : PairPos A B a b o) (hJ : SlotLaw p ρ x₀ J M N M' N')
    (hf : ∀ e, Measurable (f e)) (hg : ∀ e, Measurable (g e)) (hfD : ∀ e x, |f e x| ≤ D)
    (hgD : ∀ e y, |g e y| ≤ D) (hfl : MarkLocal ∅ A a b x₀ f) (hgl : MarkLocal ∅ B b o x₀ g)
    (hgs : MarkSymm b o g) (hA₀ : 0 < A.card) (hA : A.card < Fintype.card P)
    (hq₀ : 0 ≤ q) (hq₁ : 0 ≤ q') (hq : LinearPart M A a b f q) (hq' : LinearPart M' B b o g q')
    (hB₀ : 0 < B.card) :
    |markPair J a b o f g| ≤ (ρ+disRate (Fintype.card P) B.card A.card+2*Real.sqrt p)*
      (Real.sqrt (markSq M a b f)*Real.sqrt (markSq M' b o g))+Real.sqrt q*Real.sqrt q' := by
  haveI := hJ.probM'
  have hB : ∀ i, b i ∈ Aᶜ := fun i => mem_compl.mpr (h.slots.hb i)
  have hO : ∀ i, o i ∈ Aᶜ := fun i => mem_compl.mpr (h.hoA i)
  have hBA : B ⊆ Aᶜ := fun p hp => mem_compl.mpr fun hq => disjoint_left.mp h.disj hq hp
  have hoB (F : Finset ι) : Disjoint (F.image o) B := disjoint_left.mpr fun p hp hq => by
    obtain ⟨i,-,rfl⟩ := mem_image.mp hp; exact h.hoB i hq
  have hoA (F : Finset ι) : Disjoint A (F.image o) := disjoint_right.mpr fun p hp hq => by
    obtain ⟨i,-,rfl⟩ := mem_image.mp hp; exact h.hoA i hq
  have hcard : A.card+B.card+Fintype.card ι ≤ Fintype.card P := by
    have : (A ∪ B ∪ univ.image o).card = A.card+B.card+Fintype.card ι := by
      rw [card_union_of_disjoint,card_union_of_disjoint h.disj,
        card_image_of_injective _ h.injo,card_univ]
      exact disjoint_union_left.mpr ⟨hoA _,(hoB _).symm⟩
    rw [← this]; exact card_le_univ _
  haveI (e : P ≃ Λ) (i : ι) := hJ.prob (e (a i)) (e (b i)) (e (o i))
  refine fixed_count_bilinear (T := fun F => F.image o) (V := B) h.slots hJ.p0 hJ.p1
    (fun e i => hJ.fst _ _ _) (fun e i => hJ.snd _ _ _) (hJ.rare a b) (hJ.rare' b o) hJ.r0
    (fun e i => hJ.corr _ _ _) hf hg hfD hgD hfl (fun F => ?_) ?_ (slotSymm_of_marks h hg hgs)
    h.disj hoB hoA (by omega) (fun F => ?_) hA₀ hA hB₀ hq₀ hq₁ hq hq'
  · intro e e' he
    refine flaggedMean_reads (hJ.rare' b o) hgl F e e' (fun q hq => he q ?_)
      (map_eq_of_reads subset_union_left he)
    simp only [empty_union,mem_union,mem_image] at hq ⊢
    rcases hq with ⟨i,-,rfl⟩|hq
    · exact Or.inl (h.hb i)
    · exact Or.inr hq
  · exact markMean_reads hgl hB hO fun e e' he => map_eq_of_reads hBA he
  · have hF : F.card ≤ Fintype.card ι := card_le_univ F
    rw [card_image_of_injective _ h.injo]
    unfold disRate
    exact rate_le hF (by omega) (by omega)
end
end WindowPair
