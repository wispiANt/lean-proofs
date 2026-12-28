module

public import Joined.WindowPair.TestSides

@[expose] public section

/-! Lemma 17.2 at a fixed count for the two tests. -/

namespace WindowPair

open MeasureTheory Finset
open scoped BigOperators ENNReal

variable {P Λ ι X : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- The law of the two marks at a slot with labels `x`, `y`, `z`: each marginal is a rare
mark, and the two marks have maximal correlation at most `ρ`. -/
structure SlotLaw (p ρ : ℝ) (x₀ : X) (J : Λ → Λ → Λ → Measure (X × X))
    (M N M' N' : Λ → Λ → Measure X) : Prop where
  p0 : 0 ≤ p
  p1 : p ≤ 1
  r0 : 0 ≤ ρ
  prob : ∀ x y z, IsProbabilityMeasure (J x y z)
  probN : ∀ x y, IsProbabilityMeasure (N x y)
  probN' : ∀ x y, IsProbabilityMeasure (N' x y)
  fst : ∀ x y z, (J x y z).map Prod.fst = M x y
  snd : ∀ x y z, (J x y z).map Prod.snd = M' y z
  thin : ∀ x y, M x y = ENNReal.ofReal p • N x y+ENNReal.ofReal (1-p) • Measure.dirac x₀
  thin' : ∀ x y, M' x y = ENNReal.ofReal p • N' x y+ENNReal.ofReal (1-p) • Measure.dirac x₀
  corr : ∀ x y z, CorrLe (J x y z) Prod.fst Prod.snd ρ

variable {A B : Finset P} {a b o : ι → P} {p ρ : ℝ} {x₀ : X}
  {J : Λ → Λ → Λ → Measure (X × X)} {M N M' N' : Λ → Λ → Measure X}

theorem SlotLaw.rare (h : SlotLaw p ρ x₀ J M N M' N') (a b : ι → P) :
    RareMarks p x₀ a b (fun (e : P ≃ Λ) i => M (e (a i)) (e (b i)))
      (fun e i => N (e (a i)) (e (b i))) :=
  ⟨fun _ _ => h.probN _ _,fun _ _ => h.thin _ _,fun _ _ _ h₁ h₂ => by rw [h₁,h₂]⟩

theorem SlotLaw.rare' (h : SlotLaw p ρ x₀ J M N M' N') (a b : ι → P) :
    RareMarks p x₀ a b (fun (e : P ≃ Λ) i => M' (e (a i)) (e (b i)))
      (fun e i => N' (e (a i)) (e (b i))) :=
  ⟨fun _ _ => h.probN' _ _,fun _ _ => h.thin' _ _,fun _ _ _ h₁ h₂ => by rw [h₁,h₂]⟩

theorem SlotLaw.probM' (h : SlotLaw p ρ x₀ J M N M' N') (x y : Λ) :
    IsProbabilityMeasure (M' x y) := by
  haveI := h.prob x x y
  rw [← h.snd x x y]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance

theorem rate_le {F i C D A : ℕ} (hF : F ≤ i) (h₁ : i ≤ C) (h₂ : A ≤ D) :
    (F:ℝ)/C*((A:ℝ)/D) ≤ F/i := by
  have h₃ : (A:ℝ)/D ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h₂) (Nat.cast_nonneg _)
  refine (mul_le_of_le_one_right (by positivity) h₃).trans ?_
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · have : F = 0 := by omega
    subst this; simp
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hi)
      (by exact_mod_cast h₁)

/-- The second moment of a function of the order and the marks at the slots `a`, `b`. -/
noncomputable def markSq (M : Λ → Λ → Measure X) (a b : ι → P)
    (f : (P ≃ Λ) → (ι → X) → ℝ) : ℝ :=
  av fun e => ∫ x, f e x^2 ∂Measure.pi fun i => M (e (a i)) (e (b i))

/-- The two functions of the triples, at a fixed count. -/
noncomputable def markPair (J : Λ → Λ → Λ → Measure (X × X)) (a b o : ι → P)
    (f g : (P ≃ Λ) → (ι → X) → ℝ) : ℝ :=
  av fun e => ∫ z, f e (fun i => (z i).1)*g e (fun i => (z i).2)
    ∂Measure.pi fun i => J (e (a i)) (e (b i)) (e (o i))

/-- `q` bounds the linear part of `f`, i.e. `‖Π_{≤1}f‖₂² ≤ q`. -/
def LinearPart (M : Λ → Λ → Measure X) (A : Finset P) (a b : ι → P)
    (f : (P ≃ Λ) → (ι → X) → ℝ) (q : ℝ) : Prop :=
  ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => (∫ x, f e x ∂Measure.pi fun i => M (e (a i)) (e (b i)))*
      ∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
    q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2

section
variable [MeasurableSingletonClass X] [Nonempty (P ≃ Λ)]
  {f g : (P ≃ Λ) → (ι → X) → ℝ} {D q : ℝ}

theorem union_test_bound (h : PairPos A B a b o) (hJ : SlotLaw p ρ x₀ J M N M' N')
    (hf : ∀ e, Measurable (f e)) (hg : ∀ e, Measurable (g e)) (hfD : ∀ e x, |f e x| ≤ D)
    (hgD : ∀ e y, |g e y| ≤ D) (hfl : MarkLocal ∅ A a b x₀ f)
    (hgl : MarkLocal ∅ (A ∪ B) b o x₀ g)
    (hgs : MarkSymm b o g) (hA₀ : 0 < A.card) (hA : A.card < Fintype.card P)
    (hq₀ : 0 ≤ q) (hq : LinearPart M A a b f q) :
    |markPair J a b o f g| ≤ (ρ*Real.sqrt (markSq M a b f)+
      (Real.sqrt (q+disRate (Fintype.card P) (A ∪ B)ᶜ.card A.card^2*markSq M a b f)+
        2*(Real.sqrt p*Real.sqrt (markSq M a b f))))*Real.sqrt (markSq M' b o g) := by
  haveI := hJ.probM'
  have hB : ∀ i, b i ∈ Aᶜ := fun i => mem_compl.mpr (h.slots.hb i)
  have hO : ∀ i, o i ∈ Aᶜ := fun i => mem_compl.mpr (h.hoA i)
  have hoV (i) : o i ∈ (A ∪ B)ᶜ := by simp [h.hoA i,h.hoB i]
  have hAV : Disjoint A (A ∪ B)ᶜ := disjoint_left.mpr fun p hp hq => by simp [hp] at hq
  have hbV (F : Finset ι) : Disjoint (F.image b) (A ∪ B)ᶜ := disjoint_left.mpr fun p hp hq => by
    obtain ⟨i,-,rfl⟩ := mem_image.mp hp; simp [h.hb i] at hq
  have hAb (F : Finset ι) : Disjoint A (F.image b) := disjoint_right.mpr fun p hp hq => by
    obtain ⟨i,-,rfl⟩ := mem_image.mp hp; exact h.slots.hb i hq
  have hsub : (A ∪ B)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr subset_union_left
  have hιB : Fintype.card ι ≤ B.card := by
    rw [← card_univ,← card_image_of_injective _ h.injb]
    exact card_le_card fun p hp => by obtain ⟨i,-,rfl⟩ := mem_image.mp hp; exact h.hb i
  have hU : (A ∪ B).card = A.card+B.card := card_union_of_disjoint h.disj
  have hUP : (A ∪ B).card ≤ Fintype.card P := card_le_univ _
  have hV : (A ∪ B)ᶜ.card = Fintype.card P-(A ∪ B).card := card_compl _
  haveI (e : P ≃ Λ) (i : ι) := hJ.prob (e (a i)) (e (b i)) (e (o i))
  refine fixed_count_bound (T := fun F => F.image b) (V := (A ∪ B)ᶜ) h.slots hJ.p0 hJ.p1
    (fun e i => hJ.fst _ _ _) (fun e i => hJ.snd _ _ _) (hJ.rare a b) (hJ.rare' b o) hJ.r0
    (fun e i => hJ.corr _ _ _) hf hg hfD hgD hfl (fun F => ?_) ?_ (slotSymm_of_marks h hg hgs)
    hAV hbV hAb (by omega) (fun F => ?_) hA₀ hA hq₀ hq
  · intro e e' he
    refine flaggedMean_reads (hJ.rare' b o) hgl F e e' (fun q hq => he q ?_)
      (map_eq_of_compl subset_union_left he)
    simp only [empty_union,mem_union,mem_image] at hq ⊢
    rcases hq with hq|⟨i,-,rfl⟩
    · exact Or.inr hq
    · exact Or.inl (hoV i)
  · exact markMean_reads hgl hB hO fun e e' he => map_eq_of_compl hsub he
  · have hF : F.card ≤ Fintype.card ι := card_le_univ F
    rw [card_image_of_injective _ h.injb]
    unfold disRate
    exact rate_le hF (by omega) (by omega)
end
end WindowPair
