module

public import Joined.WindowPair.FixedCount

@[expose] public section

/-! The two tests of 17.2 at a fixed count: functions of the row `B` and the `BO` marks, and
functions of the union `A ∪ B` and the `BO` marks. -/

namespace WindowPair

open MeasureTheory Finset
open scoped BigOperators ENNReal

variable {P Λ ι X : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- Two disjoint rows and slots `a` in `A`, `b` in `B`, `o` outside. -/
structure PairPos (A B : Finset P) (a b o : ι → P) : Prop where
  inja : Function.Injective a
  injb : Function.Injective b
  injo : Function.Injective o
  ha : ∀ i, a i ∈ A
  hb : ∀ i, b i ∈ B
  hoA : ∀ i, o i ∉ A
  hoB : ∀ i, o i ∉ B
  disj : Disjoint A B

variable {A B : Finset P} {a b o : ι → P}

theorem PairPos.slots (h : PairPos A B a b o) : Slots3 A a b o where
  inja := h.inja
  injb := h.injb
  injo := h.injo
  ha := h.ha
  hb i hi := disjoint_left.mp h.disj hi (h.hb i)
  ho := h.hoA
  hbo i j hij := h.hoB j (hij ▸ h.hb i)

/-- `s` moves the slots by `σ` and nothing else. -/
structure MovesSlots (b o : ι → P) (σ : Equiv.Perm ι) (s : Equiv.Perm P) : Prop where
  hb : ∀ i, s (b i) = b (σ i)
  ho : ∀ i, s (o i) = o (σ i)
  fix : ∀ p, (∀ i, p ≠ b i) → (∀ i, p ≠ o i) → s p = p

theorem PairPos.exists_moves (h : PairPos A B a b o) (σ : Equiv.Perm ι) :
    ∃ s : Equiv.Perm P, MovesSlots b o σ s := by
  classical
  let c : ι ⊕ ι → P := Sum.elim b o
  have hc : Function.Injective c := by
    rintro (i|i) (j|j) hij
    · exact congrArg _ (h.injb hij)
    · exact (h.slots.hbo i j hij).elim
    · exact (h.slots.hbo j i hij.symm).elim
    · exact congrArg _ (h.injo hij)
  let E := Equiv.ofInjective c hc
  let s := Equiv.Perm.extendDomain (Equiv.sumCongr σ σ) E
  have hs (x : ι ⊕ ι) : s (c x) = c (Equiv.sumCongr σ σ x) :=
    Equiv.Perm.extendDomain_apply_image (Equiv.sumCongr σ σ) E x
  refine ⟨s,fun i => hs (.inl i),fun i => hs (.inr i),fun p hp hq => ?_⟩
  refine Equiv.Perm.extendDomain_apply_not_subtype _ _ ?_
  rintro ⟨x|x,rfl⟩
  · exact hp x rfl
  · exact hq x rfl

/-- A set of positions that `s` maps into itself is preserved. -/
theorem map_of_mapsTo {S : Finset P} {s : Equiv.Perm P} (h : ∀ p ∈ S, s p ∈ S) :
    S.map s.toEmbedding = S :=
  eq_of_subset_of_card_le (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hq; exact h p hp) (by rw [card_map])

theorem MovesSlots.map_B (h : PairPos A B a b o) {σ : Equiv.Perm ι} {s : Equiv.Perm P}
    (hs : MovesSlots b o σ s) : B.map s.toEmbedding = B := map_of_mapsTo fun p hp => by
  by_cases h₁ : ∃ i, p = b i
  · obtain ⟨i,rfl⟩ := h₁; rw [hs.hb]; exact h.hb _
  · rw [hs.fix p (by simpa using h₁) fun i hi => h.hoB i (hi ▸ hp)]; exact hp

theorem MovesSlots.fix_A (h : PairPos A B a b o) {σ : Equiv.Perm ι} {s : Equiv.Perm P}
    (hs : MovesSlots b o σ s) {p : P} (hp : p ∈ A) : s p = p :=
  hs.fix p (fun i hi => h.slots.hb i (hi ▸ hp)) fun i hi => h.hoA i (hi ▸ hp)

theorem MovesSlots.map_AB (h : PairPos A B a b o) {σ : Equiv.Perm ι} {s : Equiv.Perm P}
    (hs : MovesSlots b o σ s) : (A ∪ B).map s.toEmbedding = A ∪ B := by
  rw [map_union,hs.map_B h,map_of_mapsTo fun p hp => by rw [hs.fix_A h hp]; exact hp]

/-- A function of the order and the marks at the slots that does not see the numbering. -/
def MarkSymm (b o : ι → P) (g : (P ≃ Λ) → (ι → X) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι) (s : Equiv.Perm P), MovesSlots b o σ s →
    ∀ e y, g (s.trans e) (fun i => y (σ i)) = g e y

theorem slotSymm_of_marks (h : PairPos A B a b o) {M : Λ → Λ → Measure X}
    [∀ x y, IsProbabilityMeasure (M x y)] {g : (P ≃ Λ) → (ι → X) → ℝ}
    (hgm : ∀ e, Measurable (g e)) (hg : MarkSymm b o g) :
    SlotSymm a b o A fun e => ∫ y, g e y ∂Measure.pi fun i => M (e (b i)) (e (o i)) := by
  intro σ
  obtain ⟨s,hs⟩ := h.exists_moves σ
  refine ⟨s,⟨hs.hb,hs.ho,fun p hp => hs.fix_A h hp⟩,fun e => ?_⟩
  have hm := measurePreserving_piCongrLeft (fun i : ι => M (e (b i)) (e (o i))) σ
  have e₁ (y : ι → X) (i : ι) :
      MeasurableEquiv.piCongrLeft (fun _ : ι => X) σ y (σ i) = y i :=
    Equiv.piCongrLeft_apply_apply (fun _ : ι => X) σ y i
  beta_reduce
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable (hgm e).aestronglyMeasurable]
  simp only [Equiv.trans_apply,hs.hb,hs.ho]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [← hg σ s hs e]
  congr 1
  funext i
  exact (e₁ y i).symm

section Reads
variable {x₀ : X}

theorem map_eq_of_reads {S W : Finset P} (hSW : S ⊆ W) {e e' : P ≃ Λ}
    (h : ∀ p ∈ W, e p = e' p) : S.map e.toEmbedding = S.map e'.toEmbedding := by
  ext x
  simp only [mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,(h p (hSW hp)).symm⟩
  · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,h p (hSW hp)⟩

theorem map_eq_of_compl {S W : Finset P} (hSW : Sᶜ ⊆ W) {e e' : P ≃ Λ}
    (h : ∀ p ∈ W, e p = e' p) : S.map e.toEmbedding = S.map e'.toEmbedding := by
  have hc (f : P ≃ Λ) : S.map f.toEmbedding = (Sᶜ.map f.toEmbedding)ᶜ := by
    ext x
    simp only [mem_map,mem_compl,Equiv.coe_toEmbedding,not_exists,not_and,not_imp_not]
    constructor
    · rintro ⟨p,hp,rfl⟩ q hq; exact (f.injective hq) ▸ hp
    · intro hx; exact ⟨f.symm x,hx _ (by simp),by simp⟩
  rw [hc e,hc e',map_eq_of_reads hSW h]

/-- The mean over the marks reads the labels of the set and of all slots. -/
theorem markMean_reads {S W : Finset P} {M : Λ → Λ → Measure X} {g : (P ≃ Λ) → (ι → X) → ℝ}
    (hg : MarkLocal ∅ S b o x₀ g) (hb : ∀ i, b i ∈ W) (ho : ∀ i, o i ∈ W)
    (hS : ∀ e e' : P ≃ Λ, (∀ p ∈ W, e p = e' p) → S.map e.toEmbedding = S.map e'.toEmbedding) :
    ReadsAt W fun e => ∫ y, g e y ∂Measure.pi fun i => M (e (b i)) (e (o i)) := by
  intro e e' h
  have h₁ (i) : M (e (b i)) (e (o i)) = M (e' (b i)) (e' (o i)) := by
    rw [h _ (hb i),h _ (ho i)]
  simp only [h₁]
  congr 1
  funext y
  exact hg e e' y (by simp) (hS e e' h) fun i _ => ⟨h _ (hb i),h _ (ho i)⟩
end Reads

end WindowPair
