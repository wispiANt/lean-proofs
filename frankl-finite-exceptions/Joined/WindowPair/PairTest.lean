module

public import Joined.WindowPair.FlagSum

@[expose] public section

/-! Steps (2) to (6) of 17.2 at a fixed number of pairs, for functions of the uniform order.
`z` is the conditional mean of `Z` given the order, `z_F` that with flagged slots `F`,
`ψ` the same for the test. -/

set_option linter.unusedSectionVars false

namespace WindowPair

open Finset Last.Lev
open scoped BigOperators

variable {P Λ ι : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι]

/-- The positions of the pairs: `a i` in the row `A`, `b i` outside, `o i` elsewhere. -/
structure Slots3 (A : Finset P) (a b o : ι → P) : Prop where
  inja : Function.Injective a
  injb : Function.Injective b
  injo : Function.Injective o
  ha : ∀ i, a i ∈ A
  hb : ∀ i, b i ∉ A
  ho : ∀ i, o i ∉ A
  hbo : ∀ i j, b i ≠ o j

/-- `σ̂` permutes the slots of `b` and `o` together. -/
structure SlotPerm (a b o : ι → P) (A : Finset P) (σ : Equiv.Perm ι) (s : Equiv.Perm P) :
    Prop where
  hb : ∀ i, s (b i) = b (σ i)
  ho : ∀ i, s (o i) = o (σ i)
  hA : ∀ p ∈ A, s p = p

/-- The function does not see the numbering of the slots. -/
def SlotSymm (a b o : ι → P) (A : Finset P) (ψ : (P ≃ Λ) → ℝ) : Prop :=
  ∀ σ : Equiv.Perm ι, ∃ s : Equiv.Perm P, SlotPerm a b o A σ s ∧ ∀ e, ψ (s.trans e) = ψ e

/-- After averaging the labels off `A` and off the `b i`, a symmetric function depends only
on the labels at `A` and on the set of the remaining labels. -/
theorem symm_readsSet {A : Finset P} {a b o : ι → P} (h : Slots3 A a b o)
    {ψ : (P ≃ Λ) → ℝ} (hψ : SlotSymm a b o A ψ) :
    ReadsSet A (univ \ (A ∪ univ.image b)) (offMean (A ∪ univ.image b) ψ) := by
  classical
  intro e e' he hS
  set K := A ∪ univ.image b with hK
  -- the labels at the `b i` agree as sets
  have hset (i : ι) : ∃ j, e' (b i) = e (b j) := by
    have hq : e.symm (e' (b i)) ∈ univ.image b := by
      by_contra hn
      by_cases hA : e.symm (e' (b i)) ∈ A
      · have := he _ hA
        rw [Equiv.apply_symm_apply] at this
        have := e'.injective this
        exact h.hb i (this ▸ hA)
      · have hm : e' (b i) ∈ (univ \ K).map e.toEmbedding :=
          mem_map.mpr ⟨e.symm (e' (b i)),by
            simp only [hK,mem_sdiff,mem_univ,true_and,mem_union,not_or]; exact ⟨hA,hn⟩,by simp⟩
        rw [hS] at hm
        obtain ⟨p,hp,hpe⟩ := mem_map.mp hm
        have : p = b i := e'.injective hpe
        subst this
        exact (mem_sdiff.mp hp).2 (mem_union_right _ (mem_image_of_mem b (mem_univ i)))
    obtain ⟨j,-,hj⟩ := mem_image.mp hq
    exact ⟨j,by rw [hj]; simp⟩
  choose f hf using hset
  have hfi : Function.Injective f := fun i j hij =>
    h.injb (e'.injective (by rw [hf,hf,hij]))
  let σ : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  obtain ⟨s,hs,hψs⟩ := hψ σ
  -- `s.trans e` agrees with `e'` on `K`
  have h₁ : offMean K ψ (s.trans e) = offMean K ψ e' := by
    refine offMean_reads K ψ _ _ fun p hp => ?_
    rw [Equiv.trans_apply]
    rcases mem_union.mp hp with hp|hp
    · rw [hs.hA p hp,he p hp]
    · obtain ⟨i,-,rfl⟩ := mem_image.mp hp
      rw [hs.hb,hf]; rfl
  rw [← h₁]
  -- conjugation by `s`
  have hsK (p : P) : p ∉ K ↔ s p ∉ K := by
    have hK' : K.map s.toEmbedding = K := by
      apply eq_of_subset_of_card_le _ (by rw [card_map])
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hq
      rcases mem_union.mp hp with hp|hp
      · exact mem_union_left _ (by simpa [hs.hA p hp] using hp)
      · obtain ⟨i,-,rfl⟩ := mem_image.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨σ i,mem_univ _,(hs.hb i).symm⟩)
    constructor
    · intro hp hq
      rw [← hK'] at hq
      obtain ⟨r,hr,hrp⟩ := mem_map.mp hq
      exact hp (s.injective hrp ▸ hr)
    · intro hp hq
      exact hp (hK' ▸ mem_map_of_mem s.toEmbedding hq)
  let t : Equiv.Perm {p // p ∉ K} := s.subtypeEquiv hsK
  have ht (τ : Off K) : (off (t⁻¹*τ*t)).trans (s.trans e) = s.trans ((off τ).trans e) := by
    ext p
    simp only [Equiv.trans_apply]
    congr 1
    by_cases hp : p ∈ K
    · have hp' : s p ∈ K := by by_contra hn; exact (hsK p).mpr hn hp
      rw [off_apply _ hp,off_apply _ hp']
    · have hp' := (hsK p).mp hp
      have h₂ : off (t⁻¹*τ*t) p = (t⁻¹*τ*t) ⟨p,hp⟩ := Equiv.Perm.ofSubtype_apply_of_mem (t⁻¹*τ*t) hp
      have h₃ : off τ (s p) = τ ⟨s p,hp'⟩ := Equiv.Perm.ofSubtype_apply_of_mem τ hp'
      rw [h₂,h₃]
      have h₄ (q : {p // p ∉ K}) : s q = t q := rfl
      rw [h₄]
      have h₅ : t ⟨p,hp⟩ = ⟨s p,hp'⟩ := rfl
      simp [h₅]
  unfold offMean
  let C : Equiv.Perm (Off K) := (MulAut.conj t⁻¹).toEquiv
  have hC (τ : Off K) : C τ = t⁻¹*τ*t := by simp [C]
  rw [← av_equiv C (fun τ : Off K => ψ ((off τ).trans (s.trans e)))]
  refine av_congr fun τ => ?_
  rw [hC,ht,hψs]

/-- A mean off `W` is self-adjoint. -/
theorem av_offMean_comm (W : Finset P) (φ ψ : (P ≃ Λ) → ℝ) :
    (av fun e => offMean W φ e*ψ e) = av fun e => φ e*offMean W ψ e := by
  rw [av_mul_offMean (offMean_reads W φ) ψ]
  have := av_mul_offMean (offMean_reads W ψ) φ
  simp only [mul_comm (offMean W ψ _)] at this
  exact this.symm

theorem readsSet_factor {A : Finset P} {g : (P ≃ Λ) → ℝ} (h : ReadsSet ∅ A g) :
    ∃ k : Finset Λ → ℝ, ∀ e, g e = k (A.map e.toEmbedding) := by
  classical
  refine ⟨fun X => if hX : ∃ e : P ≃ Λ, A.map e.toEmbedding = X then g hX.choose else 0,
    fun e => ?_⟩
  have hX : ∃ e' : P ≃ Λ, A.map e'.toEmbedding = A.map e.toEmbedding := ⟨e,rfl⟩
  beta_reduce
  rw [dite_eq_left hX]
  exact h _ _ (by simp) hX.choose_spec.symm

theorem off_mem {T : Finset P} (τ : Off T) {p : P} (hp : p ∉ T) : off τ p ∉ T := by
  have : off τ p = τ ⟨p,hp⟩ := Equiv.Perm.ofSubtype_apply_of_mem τ hp
  rw [this]; exact (τ ⟨p,hp⟩).2

/-- Averaging a function of `e(A)` and the labels at `K` over the positions of `A`. -/
theorem offMean_compl_reads {A K : Finset P} {z : (P ≃ Λ) → ℝ} (h : ReadsSet K A z) :
    ReadsAt (A ∪ K) (offMean Aᶜ z) := by
  intro e e' he
  unfold offMean
  refine av_congr fun τ => ?_
  have hmem (p) (hp : p ∈ A) : off τ p ∈ A := by
    have := off_mem τ (p := p) (by simpa using hp)
    simpa using this
  refine h _ _ (fun p hp => ?_) ?_
  · simp only [Equiv.trans_apply]
    by_cases hA : p ∈ A
    · exact he _ (mem_union_left _ (hmem p hA))
    · rw [off_apply τ (by simpa using hA)]; exact he _ (mem_union_right _ hp)
  · ext x
    simp only [mem_map,Equiv.coe_toEmbedding,Equiv.trans_apply]
    constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,(he _ (mem_union_left _ (hmem p hp))).symm⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,he _ (mem_union_left _ (hmem p hp))⟩

/-- Averaging then off `A` leaves a function of the set `e(A)`. -/
theorem offMean_twice {A : Finset P} {y : (P ≃ Λ) → ℝ} (h : ReadsAt Aᶜ y) :
    ReadsSet ∅ A (offMean A y) := by
  classical
  intro e e' _ hS
  -- a permutation of `A` that carries `e` to `e'` on `A`
  have hq (p) (hp : p ∈ A) : e.symm (e' p) ∈ A := by
    have : e' p ∈ A.map e.toEmbedding := hS ▸ mem_map_of_mem e'.toEmbedding hp
    obtain ⟨q,hq,hqe⟩ := mem_map.mp this
    have : e q = e' p := hqe
    rw [← this]; simpa using hq
  let f : A → A := fun p => ⟨e.symm (e' p),hq p p.2⟩
  have hf : Function.Injective f := fun p q hpq => by
    have := congrArg Subtype.val hpq
    exact Subtype.ext (e'.injective (e.symm.injective this))
  let σ : Equiv.Perm {p // p ∈ A} := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let s : Equiv.Perm P := Equiv.Perm.ofSubtype σ
  have hs (p) (hp : p ∈ A) : e (s p) = e' p := by
    have : s p = σ ⟨p,hp⟩ := Equiv.Perm.ofSubtype_apply_of_mem σ hp
    rw [this]; change e (e.symm (e' p)) = _; simp
  have hs' (p) (hp : p ∉ A) : s p = p := Equiv.Perm.ofSubtype_apply_of_not_mem σ hp
  have h₁ : offMean A y e' = offMean A y (s.trans e) :=
    offMean_reads A y _ _ fun p hp => by rw [Equiv.trans_apply,hs p hp]
  rw [h₁]
  unfold offMean
  refine av_congr fun τ => h _ _ fun p hp => ?_
  have hp' : p ∉ A := by simpa using hp
  simp only [Equiv.trans_apply]
  rw [hs' _ (off_mem τ hp')]

end WindowPair
