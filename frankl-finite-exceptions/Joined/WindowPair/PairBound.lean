module

public import Joined.WindowPair.PairTest
public import Joined.WindowPair.SliceSplit

@[expose] public section

/-! 17.2 at a fixed number of pairs: a test that does not see the numbering of the slots
is almost uncorrelated with `Z`, up to the linear part and a multiple of `√p`. -/

set_option linter.unusedSectionVars false

namespace WindowPair

open Finset Last.Lev
open scoped BigOperators

variable {P Λ ι : Type*} [Fintype P] [DecidableEq P] [Fintype Λ] [DecidableEq Λ]
  [Fintype ι] [DecidableEq ι]

/-- `E[E[h(e(A))|V]²]` through the linear part. -/
theorem offMean_linear [Nonempty (P ≃ Λ)] {A V : Finset P} (hVA : Disjoint A V)
    (hA₀ : 0 < A.card) (hV : V.card < Fintype.card P) (hA : A.card < Fintype.card P)
    {g : (P ≃ Λ) → ℝ} (hg : ReadsSet ∅ A g) {q : ℝ} (hq₀ : 0 ≤ q)
    (hq : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => g e*∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
      q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2) :
    (av fun e => offMean V g e^2) ≤
      q+disRate (Fintype.card P) V.card A.card^2*av fun e => g e^2 := by
  obtain ⟨k,hk⟩ := readsSet_factor hg
  have hc : Fintype.card Λ = Fintype.card P := by
    obtain ⟨e⟩ := ‹Nonempty (P ≃ Λ)›; exact (Fintype.card_congr e).symm
  have h₁ (e : P ≃ Λ) : offMean V g e = dis univ A.card k (V.map e.toEmbedding) := by
    rw [← off_image hVA]; unfold offMean; simp only [hk]
  simp only [h₁,hk]
  rw [order_image V (fun X => dis univ A.card k X^2),order_image A (fun X => k X^2)]
  have h₂ := dis_linear (I := (univ : Finset Λ)) (A := V.card) (B := A.card) (h := k) (q := q)
    (by rw [card_univ,hc,add_comm,← card_union_of_disjoint hVA]; exact card_le_univ _)
    (by rwa [card_univ,hc]) (by rwa [card_univ,hc]) hA₀ (fun v => ?_) hq₀
  · rw [card_univ,hc] at h₂; exact h₂
  · have h₃ := hq v
    simp only [hk] at h₃
    rw [order_image A (fun X => k X*∑ x ∈ X, v x),
      order_image A (fun X => (∑ x ∈ X, v x)^2)] at h₃
    exact h₃

/-- The test side: `ψ` is a mixture of functions of the labels at `V` and at `T_F`. -/
structure TestSide (A V : Finset P) (T : Finset ι → Finset P) (a b o : ι → P)
    (w : Finset ι → ℝ) (ψF : Finset ι → (P ≃ Λ) → ℝ) (ψ : (P ≃ Λ) → ℝ) : Prop where
  mix : ∀ e, ψ e = ∑ F, w F*ψF F e
  reads : ReadsAt Aᶜ ψ
  symm : SlotSymm a b o A ψ
  readsF : ∀ F, ReadsAt (V ∪ T F) (ψF F)
  hVA : Disjoint A V
  hTV : ∀ F, Disjoint (T F) V
  hAT : ∀ F, Disjoint A (T F)
  hV : V.card < Fintype.card P
  rate : ∀ F, disRate (Fintype.card P-V.card) (T F).card A.card ≤ F.card/Fintype.card ι

/-- The two uses of the flags. What remains is the mean of `ψ` against `g`, the mean of `z` given
the labels at `A`, averaged over `A` given the labels at `V`. -/
theorem pair_test_core [Nonempty (P ≃ Λ)] {A V : Finset P} {a b o : ι → P}
    (hs : Slots3 A a b o) {w : Finset ι → ℝ} {p : ℝ} (hw : Flags w p)
    {T : Finset ι → Finset P} {z : (P ≃ Λ) → ℝ} {zF ψF : Finset ι → (P ≃ Λ) → ℝ}
    {ψ : (P ≃ Λ) → ℝ} (hz : ∀ e, z e = ∑ F, w F*zF F e)
    (hzF : ∀ F, ReadsSet (F.image a ∪ F.image b) A (zF F))
    (hψ : TestSide A V T a b o w ψF ψ)
    {HZ HΨ q K₀ : ℝ} (hHZ : ∑ F, w F*(av fun e => zF F e^2) ≤ HZ)
    (hHΨ : ∑ F, w F*(av fun e => ψF F e^2) ≤ HΨ)
    (hq : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => z e*∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
      q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2)
    (hK : ∀ g : (P ≃ Λ) → ℝ, ReadsSet ∅ A g → (av fun e => g e^2) ≤ HZ →
      (∀ v : Λ → ℝ, (av fun e : P ≃ Λ => g e*∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
        q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2) →
      |av fun e => ψ e*offMean V g e| ≤ K₀) :
    |av fun e => z e*ψ e| ≤ 2*(Real.sqrt p*Real.sqrt HZ)*Real.sqrt HΨ+K₀ := by
  classical
  -- the first averages
  let yF (F : Finset ι) := offMean Aᶜ (zF F)
  let y (e : P ≃ Λ) := ∑ F, w F*yF F e
  let g := offMean A y
  let K := A ∪ univ.image b
  let ψ₁ := offMean K ψ
  have hy (e) : y e = offMean Aᶜ z e := by
    rw [funext hz,offMean_sum]
  have hyF (F) : ReadsAt (A ∪ F.image b) (yF F) := by
    refine (offMean_compl_reads (hzF F)).mono ?_
    intro p hp
    simp only [mem_union,mem_image] at hp ⊢
    rcases hp with hp|⟨i,-,rfl⟩|hp
    · exact Or.inl hp
    · exact Or.inl (hs.ha i)
    · exact Or.inr hp
  have hyK (F) : ReadsAt K (yF F) := (hyF F).mono
    (union_subset_union_right (image_subset_image (subset_univ _)))
  have hyr : ReadsAt K y := fun e e' he => by
    simp only [y]; exact sum_congr rfl fun F _ => by rw [hyK F e e' he]
  have hg : ReadsSet ∅ A g := offMean_twice (by
    rw [show y = offMean Aᶜ z from funext hy]; exact offMean_reads _ _)
  have hgA : ReadsAt A g := offMean_reads A y
  -- norms
  have hyn : ∑ F, w F*(av fun e => yF F e^2) ≤ HZ :=
    (sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (offMean_sq_le _ _) (hw.nonneg F)).trans hHZ
  have hyy : (av fun e => y e^2) ≤ HZ := (hw.sq_le yF).trans hyn
  have hgg : (av fun e => g e^2) ≤ HZ := (offMean_sq_le A y).trans hyy
  have hψψ : (av fun e => ψ e^2) ≤ HΨ := by
    simp only [hψ.mix]; exact (hw.sq_le ψF).trans hHΨ
  have hψ₁ : (av fun e => ψ₁ e^2) ≤ HΨ := (offMean_sq_le K ψ).trans hψψ
  -- step 1
  have h₁ : (av fun e => z e*ψ e) = av fun e => y e*ψ₁ e := by
    rw [← av_mul_offMean hyr ψ]
    simp only [hy]
    rw [av_offMean_comm]
    exact av_congr fun e => by rw [offMean_of_reads hψ.reads]
  have h₂ : |av fun e => y e*(ψ₁ e-offMean A ψ₁ e)| ≤ Real.sqrt p*
      (Real.sqrt HZ*Real.sqrt HΨ) := by
    have hd : Disjoint (univ \ K) A := disjoint_left.mpr fun p hp hq =>
      (mem_sdiff.mp hp).2 (mem_union_left _ hq)
    have hTA (F : Finset ι) : Disjoint (F.image b) A := disjoint_left.mpr fun p hp hq => by
      obtain ⟨i,-,rfl⟩ := mem_image.mp hp; exact hs.hb i hq
    have hST (F : Finset ι) : Disjoint (univ \ K) (F.image b) := disjoint_left.mpr
      fun p hp hq => (mem_sdiff.mp hp).2 (mem_union_right _
        (image_subset_image (subset_univ F) hq))
    have hr (F : Finset ι) : disRate (Fintype.card P-A.card) (F.image b).card (univ \ K).card ≤
        F.card/Fintype.card ι := by
      have hK : K.card = A.card+Fintype.card ι := by
        rw [card_union_of_disjoint (hTA univ).symm,card_image_of_injective _ hs.injb,card_univ]
      have hKP : K.card ≤ Fintype.card P := card_le_univ K
      rw [card_image_of_injective _ hs.injb,card_sdiff_of_subset (subset_univ K),card_univ]
      have hF : F.card ≤ Fintype.card ι := card_le_univ F
      unfold disRate
      rw [show Fintype.card P-A.card-(Fintype.card P-K.card) = Fintype.card ι by omega]
      refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (Nat.cast_nonneg _))
      exact_mod_cast (by omega : Fintype.card P-K.card ≤ Fintype.card P-A.card-F.card)
    refine (flags_conditional hw (T := fun F => F.image b) hd hTA hST hr hyF
      (symm_readsSet hs hψ.symm)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hyn) (Real.sqrt_le_sqrt hψ₁)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h₃ : (av fun e => y e*offMean A ψ₁ e) = av fun e => g e*ψ e := by
    rw [← av_offMean_comm]
    exact (av_mul_offMean (hgA.mono subset_union_left) ψ).symm
  -- step 2
  have h₄ : |av fun e => ψ e*(g e-offMean V g e)| ≤ Real.sqrt p*
      (Real.sqrt HΨ*Real.sqrt HZ) := by
    simp only [hψ.mix]
    have hgV : ReadsSet V A g := fun e e' _ h => hg e e' (by simp) h
    refine (flags_conditional hw (T := T) hψ.hVA hψ.hTV hψ.hAT hψ.rate hψ.readsF hgV).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hHΨ) (Real.sqrt_le_sqrt hgg)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h₅ (v : Λ → ℝ) : (av fun e : P ≃ Λ => g e*∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
      q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2 := by
    refine le_trans (le_of_eq ?_) (hq v)
    congr 1
    let sc (e : P ≃ Λ) := ∑ x ∈ A.map e.toEmbedding, v x
    have hs₁ : ReadsAt A sc := fun e e' he => by
      simp only [sc,sum_map]; exact sum_congr rfl fun p hp => by
        change v (e p) = v (e' p); rw [he p hp]
    have hs₂ : ReadsAt Aᶜ sc := fun e e' he => by
      have : A.map e.toEmbedding = A.map e'.toEmbedding := by
        have h (f : P ≃ Λ) : A.map f.toEmbedding = (Aᶜ.map f.toEmbedding)ᶜ := by
          ext x
          simp only [mem_map,mem_compl,Equiv.coe_toEmbedding,not_exists,not_and,not_imp_not]
          constructor
          · rintro ⟨p,hp,rfl⟩ q hq; exact (f.injective hq) ▸ hp
          · intro hx; exact ⟨f.symm x,hx _ (by simp),by simp⟩
        rw [h e,h e']
        congr 1
        ext x
        simp only [mem_map,Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,(he p hp).symm⟩
        · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,he p hp⟩
      simp only [sc,this]
    change (av fun e => g e*sc e) = av fun e => z e*sc e
    rw [av_offMean_comm]
    simp only [offMean_of_reads hs₁,hy]
    rw [av_offMean_comm]
    simp only [offMean_of_reads hs₂]
  have h₆ := hK g hg hgg h₅
  have h₇ : (av fun e => z e*ψ e) = (av fun e => y e*(ψ₁ e-offMean A ψ₁ e))+
      ((av fun e => ψ e*(g e-offMean V g e))+av fun e => ψ e*offMean V g e) := by
    rw [h₁]
    simp only [mul_sub]
    rw [av_sub,av_sub,h₃]
    simp only [mul_comm (g _)]
    ring
  rw [h₇]
  refine (abs_add_le _ _).trans ((add_le_add h₂ ((abs_add_le _ _).trans
    (add_le_add h₄ h₆))).trans_eq ?_)
  ring

theorem pair_test_bound [Nonempty (P ≃ Λ)] {A V : Finset P} {a b o : ι → P}
    (hs : Slots3 A a b o) {w : Finset ι → ℝ} {p : ℝ} (hw : Flags w p)
    {T : Finset ι → Finset P} {z : (P ≃ Λ) → ℝ} {zF ψF : Finset ι → (P ≃ Λ) → ℝ}
    {ψ : (P ≃ Λ) → ℝ} (hz : ∀ e, z e = ∑ F, w F*zF F e)
    (hzF : ∀ F, ReadsSet (F.image a ∪ F.image b) A (zF F))
    (hψ : TestSide A V T a b o w ψF ψ) (hA₀ : 0 < A.card) (hA : A.card < Fintype.card P)
    {HZ HΨ q : ℝ} (hHZ : ∑ F, w F*(av fun e => zF F e^2) ≤ HZ)
    (hHΨ : ∑ F, w F*(av fun e => ψF F e^2) ≤ HΨ) (hq₀ : 0 ≤ q)
    (hq : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => z e*∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
      q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2) :
    |av fun e => z e*ψ e| ≤
      (Real.sqrt (q+disRate (Fintype.card P) V.card A.card^2*HZ)+
        2*(Real.sqrt p*Real.sqrt HZ))*Real.sqrt HΨ := by
  refine (pair_test_core hs hw hz hzF hψ hHZ hHΨ hq fun g hg hgg hgq => ?_).trans_eq
    (b := 2*(Real.sqrt p*Real.sqrt HZ)*Real.sqrt HΨ+Real.sqrt HΨ*
      Real.sqrt (q+disRate (Fintype.card P) V.card A.card^2*HZ)) (by ring)
  have hψψ : (av fun e => ψ e^2) ≤ HΨ := by
    simp only [hψ.mix]; exact (hw.sq_le ψF).trans hHΨ
  refine (av_cauchy _ _).trans (mul_le_mul (Real.sqrt_le_sqrt hψψ) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine (offMean_linear hψ.hVA hA₀ hψ.hV hA hg hq₀ hgq).trans ?_
  have := mul_le_mul_of_nonneg_left hgg (sq_nonneg (disRate (Fintype.card P) V.card A.card))
  linarith

/-- The last term when `ψ` has a small linear part as well: linear parts pair with each other. -/
theorem offMean_bilinear [Nonempty (P ≃ Λ)] {A V : Finset P} (hVA : Disjoint A V)
    (hA₀ : 0 < A.card) (hV₀ : 0 < V.card) (hV : V.card < Fintype.card P)
    (hA : A.card < Fintype.card P) {g ψ : (P ≃ Λ) → ℝ} (hg : ReadsSet ∅ A g) {q q' HZ HΨ : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : 0 ≤ q') (hgg : (av fun e => g e^2) ≤ HZ)
    (hψψ : (av fun e => ψ e^2) ≤ HΨ)
    (hq : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => g e*∑ x ∈ A.map e.toEmbedding, v x)^2 ≤
      q*av fun e : P ≃ Λ => (∑ x ∈ A.map e.toEmbedding, v x)^2)
    (hq' : ∀ v : Λ → ℝ, (av fun e : P ≃ Λ => ψ e*∑ x ∈ V.map e.toEmbedding, v x)^2 ≤
      q'*av fun e : P ≃ Λ => (∑ x ∈ V.map e.toEmbedding, v x)^2) :
    |av fun e => ψ e*offMean V g e| ≤ Real.sqrt q'*Real.sqrt q+
      Real.sqrt HΨ*(disRate (Fintype.card P) V.card A.card*Real.sqrt HZ) := by
  obtain ⟨k,hk⟩ := readsSet_factor hg
  have hc : Fintype.card Λ = Fintype.card P := by
    obtain ⟨e⟩ := ‹Nonempty (P ≃ Λ)›; exact (Fintype.card_congr e).symm
  have h₁ (e : P ≃ Λ) : offMean V g e = dis univ A.card k (V.map e.toEmbedding) := by
    rw [← off_image hVA]; unfold offMean; simp only [hk]
  obtain ⟨w,r,e₁,e₂,e₃⟩ := dis_split (I := (univ : Finset Λ)) (A := V.card) (B := A.card) (h := k)
    (q := q)
    (by rw [card_univ,hc,add_comm,← card_union_of_disjoint hVA]; exact card_le_univ _)
    (by rwa [card_univ,hc]) (by rwa [card_univ,hc]) hV₀ hA₀ (fun v => by
      have h₃ := hq v
      simp only [hk] at h₃
      rw [order_image A (fun X => k X*∑ x ∈ X, v x),
        order_image A (fun X => (∑ x ∈ X, v x)^2)] at h₃
      exact h₃) hq₀
  have h₂ (e : P ≃ Λ) : ψ e*offMean V g e =
      ψ e*(∑ x ∈ V.map e.toEmbedding, w x)+ψ e*r (V.map e.toEmbedding) := by
    rw [h₁,e₁ _ (mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩),mul_add]
  simp only [h₂]
  rw [av_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine Real.abs_le_sqrt ((hq' w).trans ?_) |>.trans_eq (Real.sqrt_mul hq₁ q)
    refine mul_le_mul_of_nonneg_left ?_ hq₁
    rw [order_image V (fun X => (∑ x ∈ X, w x)^2)]; exact e₂
  · refine (av_cauchy _ _).trans (mul_le_mul (Real.sqrt_le_sqrt hψψ) ?_ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    rw [order_image V (fun X => r X^2)]
    have e₄ : ms univ A.card k = av fun e => g e^2 := by
      simp only [hk]; rw [order_image A (fun X => k X^2)]; rfl
    rw [card_univ,hc,e₄] at e₃
    refine (Real.sqrt_le_sqrt (e₃.trans (mul_le_mul_of_nonneg_left hgg (sq_nonneg _)))).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (disRate_nonneg _ _ _)]

end WindowPair
