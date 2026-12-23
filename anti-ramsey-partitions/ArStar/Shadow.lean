module

public import ArStar.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! Forms of the Kruskal-Katona theorem with a linear bound. -/

namespace ArStar

open Finset Finset.Colex FinsetFamily

section loc
variable {α : Type*} [DecidableEq α]

/-- `ℬ` contains every set obtained from a member of `𝒜` by deleting one element. -/
def Under (𝒜 ℬ : Finset (Finset α)) : Prop := ∀ A ∈ 𝒜, ∀ x ∈ A, A.erase x ∈ ℬ

/-- Local LYM inequality inside a set with `t` elements. -/
lemma local_lym {X : Finset α} {r : ℕ} {𝒜 ℬ : Finset (Finset α)}
    (hA : ∀ A ∈ 𝒜, A ⊆ X ∧ A.card = r) (hB : Under 𝒜 ℬ) :
    r * 𝒜.card ≤ (X.card - r + 1) * ℬ.card := by
  rw [mul_comm r, mul_comm _ ℬ.card]
  refine card_mul_le_card_mul (fun A U : Finset α => U ⊆ A ∧ U.card + 1 = r ∧ A ⊆ X) ?_ ?_
  · intro A h
    obtain ⟨h1, h2⟩ := hA A h
    have h3 : (A.image fun x => A.erase x).card = r := by
      rw [← h2]
      exact card_image_of_injOn fun x hx y hy hxy => erase_injOn A hx hy hxy
    refine h3.ge.trans (card_le_card fun U hU => ?_)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hU
    rw [mem_bipartiteAbove]
    exact ⟨hB A h x hx, erase_subset _ _, by rw [card_erase_add_one hx, h2], h1⟩
  · intro U hU
    by_cases hUX : U ⊆ X ∧ U.card + 1 = r
    · have h1 : (𝒜.bipartiteBelow (fun A U : Finset α => U ⊆ A ∧ U.card + 1 = r ∧ A ⊆ X) U) ⊆
          (X \ U).image fun x => insert x U := by
        intro A hAm
        rw [mem_bipartiteBelow] at hAm
        obtain ⟨h1, h2, h3, h4⟩ := hAm
        have h5 := (hA A h1).2
        have h6 : (A \ U).card = 1 := by rw [card_sdiff_of_subset h2]; omega
        obtain ⟨x, hx⟩ := card_eq_one.1 h6
        have hxA : x ∈ A \ U := by rw [hx]; simp
        rw [mem_sdiff] at hxA
        refine mem_image.2 ⟨x, mem_sdiff.2 ⟨h4 hxA.1, hxA.2⟩, ?_⟩
        rw [insert_eq, ← hx, sdiff_union_of_subset h2]
      refine (card_le_card h1).trans (card_image_le.trans ?_)
      rw [card_sdiff_of_subset hUX.1]; omega
    · have : (𝒜.bipartiteBelow (fun A U : Finset α => U ⊆ A ∧ U.card + 1 = r ∧ A ⊆ X) U) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro A hAm
        rw [mem_bipartiteBelow] at hAm
        exact hUX ⟨hAm.2.1.trans hAm.2.2.2, hAm.2.2.1⟩
      rw [this]; simp
end loc

section seg
variable {N : ℕ}

lemma exists_initSeg_card (r : ℕ) : ∀ m, m ≤ N.choose r →
    ∃ 𝒞 : Finset (Finset (Fin N)), IsInitSeg 𝒞 r ∧ 𝒞.card = m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, isInitSeg_empty, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨𝒞, h1, h2⟩ := ih (by omega)
    have hne : (powersetCard r (univ : Finset (Fin N)) \ 𝒞).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff 𝒞 (powersetCard r (univ : Finset (Fin N)))
      rw [card_powersetCard, card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨S, hS, hmin⟩ := exists_min_image _ (fun S : Finset (Fin N) => toColex S) hne
    rw [mem_sdiff, mem_powersetCard] at hS
    refine ⟨insert S 𝒞, ⟨?_, ?_⟩, by rw [card_insert_of_notMem hS.2, h2]⟩
    · intro A hA
      rw [coe_insert, Set.mem_insert_iff] at hA
      rcases hA with rfl | hA
      · exact hS.1.2
      · exact h1.1 hA
    · rintro A E hA ⟨hE1, hE2⟩
      rw [mem_insert] at hA ⊢
      rcases hA with rfl | hA
      · by_contra hcon
        push Not at hcon
        have := hmin E (by rw [mem_sdiff, mem_powersetCard]; exact ⟨⟨subset_univ _, hE2⟩, hcon.2⟩)
        exact absurd hE1 (not_lt.2 this)
      · exact Or.inr (h1.2 hA ⟨hE1, hE2⟩)

/-- The first `t` points. -/
def first (N t : ℕ) : Finset (Fin N) := univ.filter fun x => x.val < t

@[simp] lemma mem_first {t : ℕ} {x : Fin N} : x ∈ first N t ↔ x.val < t := by simp [first]

lemma card_first {t : ℕ} (ht : t ≤ N) : (first N t).card = t := by
  have : first N t = (range t).attachFin (fun m hm => by rw [mem_range] at hm; omega) := by
    ext x; simp
  rw [this, card_attachFin, card_range]

lemma below {t : ℕ} {S E : Finset (Fin N)} (hS : ¬ S ⊆ first N t) (hE : E ⊆ first N t) :
    toColex E < toColex S := by
  rw [← not_le]
  intro h
  apply hS
  by_cases ht : t < N
  · have := forall_lt_mono (a := (⟨t, ht⟩ : Fin N)) h
      (fun b hb => by have := hE hb; rw [mem_first] at this; exact this)
    intro x hx
    rw [mem_first]; exact this x hx
  · intro x _; rw [mem_first]; have := x.2; omega

lemma seg_sub {𝒞 : Finset (Finset (Fin N))} {r t : ℕ} (h : IsInitSeg 𝒞 r) (ht : t ≤ N)
    (hc : 𝒞.card ≤ t.choose r) : ∀ S ∈ 𝒞, S ⊆ first N t := by
  intro S hS
  by_contra hcon
  have h1 : insert S (powersetCard r (first N t)) ⊆ 𝒞 := by
    intro E hE
    rcases mem_insert.1 hE with rfl | hE
    · exact hS
    · rw [mem_powersetCard] at hE
      exact h.2 hS ⟨below hcon hE.1, hE.2⟩
  have h2 := card_le_card h1
  rw [card_insert_of_notMem (by rw [mem_powersetCard]; tauto), card_powersetCard, card_first ht] at h2
  omega

lemma seg_sup {𝒞 : Finset (Finset (Fin N))} {r t : ℕ} (h : IsInitSeg 𝒞 r) (ht : t ≤ N)
    (hc : t.choose r ≤ 𝒞.card) : powersetCard r (first N t) ⊆ 𝒞 := by
  by_contra hcon
  obtain ⟨E, hE, hEC⟩ := not_subset.1 hcon
  have h1 : 𝒞 ⊆ (powersetCard r (first N t)).erase E := by
    intro S hS
    have hSE : S ≠ E := fun h => hEC (h ▸ hS)
    refine mem_erase.2 ⟨hSE, mem_powersetCard.2 ⟨?_, h.1 hS⟩⟩
    by_contra hSt
    rw [mem_powersetCard] at hE
    exact hEC (h.2 hS ⟨below hSt hE.1, hE.2⟩)
  have h2 := card_le_card h1
  rw [card_erase_of_mem hE, card_powersetCard, card_first ht] at h2
  have : 0 < t.choose r := by
    rw [← card_first (N := N) ht, ← card_powersetCard]; exact card_pos.2 ⟨E, hE⟩
  omega
end seg

section gen
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Reduction to an initial segment. -/
lemma to_seg {N : ℕ} (hN : Fintype.card α = N) {r : ℕ} {𝒜 ℬ : Finset (Finset α)}
    (hA : ∀ A ∈ 𝒜, A.card = r) (hB : Under 𝒜 ℬ) :
    ∃ 𝒞 : Finset (Finset (Fin N)), IsInitSeg 𝒞 r ∧ 𝒞.card = 𝒜.card ∧ (∂ 𝒞).card ≤ ℬ.card := by
  let e : α ≃ Fin N := Fintype.equivFinOfCardEq hN
  let φ : Finset α → Finset (Fin N) := fun S => S.map e.toEmbedding
  have hφ : Function.Injective φ := Finset.map_injective _
  have hsz : ((𝒜.image φ : Finset (Finset (Fin N))) : Set (Finset (Fin N))).Sized r := by
    intro S hS
    rw [mem_coe] at hS
    obtain ⟨A, hA', rfl⟩ := mem_image.1 hS
    simp only [φ, card_map]; exact hA A hA'
  have hc : (𝒜.image φ).card = 𝒜.card := card_image_of_injective _ hφ
  obtain ⟨𝒞, h1, h2⟩ := exists_initSeg_card (N := N) r 𝒜.card (by
    rw [← hc]
    calc (𝒜.image φ).card ≤ (powersetCard r (univ : Finset (Fin N))).card :=
          card_le_card fun S hS => mem_powersetCard.2 ⟨subset_univ _, hsz hS⟩
      _ = _ := by simp)
  refine ⟨𝒞, h1, h2, ?_⟩
  refine (kruskal_katona hsz (by rw [h2, hc]) h1).trans ?_
  rw [← card_image_of_injective ℬ hφ]
  refine card_le_card fun S hS => ?_
  obtain ⟨T, hT, a, ha, rfl⟩ := mem_shadow_iff.1 hS
  obtain ⟨A, hA', rfl⟩ := mem_image.1 hT
  simp only [φ, mem_map, Equiv.coe_toEmbedding] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  refine mem_image.2 ⟨A.erase x, hB A hA' x hx, ?_⟩
  ext y
  simp only [φ, mem_map, mem_erase, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨fun h => h1 (e.injective h), z, h2, rfl⟩
  · rintro ⟨h1, z, h2, rfl⟩; exact ⟨z, ⟨fun h => h1 (by rw [h]), h2⟩, rfl⟩

lemma under_shadow {N : ℕ} (𝒞 : Finset (Finset (Fin N))) : Under 𝒞 (∂ 𝒞) :=
  fun _ hA _ hx => erase_mem_shadow hA hx

/-- At most `C(t,r)` sets of size `r`: the shadow is at least `r/(t-r+1)` times as large. -/
lemma kk_linear {r t : ℕ} (ht : t ≤ Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (hA : ∀ A ∈ 𝒜, A.card = r) (hB : Under 𝒜 ℬ) (hc : 𝒜.card ≤ t.choose r) :
    r * 𝒜.card ≤ (t - r + 1) * ℬ.card := by
  obtain ⟨𝒞, h1, h2, h3⟩ := to_seg rfl hA hB
  have h4 := seg_sub h1 ht (by rw [h2]; exact hc)
  have h5 := local_lym (X := first (Fintype.card α) t) (r := r) (𝒜 := 𝒞) (ℬ := ∂ 𝒞)
    (fun A hA => ⟨h4 A hA, h1.1 hA⟩) (under_shadow 𝒞)
  rw [card_first ht, h2] at h5
  exact h5.trans (Nat.mul_le_mul_left _ h3)

/-- Lovasz form for the first shadow. -/
lemma kk_lovasz {r t : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) (ht : t ≤ Fintype.card α)
    {𝒜 ℬ : Finset (Finset α)} (hA : ∀ A ∈ 𝒜, A.card = r) (hB : Under 𝒜 ℬ)
    (hc : t.choose r ≤ 𝒜.card) : t.choose (r - 1) ≤ ℬ.card := by
  obtain ⟨𝒞, h1, h2, h3⟩ := to_seg rfl hA hB
  have := kruskal_katona_lovasz_form (i := 1) hr hrt ht h1.1 (by rw [h2]; exact hc)
  exact this.trans h3

/-- One step of the cascade. -/
lemma kk_step {r t x : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) (ht : t + 1 ≤ Fintype.card α)
    {𝒜 ℬ : Finset (Finset α)} (hA : ∀ A ∈ 𝒜, A.card = r) (hB : Under 𝒜 ℬ)
    (hc : 𝒜.card = t.choose r + x) (hx : x ≤ t.choose (r - 1)) :
    ∃ 𝒮 : Finset (Finset (Fin (Fintype.card α))), (∀ S ∈ 𝒮, S.card = r - 1) ∧ 𝒮.card = x ∧
      t.choose (r - 1) + (∂ 𝒮).card ≤ ℬ.card := by
  suffices h : ∀ N, Fintype.card α = N → ∃ 𝒮 : Finset (Finset (Fin N)),
      (∀ S ∈ 𝒮, S.card = r - 1) ∧ 𝒮.card = x ∧ t.choose (r - 1) + (∂ 𝒮).card ≤ ℬ.card from h _ rfl
  intro N hN
  rw [hN] at ht
  obtain ⟨𝒞, h1, h2, h3⟩ := to_seg hN hA hB
  have hs1 := seg_sup h1 (by omega : t ≤ N) (by omega)
  have hx' := hx
  have hs2 := seg_sub h1 ht (by
    rw [h2, hc]
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
    simp only [Nat.add_sub_cancel] at hx'
    omega)
  let p : Fin N := ⟨t, by omega⟩
  let 𝒞2 := 𝒞.filter fun S => p ∈ S
  have hsub : ∀ S ∈ 𝒞, p ∉ S → S ⊆ first N t := by
    intro S hS hp y hy
    have h4 := hs2 S hS hy
    rw [mem_first] at h4 ⊢
    have : y ≠ p := fun h => hp (h ▸ hy)
    have : y.val ≠ t := fun h => this (Fin.ext h)
    omega
  have hc2 : 𝒞2.card = x := by
    have h4 : 𝒞2.card + (𝒞.filter fun S => ¬ p ∈ S).card = 𝒞.card := card_filter_add_card_filter_not _
    have h5 : (𝒞.filter fun S => ¬ p ∈ S) = powersetCard r (first N t) := by
      ext S
      rw [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨h6, h7⟩; exact ⟨hsub S h6 h7, h1.1 h6⟩
      · rintro ⟨h6, h7⟩
        refine ⟨hs1 (mem_powersetCard.2 ⟨h6, h7⟩), fun h => ?_⟩
        have := h6 h; rw [mem_first] at this; simp [p] at this
    rw [h5, card_powersetCard, card_first (by omega)] at h4
    omega
  let 𝒮 := 𝒞2.image fun S => S.erase p
  have hinj : Set.InjOn (fun S : Finset (Fin N) => S.erase p) 𝒞2 := by
    intro S hS T hT h
    have hS' := (mem_filter.1 hS).2
    have hT' := (mem_filter.1 hT).2
    rw [← insert_erase hS', ← insert_erase hT']
    exact congrArg (insert p) h
  have hSc : 𝒮.card = x := by rw [card_image_of_injOn hinj, hc2]
  have hSsz : ∀ S ∈ 𝒮, S.card = r - 1 := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
    obtain ⟨h4, h5⟩ := mem_filter.1 hT
    rw [card_erase_of_mem h5, h1.1 h4]
  have hnp : ∀ U ∈ ∂ 𝒮, p ∉ U := by
    intro U hU
    obtain ⟨T, hT, a, ha, rfl⟩ := mem_shadow_iff.1 hU
    obtain ⟨V, hV, rfl⟩ := mem_image.1 hT
    simp
  have hunion : powersetCard (r - 1) (first N t) ∪ (∂ 𝒮).image (insert p) ⊆ ∂ 𝒞 := by
    intro U hU
    rcases mem_union.1 hU with hU | hU
    · obtain ⟨h4, h5⟩ := mem_powersetCard.1 hU
      obtain ⟨y, hy, hyU⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := first N t)
        (by rw [card_first (by omega)]; omega)
      refine mem_shadow_iff_insert_mem.2 ⟨y, hyU, hs1 (mem_powersetCard.2 ⟨insert_subset hy h4, ?_⟩)⟩
      rw [card_insert_of_notMem hyU]; omega
    · obtain ⟨V, hV, rfl⟩ := mem_image.1 hU
      obtain ⟨T, hT, a, ha, rfl⟩ := mem_shadow_iff.1 hV
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
      obtain ⟨h4, h5⟩ := mem_filter.1 hS
      have hap : a ≠ p := fun h => by rw [h] at ha; simp at ha
      refine mem_shadow_iff.2 ⟨S, h4, a, mem_of_mem_erase ha, ?_⟩
      ext z
      simp only [mem_erase, mem_insert]
      by_cases hz : z = p
      · subst hz; simp [h5, hap.symm]
      · simp [hz]
  have hd : Disjoint (powersetCard (r - 1) (first N t)) ((∂ 𝒮).image (insert p)) := by
    rw [Finset.disjoint_left]
    intro U h4 h5
    obtain ⟨V, -, rfl⟩ := mem_image.1 h5
    have := (mem_powersetCard.1 h4).1 (mem_insert_self p V)
    rw [mem_first] at this; simp [p] at this
  have h6 := card_le_card hunion
  have h7 : ((∂ 𝒮).image (insert p)).card = (∂ 𝒮).card := by
    refine card_image_of_injOn fun U hU V hV h => ?_
    rw [← erase_insert (hnp U hU), ← erase_insert (hnp V hV)]
    exact congrArg (fun S => S.erase p) h
  rw [card_union_of_disjoint hd, card_powersetCard, card_first (by omega), h7] at h6
  exact ⟨𝒮, hSsz, hSc, h6.trans h3⟩

/-- Two steps of the cascade. -/
lemma kk_two {r t t' x : ℕ} (hr : 2 ≤ r) (hrt : r ≤ t) (ht : t + 1 ≤ Fintype.card α) (htt : t' ≤ t)
    {𝒜 ℬ : Finset (Finset α)} (hA : ∀ A ∈ 𝒜, A.card = r) (hB : Under 𝒜 ℬ)
    (hc : 𝒜.card = t.choose r + x) (hx : x ≤ t'.choose (r - 1)) :
    (t' - (r - 1) + 1) * t.choose (r - 1) + (r - 1) * x ≤ (t' - (r - 1) + 1) * ℬ.card := by
  obtain ⟨𝒮, h1, h2, h3⟩ := kk_step (by omega) hrt ht hA hB hc (hx.trans (Nat.choose_le_choose _ htt))
  have hkk := kk_linear (r := r - 1) (t := t') (by rw [Fintype.card_fin]; omega)
    h1 (under_shadow 𝒮) (by rw [h2]; exact hx)
  rw [h2] at hkk
  calc _ ≤ (t' - (r - 1) + 1) * t.choose (r - 1) + (t' - (r - 1) + 1) * (∂ 𝒮).card := by omega
    _ = (t' - (r - 1) + 1) * (t.choose (r - 1) + (∂ 𝒮).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- Passing to the missing sets inside `2k-1` points. -/
lemma kk_missing {k δ : ℕ} (hk : 1 ≤ k) (hW : 2 * k - 1 ≤ Fintype.card α)
    {𝒜 ℬ : Finset (Finset α)} (hA : ∀ A ∈ 𝒜, A.card = k) (hB : Under 𝒜 ℬ)
    (hc : 𝒜.card ≤ (2 * k - 1).choose k) (hδ : δ + ℬ.card ≤ (2 * k - 1).choose (k - 1)) :
    ∃ 𝒳 ℰ : Finset (Finset (Fin (Fintype.card α))), (∀ S ∈ 𝒳, S.card = k) ∧ Under 𝒳 ℰ ∧
      𝒳.card = δ ∧ ℰ.card + 𝒜.card = (2 * k - 1).choose k := by
  obtain ⟨𝒞, h1, h2, h3⟩ := to_seg rfl hA hB
  set M := first (Fintype.card α) (2 * k - 1) with hM
  have hMc : M.card = 2 * k - 1 := card_first hW
  have hs := seg_sub h1 hW (by rw [h2]; exact hc)
  have h4 : δ ≤ (powersetCard (k - 1) M \ ∂ 𝒞).card := by
    have := le_card_sdiff (∂ 𝒞) (powersetCard (k - 1) M)
    rw [card_powersetCard, hMc] at this
    omega
  obtain ⟨𝒟, h5, h6⟩ := exists_subset_card_eq h4
  have hinj : ∀ 𝒯 : Finset (Finset (Fin (Fintype.card α))), (∀ S ∈ 𝒯, S ⊆ M) →
      Set.InjOn (fun S => M \ S) (𝒯 : Set (Finset (Fin (Fintype.card α)))) := by
    intro 𝒯 h S hS T hT hST
    have hST' : M \ S = M \ T := hST
    rw [← Finset.sdiff_sdiff_eq_self (h S hS), hST', Finset.sdiff_sdiff_eq_self (h T hT)]
  have hD : ∀ S ∈ 𝒟, S ⊆ M ∧ S.card = k - 1 ∧ S ∉ ∂ 𝒞 := by
    intro S hS
    have := h5 hS
    rw [mem_sdiff, mem_powersetCard] at this
    tauto
  refine ⟨𝒟.image fun S => M \ S, (powersetCard k M \ 𝒞).image fun S => M \ S, ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
    obtain ⟨a1, a2, -⟩ := hD T hT
    rw [card_sdiff_of_subset a1, hMc, a2]; omega
  · intro S hS x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hS
    obtain ⟨a1, a2, a3⟩ := hD T hT
    rw [mem_sdiff] at hx
    refine mem_image.2 ⟨insert x T, ?_, ?_⟩
    · rw [mem_sdiff, mem_powersetCard]
      refine ⟨⟨insert_subset hx.1 a1, by rw [card_insert_of_notMem hx.2]; omega⟩, fun h => a3 ?_⟩
      exact mem_shadow_iff_insert_mem.2 ⟨x, hx.2, h⟩
    · ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
  · rw [card_image_of_injOn (hinj 𝒟 fun S hS => (hD S hS).1), h6]
  · rw [card_image_of_injOn (hinj _ fun S hS => (mem_powersetCard.1 (mem_sdiff.1 hS).1).1),
      card_sdiff_of_subset (fun S hS => mem_powersetCard.2 ⟨hs S hS, h1.1 hS⟩), card_powersetCard, hMc, h2]
    omega
end gen

end ArStar
