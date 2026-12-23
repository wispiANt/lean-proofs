module

public import ArStar.Exchange
public import ArStar.CZ

@[expose] public section

/-! Three points of different colours cost many top representatives, and `c(m) ≥ 2` for `m ≥ 4`. -/

namespace ArStar

open Finset

lemma pascal2 {k : ℕ} (hk : 3 ≤ k) : (2 * k).choose (k - 1) =
    (2 * k - 2).choose (k - 1) + 2 * (2 * k - 2).choose (k - 2) + (2 * k - 2).choose (k - 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, 2 * (j + 3) = N + 1 + 1 := ⟨2 * j + 4, by omega⟩
  rw [hN, show N + 1 + 1 - 2 = N by omega, show j + 3 - 1 = j + 1 + 1 by omega,
    show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega]
  simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one]
  ring

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma three_singles {k : ℕ} (hk : 3 ≤ k) (hW : Fintype.card W = 2 * k + 1) {f : Finset W → ℕ}
    (hf : Good f) {F : Finset (Finset W)}
    (hF : ∀ S ∈ F, S.card = k ∧ ∀ E : Finset W, E ≠ ∅ → E ≠ univ → f E = f S → k ≤ E.card)
    (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) {x y z : W} (hxy : f {x} ≠ f {y}) (hxz : f {x} ≠ f {z})
    (hyz : f {y} ≠ f {z}) : F.card + (2 * k - 2).choose (k - 2) ≤ (2 * k).choose (k - 1) := by
  classical
  set t : Finset W := {x, y, z} with ht
  have hne1 : x ≠ y := fun h => hxy (by rw [h])
  have hne2 : x ≠ z := fun h => hxz (by rw [h])
  have hne3 : y ≠ z := fun h => hyz (by rw [h])
  have htc : t.card = 3 := card_eq_three.2 ⟨x, y, z, hne1, hne2, hne3, rfl⟩
  have hdiff : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → f {p} ≠ f {q} := by
    intro p hp q hq hpq
    simp only [ht, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hpq
      | assumption
      | exact Ne.symm (by assumption)
  -- the split property
  have hsplit : ∀ S ∈ F, ∀ p ∈ S, f (S.erase p) = f {p} := by
    intro S hS p hp
    obtain ⟨h1, h2⟩ := hF S hS
    have hu : S.erase p ∪ {p} = S := by rw [union_comm, ← insert_eq, insert_erase hp]
    have hc := card_erase_of_mem hp
    have h0 : S.erase p ≠ ∅ := by rw [← nonempty_iff_ne_empty, ← card_pos]; omega
    have hSu : S ≠ univ := fun h => by rw [h, card_univ, hW] at h1; omega
    refine hf.split h0 (singleton_ne_empty p) (by simp) (by rw [hu]; exact hSu) ?_ ?_
    · rw [hu]; intro h
      have := h2 _ h0 (fun h' => by rw [h', card_univ, hW] at hc; omega) h.symm; omega
    · rw [hu]; intro h
      have := h2 {p} (singleton_ne_empty p) (fun h' => by
        have := congrArg card h'; rw [card_singleton, card_univ, hW] at this; omega) h.symm
      rw [card_singleton] at this; omega
  let ψ : Finset W → Finset W := fun S => if Disjoint S t then (S ∪ t)ᶜ else S \ t
  have hψ1 : ∀ S, Disjoint S t → ψ S = (S ∪ t)ᶜ := fun S h => ite_eq_left h
  have hψ2 : ∀ S, ¬ Disjoint S t → ψ S = S \ t := fun S h => ite_eq_right h
  have hcs : ∀ S : Finset W, (S \ t).card + (S ∩ t).card = S.card := fun S =>
    card_sdiff_add_card_inter S t
  have hmaps : ∀ S ∈ F, ψ S ∈ powersetCard (k - 1) tᶜ ∪ (powersetCard (k - 2) tᶜ ∪
      powersetCard (k - 3) tᶜ) := by
    intro S hS
    have h1 := (hF S hS).1
    simp only [mem_union, mem_powersetCard]
    by_cases h : Disjoint S t
    · rw [hψ1 S h]
      refine Or.inr (Or.inl ⟨compl_subset_compl.2 subset_union_right, ?_⟩)
      rw [card_compl, card_union_of_disjoint h, hW, h1, htc]; omega
    · rw [hψ2 S h]
      have h2 : S \ t ⊆ tᶜ := by intro w hw; rw [mem_compl]; exact (mem_sdiff.1 hw).2
      have h3 := hcs S
      have h4 : (S ∩ t).card ≤ 3 := htc ▸ card_le_card inter_subset_right
      have h5 : 0 < (S ∩ t).card := by
        rw [card_pos, nonempty_iff_ne_empty]; intro h'; exact h (disjoint_iff_inter_eq_empty.2 h')
      have h6 : (S \ t).card = k - 1 ∨ (S \ t).card = k - 2 ∨ (S \ t).card = k - 3 := by omega
      rcases h6 with h6 | h6 | h6
      · exact Or.inl ⟨h2, h6⟩
      · exact Or.inr (Or.inl ⟨h2, h6⟩)
      · exact Or.inr (Or.inr ⟨h2, h6⟩)
  have hmix : ∀ S ∈ F, ∀ T ∈ F, Disjoint S t → ¬ Disjoint T t → ψ S ≠ ψ T := by
    intro S hS T hT h1 h2 h
    rw [hψ1 S h1, hψ2 T h2] at h
    refine hint S hS T hT ?_
    rw [Finset.disjoint_left]
    intro w hw hw'
    have hwt : w ∉ t := (Finset.disjoint_left.1 h1) hw
    have : w ∈ (S ∪ t)ᶜ := h ▸ mem_sdiff.2 ⟨hw', hwt⟩
    rw [mem_compl, mem_union] at this
    exact this (Or.inl hw)
  have hinj : Set.InjOn ψ F := by
    intro S hS T hT h
    rw [mem_coe] at hS hT
    by_cases h1 : Disjoint S t <;> by_cases h2 : Disjoint T t
    · rw [hψ1 S h1, hψ1 T h2] at h
      have h3 : S ∪ t = T ∪ t := compl_injective h
      rw [← union_sdiff_cancel_right h1, h3, union_sdiff_cancel_right h2]
    · exact absurd h (hmix S hS T hT h1 h2)
    · exact absurd h.symm (hmix T hT S hS h2 h1)
    · rw [hψ2 S h1, hψ2 T h2] at h
      by_contra hne
      have c1 := (hF S hS).1
      have c2 := (hF T hT).1
      have out : ∀ w, w ∉ t → (w ∈ S ↔ w ∈ T) := by
        intro w hw
        have : w ∈ S \ t ↔ w ∈ T \ t := by rw [h]
        simpa [hw] using this
      obtain ⟨p, hp⟩ : (S \ T).Nonempty := by
        rw [sdiff_nonempty]; intro h'; exact hne (eq_of_subset_of_card_le h' (by omega))
      obtain ⟨q, hq⟩ : (T \ S).Nonempty := by
        rw [sdiff_nonempty]; intro h'; exact hne (eq_of_subset_of_card_le h' (by omega)).symm
      rw [mem_sdiff] at hp hq
      have hpt : p ∈ t := by by_contra h'; exact hp.2 ((out p h').1 hp.1)
      have hqt : q ∈ t := by by_contra h'; exact hq.2 ((out q h').2 hq.1)
      have hpq : p ≠ q := fun h' => hp.2 (h' ▸ hq.1)
      -- the third point
      have hrest : ∀ w ∈ t, w ≠ p → w ≠ q → (w ∈ S ↔ w ∈ T) := by
        intro r hr hrp hrq
        have hteq : t = {p, q, r} := by
          refine (eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          · rw [htc, card_eq_three.2 ⟨p, q, r, hpq, hrp.symm, hrq.symm, rfl⟩]
        have hS' : (S ∩ t).card = 1 + if r ∈ S then 1 else 0 := by
          rw [hteq]
          by_cases hrS : r ∈ S
          · have : S ∩ {p, q, r} = {p, r} := by
              ext w; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · exact absurd h1 hq.2
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨hp.1, Or.inl rfl⟩
                · exact ⟨hrS, Or.inr (Or.inr rfl)⟩
            rw [this, card_pair hrp.symm]; simp [hrS]
          · have : S ∩ {p, q, r} = {p} := by
              ext w; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl⟩
                · rfl
                · exact absurd h1 hq.2
                · exact absurd h1 hrS
              · rintro rfl; exact ⟨hp.1, Or.inl rfl⟩
            rw [this, card_singleton]; simp [hrS]
        have hT' : (T ∩ t).card = 1 + if r ∈ T then 1 else 0 := by
          rw [hteq]
          by_cases hrS : r ∈ T
          · have : T ∩ {p, q, r} = {q, r} := by
              ext w; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl⟩
                · exact absurd h1 hp.2
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨hq.1, Or.inr (Or.inl rfl)⟩
                · exact ⟨hrS, Or.inr (Or.inr rfl)⟩
            rw [this, card_pair hrq.symm]; simp [hrS]
          · have : T ∩ {p, q, r} = {q} := by
              ext w; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl⟩
                · exact absurd h1 hp.2
                · rfl
                · exact absurd h1 hrS
              · rintro rfl; exact ⟨hq.1, Or.inr (Or.inl rfl)⟩
            rw [this, card_singleton]; simp [hrS]
        have a1 := hcs S; have a2 := hcs T
        rw [h] at a1
        have h9 : (if r ∈ S then 1 else 0) = (if r ∈ T then 1 else 0) := by omega
        by_cases hrS : r ∈ S <;> by_cases hrT : r ∈ T <;> simp [hrS, hrT] at h9 ⊢
      have heq : S.erase p = T.erase q := by
        ext w
        rw [mem_erase, mem_erase]
        by_cases h3 : w = p
        · subst h3; simp [hp.2]
        by_cases h4 : w = q
        · subst h4; simp [hq.2]
        by_cases h5 : w ∈ t
        · simp [h3, h4, hrest w h5 h3 h4]
        · simp [h3, h4, out w h5]
      exact hdiff p hpt q hqt hpq (by rw [← hsplit S hS p hp.1, ← hsplit T hT q hq.1, heq])
  have h1 := (card_le_card_of_injOn ψ hmaps hinj).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have htc' : tᶜ.card = 2 * k - 2 := by rw [card_compl, hW, htc]; omega
  rw [card_powersetCard, card_powersetCard, card_powersetCard, htc'] at h1
  have := pascal2 hk
  omega

/-- `c(m) ≥ 2` for `m ≥ 4`. -/
lemma two_le_cZ {m : ℕ} (hm : 4 ≤ m) : 2 ≤ cZ m := by
  classical
  let φ : ZMod m → ℕ := fun x => if x = 1 ∨ x = -1 then 0 else 1
  have hφ : ∀ x, φ x = 0 ∨ φ x = 1 := by intro x; simp only [φ]; split_ifs <;> simp
  have hfree : ¬ HasRainbowZeroSum φ := by
    refine free_of_triples ?_ ?_
    · intro x _
      have : (-x = 1 ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
        rw [neg_eq_iff_eq_neg, neg_inj]; tauto
      simp only [φ, this]
    · intro x y _ _ _
      rcases hφ x with h1 | h1 <;> rcases hφ y with h2 | h2 <;> rcases hφ (x + y) with h3 | h3 <;>
        simp [h1, h2, h3]
  have h1 : ((1 : ℕ) : ZMod m) ≠ 0 := cast_ne_zero' (by norm_num) (by omega)
  have h2 : ((2 : ℕ) : ZMod m) ≠ 0 := cast_ne_zero' (by norm_num) (by omega)
  have h3 : ((3 : ℕ) : ZMod m) ≠ 0 := cast_ne_zero' (by norm_num) (by omega)
  refine le_trans ?_ (le_cZ (by omega) hfree)
  have hsub : (({0, 1} : Finset ℕ) : Set ℕ) ⊆ φ '' {x | x ≠ 0} := by
    intro i hi
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact ⟨1, by simpa using h1, by simp [φ]⟩
    · refine ⟨2, by simpa using h2, ?_⟩
      have a1 : (2 : ZMod m) ≠ 1 := by
        intro h; apply h1; push_cast
        linear_combination h
      have a2 : (2 : ZMod m) ≠ -1 := by
        intro h; apply h3; push_cast
        linear_combination h
      simp [φ, a1, a2]
  haveI : NeZero m := ⟨by omega⟩
  calc 2 = (({0, 1} : Finset ℕ) : Set ℕ).ncard := by rw [Set.ncard_coe_finset]; rfl
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

end ArStar
