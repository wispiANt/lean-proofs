module

public import ArStar.CZ
public import ArStar.Basic

@[expose] public section

/-! The lower bound (Theorem 4.3 of the paper). -/

namespace ArStar

open Finset

lemma rainbow_of_finset {ι : Type*} {m : ℕ} {φ : ZMod m → ℕ} (A : Finset ι) (x : ι → ZMod m)
    (h0 : A.Nonempty) (h1 : ∀ i ∈ A, x i ≠ 0) (h2 : Set.InjOn (fun i => φ (x i)) A)
    (h3 : ∑ i ∈ A, x i = 0) : HasRainbowZeroSum φ := by
  refine ⟨A.card, fun i => x (A.equivFin.symm i), card_pos.2 h0,
    fun i => h1 _ (A.equivFin.symm i).2, ?_, ?_⟩
  · intro i j h
    exact A.equivFin.symm.injective (Subtype.ext (h2 (A.equivFin.symm i).2 (A.equivFin.symm j).2 h))
  · rw [Equiv.sum_comp A.equivFin.symm (fun i : A => x i), ← h3]
    exact Finset.sum_coe_sort A x

section
variable {r : ℕ}

/-- Colour of a set without the special point. -/
def low (m : ℕ) (φ : ZMod m → ℕ) (S : Finset (Fin r)) : ℕ :=
  if S.card = m then 2 * Encodable.encode S + 1 else 2 * φ S.card

/-- The colouring of the lower bound. -/
def lowCol (m : ℕ) (φ : ZMod m → ℕ) (v : Fin r) (S : Finset (Fin r)) : ℕ :=
  if v ∈ S then low m φ Sᶜ else low m φ S

lemma lowCol_free {m : ℕ} (hm : 0 < m) (hr : r ≤ 2 * m) {φ : ZMod m → ℕ} (hφ : ¬ HasRainbowZeroSum φ)
    (v : Fin r) : ¬ HasRainbowPartition (lowCol m φ v) := by
  classical
  rintro ⟨P, hP2, hinj⟩
  obtain ⟨S0, hS0, hv⟩ := P.exists_mem (mem_univ v)
  set Q := P.parts.erase S0 with hQ
  have hQm : ∀ S ∈ Q, S ∈ P.parts ∧ S ≠ S0 := fun S hS => ⟨mem_of_mem_erase hS, ne_of_mem_erase hS⟩
  have hvQ : ∀ S ∈ Q, v ∉ S := by
    intro S hS h
    exact (hQm S hS).2 (P.eq_of_mem_parts (hQm S hS).1 hS0 h hv)
  have hpos : ∀ S ∈ P.parts, 0 < S.card := fun S hS => card_pos.2 (P.nonempty_of_mem_parts hS)
  have hQne : Q.Nonempty := by
    rw [← card_pos, hQ, card_erase_of_mem hS0]; omega
  have hsum : S0.card + ∑ S ∈ Q, S.card = r := by
    have := P.sum_card_parts
    rw [← add_sum_erase _ _ hS0, card_univ, Fintype.card_fin] at this
    exact this
  have hU : S0ᶜ.card = ∑ S ∈ Q, S.card := by rw [card_compl, Fintype.card_fin]; omega
  have hle : ∀ S ∈ Q, S.card ≤ ∑ S ∈ Q, S.card := fun S hS =>
    single_le_sum (f := fun S : Finset (Fin r) => S.card) (fun _ _ => Nat.zero_le _) hS
  have h0 := hpos _ hS0
  have hz : ∀ a : ℕ, 0 < a → a < 2 * m → a ≠ m → (a : ZMod m) ≠ 0 := by
    intro a a1 a2 a3 h
    rw [ZMod.natCast_eq_zero_iff] at h
    obtain ⟨c, rfl⟩ := h
    have : c < 2 := by by_contra h; nlinarith
    interval_cases c
    · omega
    · omega
  have hfQ : ∀ S ∈ Q, lowCol m φ v S = low m φ S := fun S hS => by
    unfold lowCol; rw [ite_eq_right (hvQ S hS)]
  have hf0 : lowCol m φ v S0 = low m φ S0ᶜ := by unfold lowCol; rw [ite_eq_left hv]
  by_cases hUm : S0ᶜ.card = m
  · have hne : ∀ S ∈ Q, S.card ≠ m := by
      intro S hS h
      have h1 : S ⊆ S0ᶜ := by
        rw [subset_compl_iff_disjoint_right]
        exact P.disjoint (hQm S hS).1 hS0 (hQm S hS).2
      have h2 : S = S0ᶜ := eq_of_subset_of_card_le h1 (by omega)
      exact (hQm S hS).2 (hinj (hQm S hS).1 hS0 (by rw [hfQ S hS, hf0, h2]))
    refine hφ (rainbow_of_finset Q (fun S => (S.card : ZMod m)) hQne ?_ ?_ ?_)
    · intro S hS
      have := hle S hS; have := hpos S (hQm S hS).1
      exact hz _ this (by omega) (hne S hS)
    · intro S hS S' hS' h
      refine hinj (hQm S hS).1 (hQm S' hS').1 ?_
      rw [hfQ S hS, hfQ S' hS']
      unfold low
      rw [ite_eq_right (hne S hS), ite_eq_right (hne S' hS')]
      exact congrArg (2 * ·) h
    · rw [← Nat.cast_sum, ← hU, hUm, ZMod.natCast_self]
  · set Q' := Q.filter fun S => S.card ≠ m with hQ'
    have hm' : ∀ S ∈ Q', S ∈ Q ∧ S.card ≠ m := fun S hS => mem_filter.1 hS
    have hS0Q : S0 ∉ Q' := fun h => (hQm S0 (hm' S0 h).1).2 rfl
    have hUz : ((S0ᶜ.card : ℕ) : ZMod m) ≠ 0 := by
      obtain ⟨S, hS⟩ := hQne
      have := hle S hS; have := hpos S (hQm S hS).1
      exact hz _ (by omega) (by omega) hUm
    let x : Finset (Fin r) → ZMod m := fun S => if S = S0 then -(S0ᶜ.card : ZMod m) else (S.card : ZMod m)
    have hx0 : x S0 = -(S0ᶜ.card : ZMod m) := by simp [x]
    have hxQ : ∀ S ∈ Q, x S = (S.card : ZMod m) := fun S hS => by
      simp only [x]; rw [ite_eq_right (hQm S hS).2]
    have hcol : ∀ S ∈ insert S0 Q', S ∈ P.parts ∧ lowCol m φ v S = 2 * φ (x S) := by
      intro S hS
      rcases mem_insert.1 hS with rfl | hS
      · refine ⟨hS0, ?_⟩
        rw [hf0, hx0, free_neg hφ hUz]; unfold low; rw [ite_eq_right hUm]
      · obtain ⟨h1, h2⟩ := hm' S hS
        refine ⟨(hQm S h1).1, ?_⟩
        rw [hfQ S h1, hxQ S h1]; unfold low; rw [ite_eq_right h2]
    refine hφ (rainbow_of_finset (insert S0 Q') x (insert_nonempty _ _) ?_ ?_ ?_)
    · intro S hS
      rcases mem_insert.1 hS with rfl | hS
      · rw [hx0]; exact neg_ne_zero.2 hUz
      · obtain ⟨h1, h2⟩ := hm' S hS
        rw [hxQ S h1]
        have := hle S h1; have := hpos S (hQm S h1).1
        exact hz _ this (by omega) h2
    · intro S hS S' hS' h
      obtain ⟨a1, a2⟩ := hcol S hS
      obtain ⟨b1, b2⟩ := hcol S' hS'
      refine hinj a1 b1 ?_
      rw [a2, b2]; exact congrArg (2 * ·) h
    · rw [sum_insert hS0Q, hx0, sum_congr rfl fun S hS => hxQ S (hm' S hS).1, hU, Nat.cast_sum,
        ← sum_filter_add_sum_filter_not Q (fun S => S.card ≠ m)]
      have : ∑ S ∈ Q with ¬ S.card ≠ m, (S.card : ZMod m) = 0 := by
        refine sum_eq_zero fun S hS => ?_
        have := (mem_filter.1 hS).2
        rw [not_not] at this
        rw [this, ZMod.natCast_self]
      rw [this, add_zero, neg_add_cancel]

lemma lowCol_card {m : ℕ} (hm : 0 < m) (hmr : m ≤ r) {φ : ZMod m → ℕ} (hφ : ¬ HasRainbowZeroSum φ)
    (v : Fin r) : (r - 1).choose m + (φ '' {x | x ≠ 0}).ncard ≤ numColours (lowCol m φ v) := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hXc : ({v}ᶜ : Finset (Fin r)).card = r - 1 := by
    rw [card_compl, Fintype.card_fin, card_singleton]
  have hval : ∀ S ⊆ ({v}ᶜ : Finset (Fin r)), S ≠ ∅ →
      low m φ S ∈ (univ.filter fun S : Finset (Fin r) => S ≠ ∅ ∧ S ≠ univ).image (lowCol m φ v) := by
    intro S h1 h2
    have hv : v ∉ S := fun h => by simpa using h1 h
    refine mem_image.2 ⟨S, mem_filter.2 ⟨mem_univ _, h2, fun h => hv (h ▸ mem_univ v)⟩, ?_⟩
    unfold lowCol; rw [ite_eq_right hv]
  let A := (powersetCard m ({v}ᶜ : Finset (Fin r))).image fun S => 2 * Encodable.encode S + 1
  let E := ((univ : Finset (ZMod m)).filter fun x => x ≠ 0).image fun x => 2 * φ x
  have hA : A.card = (r - 1).choose m := by
    rw [card_image_of_injective _ (fun S S' h => Encodable.encode_injective (by
      have h' : 2 * Encodable.encode S + 1 = 2 * Encodable.encode S' + 1 := h
      omega)),
      card_powersetCard, hXc]
  have hE : E.card = (φ '' {x | x ≠ 0}).ncard := by
    have h1 : E = (((univ : Finset (ZMod m)).filter fun x => x ≠ 0).image φ).image fun i => 2 * i := by
      rw [image_image]; rfl
    rw [h1, card_image_of_injective _ (fun a b h => by
      have h' : 2 * a = 2 * b := h
      omega), ← Set.ncard_coe_finset]
    congr 1; ext i; simp
  have hd : Disjoint A E := by
    rw [Finset.disjoint_left]; intro i h1 h2
    obtain ⟨S, -, h3⟩ := mem_image.1 h1
    obtain ⟨x, -, h4⟩ := mem_image.1 h2
    omega
  rw [← hA, ← hE, ← card_union_of_disjoint hd]
  refine card_le_card (union_subset ?_ ?_)
  · intro i hi
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hi
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    have h := hval S h1 (by rintro rfl; simp at h2; omega)
    unfold low at h; rwa [ite_eq_left h2] at h
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    have hx0 : x ≠ 0 := (mem_filter.1 hx).2
    have h1 := x.val_lt
    have h2 : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 ((ZMod.val_eq_zero x).1 h)
    obtain ⟨S, hS1, hS2⟩ := exists_subset_card_eq (s := ({v}ᶜ : Finset (Fin r))) (n := x.val) (by omega)
    have h := hval S hS1 (by rintro rfl; simp at hS2; omega)
    unfold low at h
    rw [ite_eq_right (by omega), hS2, ZMod.natCast_zmod_val] at h
    exact h

end

/-- The numbers of colours are bounded. -/
lemma arStar_bddAbove (r : ℕ) :
    BddAbove {n | ∃ f : Finset (Fin r) → ℕ, ¬ HasRainbowPartition f ∧ numColours f = n} := by
  refine ⟨Fintype.card (Finset (Fin r)), ?_⟩
  rintro n ⟨f, -, rfl⟩
  exact card_image_le.trans (card_le_univ _)

/-- A colouring with one colour has no rainbow partition. -/
lemma arStar_nonempty (r : ℕ) :
    {n | ∃ f : Finset (Fin r) → ℕ, ¬ HasRainbowPartition f ∧ numColours f = n}.Nonempty := by
  refine ⟨_, fun _ => 0, ?_, rfl⟩
  rintro ⟨P, h1, h2⟩
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < P.parts.card)
  exact hab (h2 ha hb rfl)

/-- `ar*(r)` is attained. -/
lemma exists_arStar (r : ℕ) :
    ∃ f : Finset (Fin r) → ℕ, ¬ HasRainbowPartition f ∧ numColours f = arStar r :=
  Nat.sSup_mem (arStar_nonempty r) (arStar_bddAbove r)

/-- Theorem 4.3 of the paper. -/
theorem arStar_ge {r : ℕ} (hr : 1 ≤ r) :
    (r - 1).choose ((r + 1) / 2) + cZ ((r + 1) / 2) ≤ arStar r := by
  have hm : 0 < (r + 1) / 2 := by omega
  obtain ⟨φ, h1, h2⟩ := exists_cZ hm
  rw [← h2]
  exact (lowCol_card hm (by omega) h1 ⟨0, hr⟩).trans
    (le_csSup (arStar_bddAbove r) ⟨_, lowCol_free hm (by omega) h1 _, rfl⟩)

end ArStar
