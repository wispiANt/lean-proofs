module

public import Plagne.Kn
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section


/-! # The statement `P`, transfer to subgroups, and subgroups of given order -/

open Finset
open scoped Pointwise

namespace Plagne

universe w

/-- Restricted doubling loses at most two against `u`. -/
def P (G : Type*) [AddCommGroup G] [Finite G] : Prop :=
  ∀ A : Finset G, A.Nonempty → u (Nat.card G) #A ≤ #(rs A) + 2

variable {G : Type*} [AddCommGroup G]

lemma P_of_le_two [Finite G] (h : ∀ A : Finset G, 3 ≤ #A → u (Nat.card G) #A ≤ #(rs A) + 2) :
    P G := by
  classical
  intro A hA
  by_cases h3 : 3 ≤ #A
  · exact h A h3
  · have := u_le_two_mul (Nat.card G) (card_pos.mpr hA)
    by_cases h2 : 2 ≤ #A
    · have := card_pos.mpr (rs_nonempty h2); omega
    · omega

/-- A set inside a coset `x + H` has a copy in `H` with the same sizes. -/
lemma sub_copy [DecidableEq G] {H : AddSubgroup G} {x : G} {X : Finset G} (hX : ∀ y ∈ X, y - x ∈ H) :
    ∃ X' : Finset H, #X' = #X ∧ #(rs X') = #(rs X) ∧ #(X' + X') = #(X + X) := by
  classical
  set Y := X.image (· + -x) with hY
  have hYH : ∀ y ∈ Y, y ∈ H := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    simpa [sub_eq_add_neg] using hX z hz
  set X' : Finset H := Y.subtype (· ∈ H)
  have hmap : X'.image H.subtype = Y := by
    rw [← subtype_map_of_mem hYH, map_eq_image]; rfl
  have inj : Function.Injective H.subtype := Subtype.val_injective
  refine ⟨X', ?_, ?_, ?_⟩
  · rw [← card_image_of_injective _ inj, hmap, hY, card_image_of_injective _ (add_left_injective _)]
  · rw [← card_image_of_injective _ inj, ← rs_image _ inj, hmap, hY, card_rs_translate]
  · rw [← card_image_of_injective _ inj, image_add, hmap, hY, add_image_translate,
      card_image_of_injective _ (add_left_injective _)]

lemma P_sub [Finite G] {H : AddSubgroup G} (hP : P H) {x : G} {X : Finset G}
    (hX : ∀ y ∈ X, y - x ∈ H) (hne : X.Nonempty) : u (Nat.card H) #X ≤ #(rs X) + 2 := by
  classical
  obtain ⟨X', h1, h2, -⟩ := sub_copy hX
  rw [← h1, ← h2]
  exact hP X' (card_pos.mp (h1 ▸ card_pos.mpr hne))

lemma kn_sub [Finite G] [DecidableEq G] {H : AddSubgroup G} {x : G} {X : Finset G}
    (hX : ∀ y ∈ X, y - x ∈ H) (hne : X.Nonempty) : u (Nat.card H) #X ≤ #(X + X) := by
  obtain ⟨X', h1, -, h3⟩ := sub_copy hX
  rw [← h1, ← h3]
  exact u_le_card_add (card_pos.mp (h1 ▸ card_pos.mpr hne))

lemma P_of_equiv {G' : Type*} [AddCommGroup G'] [Finite G] [Finite G'] (e : G ≃+ G')
    (h : P G') : P G := by
  classical
  intro A hA
  have inj : Function.Injective (e : G →+ G') := e.injective
  have := h (A.image (e : G →+ G')) (hA.image _)
  rwa [rs_image _ inj, card_image_of_injective _ inj, card_image_of_injective _ inj,
    Nat.card_congr e.toEquiv.symm] at this

/-! ### Subgroups of every order -/

theorem exists_card_eq : ∀ (n : ℕ) (G : Type w) [AddCommGroup G] [Finite G], Nat.card G = n →
    ∀ d, d ∣ n → ∃ H : AddSubgroup G, Nat.card H = d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn d hd
  by_cases d1 : d = 1
  · exact ⟨⊥, by simp [d1]⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd d1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := G) p (hn ▸ hpd.trans hd)
  set C := AddSubgroup.zmultiples g
  have hC : Nat.card C = p := by rw [Nat.card_zmultiples, hg]
  have hQ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C
  rw [hC] at hQ
  have npos : 0 < n := hn ▸ Nat.card_pos
  have hlt : Nat.card (G ⧸ C) < n := by
    have := hp.two_le
    rw [← hn, hQ]
    have : 0 < Nat.card (G ⧸ C) := Nat.card_pos
    nlinarith
  obtain ⟨d', rfl⟩ := hpd
  have hd' : d' ∣ Nat.card (G ⧸ C) := by
    rw [hn] at hQ
    rw [hQ, mul_comm p] at hd
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos hd
  obtain ⟨H', hH'⟩ := ih _ hlt (G ⧸ C) rfl d' hd'
  refine ⟨H'.comap (QuotientAddGroup.mk' C), ?_⟩
  have i1 := (H'.comap (QuotientAddGroup.mk' C)).card_mul_index
  have i2 := H'.card_mul_index
  rw [AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective C)] at i1
  have ipos : 0 < H'.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  rw [hQ, ← i2, hH'] at i1
  have : Nat.card (H'.comap (QuotientAddGroup.mk' C)) * H'.index = (p * d') * H'.index := by
    rw [i1]; ring
  exact Nat.eq_of_mul_eq_mul_right ipos this

/-! ### Index two -/

lemma index_two_sub {G₀ : AddSubgroup G} (h : G₀.index = 2) {x y : G} (hx : x ∉ G₀) (hy : y ∉ G₀) :
    x - y ∈ G₀ := by
  rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two h]
  simp [hx, hy]

lemma index_two_add {G₀ : AddSubgroup G} (h : G₀.index = 2) {x y : G} (hx : x ∉ G₀) (hy : y ∉ G₀) :
    x + y ∈ G₀ := by
  rw [AddSubgroup.add_mem_iff_of_index_two h]
  simp [hx, hy]

lemma index_two_add_not {G₀ : AddSubgroup G} (h : G₀.index = 2) {x y : G} (hx : x ∈ G₀)
    (hy : y ∉ G₀) : x + y ∉ G₀ := by
  rw [AddSubgroup.add_mem_iff_of_index_two h]
  simp [hx, hy]

lemma exists_index_two [Finite G] (h : 2 ∣ Nat.card G) :
    ∃ G₀ : AddSubgroup G, G₀.index = 2 ∧ Nat.card G₀ * 2 = Nat.card G := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨G₀, hG₀⟩ := exists_card_eq _ G rfl k (Dvd.intro_left 2 hk.symm)
  have i := G₀.card_mul_index
  rw [hG₀, hk] at i
  have kpos : 0 < k := by
    have : 0 < Nat.card G := Nat.card_pos
    omega
  have : G₀.index = 2 := by
    have : k * G₀.index = k * 2 := by rw [i]; ring
    exact Nat.eq_of_mul_eq_mul_left kpos this
  exact ⟨G₀, this, by rw [hG₀, hk]; ring⟩

end Plagne
