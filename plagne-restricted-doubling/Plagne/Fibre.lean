module

public import Plagne.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section


/-! # Fibres over a quotient `G ⧸ H` with a finite carrier `K` of `H` -/

open Finset
open scoped Pointwise Classical

namespace Plagne

variable {G : Type*} [AddCommGroup G] {H : AddSubgroup G} {K : Finset G}

local notation "π" => QuotientAddGroup.mk' H

lemma mk_eq_iff {a b : G} : π a = π b ↔ b - a ∈ H := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  rw [neg_add_eq_sub]

/-- The coset over `π a₀`, as a finset. -/
lemma mem_coset (hK : ∀ g, g ∈ K ↔ g ∈ H) (a₀ w : G) :
    w ∈ K.image (a₀ + ·) ↔ π w = π a₀ := by
  rw [mem_image, mk_eq_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩; simpa using H.neg_mem ((hK g).mp hg)
  · intro h; exact ⟨w - a₀, (hK _).mpr (by simpa [neg_sub] using H.neg_mem h), by abel⟩

lemma card_coset (a₀ : G) : #(K.image (a₀ + ·)) = #K :=
  card_image_of_injective _ (add_right_injective a₀)

lemma fibre_le (hK : ∀ g, g ∈ K ↔ g ∈ H) {F : Finset G} {γ : G ⧸ H}
    (hF : ∀ a ∈ F, π a = γ) : #F ≤ #K := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  calc #F ≤ #(K.image (a₀ + ·)) := card_le_card fun w hw =>
        (mem_coset hK a₀ w).mpr ((hF w hw).trans (hF a₀ ha₀).symm)
    _ = #K := card_coset a₀

/-- If the sizes of two fibres sum to more than `|K|`, their sum fills the coset over `γ + δ`. -/
lemma fibre_add_full (hK : ∀ g, g ∈ K ↔ g ∈ H) {X Y : Finset G} {γ δ : G ⧸ H}
    (hX : ∀ a ∈ X, π a = γ) (hY : ∀ b ∈ Y, π b = δ) (hc : #K < #X + #Y) {z : G}
    (hz : π z = γ + δ) : ∃ a ∈ X, ∃ b ∈ Y, a + b = z := by
  have hYK := fibre_le hK hY
  obtain ⟨a₀, ha₀⟩ : X.Nonempty := by
    rw [← card_pos]; omega
  set W := K.image (a₀ + ·)
  have sX : X ⊆ W := fun w hw => (mem_coset hK a₀ w).mpr ((hX w hw).trans (hX a₀ ha₀).symm)
  have sY : Y.image (z - ·) ⊆ W := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
    rw [mem_coset hK, map_sub, hz, hY b hb, hX a₀ ha₀]; abel
  have cY : #(Y.image (z - ·)) = #Y := card_image_of_injective _ (sub_right_injective)
  by_contra hno
  have disj : Disjoint X (Y.image (z - ·)) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha'
    exact hno ⟨_, ha, b, hb, by abel⟩
  have := card_le_card (union_subset sX sY)
  rw [card_union_of_disjoint disj, card_coset, cY] at this
  omega

/-- If some element over `γ + γ` is not a restricted sum of `F` (a subset of the fibre over `γ`),
then `2|F| ≤ |K| + t` with `t` the number of elements of order at most two in `K`. -/
lemma fibre_pairing (hK : ∀ g, g ∈ K ↔ g ∈ H) {F : Finset G} {γ : G ⧸ H}
    (hF : ∀ a ∈ F, π a = γ) {z : G} (hz : π z = γ + γ) (hzF : z ∉ rs F) :
    2 * #F ≤ #K + #(K.filter fun g => g + g = 0) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  set W := K.image (a₀ + ·)
  have inW : ∀ w, π w = γ → w ∈ W := fun w hw =>
    (mem_coset hK a₀ w).mpr (hw.trans (hF a₀ ha₀).symm)
  set Sol := W.filter fun w => w + w = z
  set Q := F.filter fun a => ¬ (a + a = z)
  have hQ : Q ⊆ W \ Sol := by
    intro a ha
    simp only [Q, mem_filter] at ha
    simp only [Sol, mem_sdiff, mem_filter, not_and]
    exact ⟨inW a (hF a ha.1), fun _ => ha.2⟩
  have hQ' : Q.image (z - ·) ⊆ W \ Sol := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    simp only [Q, mem_filter] at ha
    simp only [Sol, mem_sdiff, mem_filter, not_and]
    refine ⟨inW _ (by rw [map_sub, hz, hF a ha.1]; abel), fun _ h => ha.2 ?_⟩
    calc a + a = z + z - ((z - a) + (z - a)) := by abel
      _ = z + z - z := by rw [h]
      _ = z := by abel
  have disj : Disjoint Q (Q.image (z - ·)) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, e⟩ := mem_image.mp ha'
    simp only [Q, mem_filter] at ha hb
    apply hzF
    refine mem_rs.mpr ⟨b, hb.1, a, ha.1, ?_, by rw [← e]; abel⟩
    intro hab
    apply hb.2
    rw [← e] at hab
    nth_rewrite 2 [hab]
    abel
  have c1 : #(Q ∪ Q.image (z - ·)) ≤ #(W \ Sol) := card_le_card (union_subset hQ hQ')
  have c1a : #(Q ∪ Q.image (z - ·)) = #Q + #Q := by
    rw [card_union_of_disjoint disj, card_image_of_injective _ sub_right_injective]
  have c1b : #(W \ Sol) + #Sol = #K := by
    rw [card_sdiff_add_card_eq_card (filter_subset _ _), card_coset]
  have c2 : #F ≤ #Q + #Sol := by
    rw [← card_filter_add_card_filter_not (s := F) (fun a => a + a = z)]
    have : #(F.filter fun a => a + a = z) ≤ #Sol := card_le_card (by
      intro a ha
      simp only [mem_filter] at ha
      simp only [Sol, mem_filter]
      exact ⟨inW a (hF a ha.1), ha.2⟩)
    simp only [Q]; omega
  have c3 : #Sol ≤ #(K.filter fun g => g + g = 0) := by
    rcases Sol.eq_empty_or_nonempty with h | ⟨w₀, hw₀⟩
    · rw [h]; simp
    have hw₀' := mem_filter.mp hw₀
    apply card_le_card_of_injOn (fun w => w - w₀)
    · intro w hw
      have hw' := mem_filter.mp hw
      simp only [coe_filter, Set.mem_setOf_eq]
      refine ⟨(hK _).mpr ?_, ?_⟩
      · have h1 := (mem_coset hK a₀ w).mp hw'.1
        have h2 := (mem_coset hK a₀ w₀).mp hw₀'.1
        exact mk_eq_iff.mp (h2.trans h1.symm)
      · have : w - w₀ + (w - w₀) = (w + w) - (w₀ + w₀) := by abel
        rw [this, hw'.2, hw₀'.2, sub_self]
    · intro x _ y _ h
      exact sub_left_injective h
  omega

end Plagne
