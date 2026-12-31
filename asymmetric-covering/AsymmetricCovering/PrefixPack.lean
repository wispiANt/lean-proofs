module
public import AsymmetricCovering.SuffixSlack
public import AsymmetricCovering.Modulus
import Mathlib.Data.Finset.Sigma

/-! Binary blocks and transport to the original ordering. -/
@[expose] public section
namespace AsymmetricCovering.Prefix
open Finset
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D] {t R : ℕ}

abbrev Blocks (D : Type) (t : ℕ) := D → Word t

def shape (x : Blocks D t) := univ.filter (fun i => (x i).card % 2 = 1)

def pack (x : Blocks D t) : Word (Fintype.card D * t) :=
  (univ.sigma x).map (Fintype.equivFinOfCardEq (by simp)).toEmbedding

omit [DecidableEq D] in
theorem pack_card (x : Blocks D t) : (pack x).card = ∑ i, (x i).card := by
  rw [pack,card_map,card_sigma]

theorem blocks_card (D : Type) [Fintype D] [DecidableEq D] (t : ℕ) :
    Fintype.card (Blocks D t) = 2^(Fintype.card D*t) := by
  simp [Blocks, Word, mul_comm (Fintype.card D) t, pow_mul]

theorem pack_surj : Function.Surjective (pack (D := D) (t := t)) := by
  have hi : Function.Injective (pack (D := D) (t := t)) := by
    intro x y h
    have he : univ.sigma x = univ.sigma y := map_injective _ h
    funext i
    ext j
    simpa using (show Sigma.mk i j ∈ univ.sigma x ↔ Sigma.mk i j ∈ univ.sigma y by rw [he])
  exact (Fintype.bijective_iff_injective_and_card pack).mpr
    ⟨hi,by rw [blocks_card]; simp [Word]⟩ |>.2

def reaches (x y : Blocks D t) (R : ℕ) :=
  (∀ i, x i ⊆ y i) ∧ ∑ i, (y i \ x i).card = R

omit [DecidableEq D] in
theorem pack_reaches {x y : Blocks D t} (h : reaches x y R) :
    pack x ⊆ pack y ∧ (pack y \ pack x).card ≤ R := by
  have hs : pack x ⊆ pack y := map_subset_map.mpr (sigma_mono Subset.rfl h.1)
  refine ⟨hs,?_⟩
  rw [card_sdiff_of_subset hs,pack_card,pack_card,tsub_le_iff_right,← h.2,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [card_sdiff_add_card_eq_card (h.1 i)]

theorem to_family {I : Type} [Fintype I] [Nonempty I] (C B : I → Finset (Blocks D t))
    {a b : ℝ}
    (good : ∀ i, ∀ x ∉ B i, ∃ y ∈ C i, reaches x y R)
    (hc : (∑ i, ((C i).card : ℝ)) ≤ Fintype.card I * ((2:ℝ)^(Fintype.card D*t)*a))
    (hb : (∑ i, ((B i).card : ℝ)) ≤ Fintype.card I * ((2:ℝ)^(Fintype.card D*t)*b)) :
    PrefixFamily (Fintype.card D*t) R a b := by
  refine ⟨I,inferInstance,inferInstance,fun i => (C i).image pack,fun i => (B i).image pack,?_,?_,?_⟩
  · intro i w hw
    obtain ⟨x,rfl⟩ := pack_surj w
    obtain ⟨y,hy,hr⟩ := good i x (fun h => hw (mem_image_of_mem _ h))
    exact ⟨_,mem_image_of_mem _ hy,pack_reaches hr⟩
  · exact le_trans (sum_le_sum fun i _ => Nat.cast_le.mpr card_image_le) hc
  · exact le_trans (sum_le_sum fun i _ => Nat.cast_le.mpr card_image_le) hb

end
end AsymmetricCovering.Prefix
