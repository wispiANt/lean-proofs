module

public import Mathlib.Data.Finset.Max
public import OneSymbol.Dimension

@[expose] public noncomputable section
namespace OneSymbol
open Finset
variable {n : ℕ} {K : Type} [Field K]

/-- Square-free convolution. The two terms must partition R. -/
def mulCoeff (f g : Coeff K n) (R : Finset (Fin n)) : K :=
  ∑ T : Finset (Fin n), if T ⊆ R then f (R \ T) * g T else 0

/-- Multiplication by the square-free monomial indexed by A. -/
def shift (A : Finset (Fin n)) (f : Coeff K n) : Coeff K n :=
  fun S => if A ⊆ S then f (S \ A) else 0

theorem read_coeff (f g : Coeff K n) (R : Finset (Fin n)) :
    mulCoeff (shift (univ \ R) f) g univ = mulCoeff f g R := by
  apply sum_congr rfl
  intro T _
  have h : (univ \ R) ⊆ (univ \ T) ↔ T ⊆ R := by
    constructor
    · intro ht x hx
      by_contra hn
      exact (mem_sdiff.mp (ht (mem_sdiff.mpr ⟨mem_univ x, hn⟩))).2 hx
    · intro ht x hx
      exact mem_sdiff.mpr ⟨mem_univ x, fun hxt => (mem_sdiff.mp hx).2 (ht hxt)⟩
  have e : (univ \ T) \ (univ \ R) = R \ T := by
    ext x
    simp [and_comm]
  by_cases ht : T ⊆ R <;> simp [shift, h, e, ht]

theorem square_zero (E : Submodule K (Coeff K n))
    (ideal : ∀ A f, f ∈ E → shift A f ∈ E)
    (top : ∀ f ∈ E, ∀ g ∈ E, mulCoeff f g univ = 0)
    {f g : Coeff K n} (hf : f ∈ E) (hg : g ∈ E) : mulCoeff f g = 0 := by
  funext R
  rw [← read_coeff]
  exact top _ (ideal _ _ hf) g hg

def Homogeneous (f : Coeff K n) (d : ℕ) : Prop :=
  ∀ X, f X ≠ 0 → X.card = d

/-- In the product lemma the minimizing term M has already been chosen.
An alternative partition would strictly decrease its overlap with A. -/
theorem isolate {f g : Coeff K n} {M T A J : Finset (Fin n)}
    (hf : f M ≠ 0) (hg : g T ≠ 0) (hd : Disjoint M T)
    (ha : Disjoint A T) (hj : Disjoint (M ∪ T) J)
    (hom : Homogeneous g T.card)
    (remove : ∀ Y, g Y ≠ 0 → M ∩ Y ⊆ A)
    (minimal : ∀ X, f X ≠ 0 → Disjoint X J → (M ∩ A).card ≤ (X ∩ A).card) :
    mulCoeff f g (M ∪ T) ≠ 0 := by
  unfold mulCoeff
  rw [sum_eq_single T]
  · have he : (M ∪ T) \ T = M := by
      ext i
      simp only [mem_sdiff, mem_union]
      have : i ∈ M → i ∉ T := fun hi => disjoint_left.mp hd hi
      tauto
    rw [ite_eq_left subset_union_right, he]
    exact mul_ne_zero hf hg
  · intro Y _ hy
    split
    next hY =>
      by_cases hgy : g Y = 0
      · rw [hgy, mul_zero]
      by_cases hfx : f ((M ∪ T) \ Y) = 0
      · rw [hfx, zero_mul]
      have hsub : ((M ∪ T) \ Y) ∩ A ⊆ M ∩ A := by
        intro i hi
        obtain ⟨hu, hiA⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨(mem_union.mp (mem_sdiff.mp hu).1).resolve_right
          (disjoint_left.mp ha hiA), hiA⟩
      have heq := eq_of_subset_of_card_le hsub
        (minimal _ hfx (Disjoint.mono_left sdiff_subset hj))
      exfalso
      apply hy
      apply eq_of_subset_of_card_le _ (hom Y hgy).ge
      intro i hi
      rcases mem_union.mp (hY hi) with hm | ht
      · have hx : i ∈ M ∩ A := mem_inter.mpr ⟨hm, remove Y hgy (mem_inter.mpr ⟨hm, hi⟩)⟩
        rw [← heq] at hx
        exact absurd hi (mem_sdiff.mp (mem_inter.mp hx).1).2
      · exact ht
    next => rfl
  · simp

/-- Exclusion lemma. Maximize a certified lower bound on the overlap. -/
theorem exclusion {S C : Finset (Fin n)} (A : Finset (Fin n)) (L : ℕ)
    (f : Coeff K n) (hs : f S ≠ 0) (hd : Disjoint S C) :
    ∃ J ⊆ C, J.card ≤ L * A.card ∧
      ∀ B : Finset (Fin n), B ⊆ C \ J → B.card ≤ L →
      ∃ M, f M ≠ 0 ∧ Disjoint M J ∧ Disjoint M B ∧
        ∀ X, f X ≠ 0 → Disjoint X J → (M ∩ A).card ≤ (X ∩ A).card := by
  classical
  let good := fun r : ℕ => ∃ J ⊆ C, J.card ≤ L * r ∧
    ∀ X, f X ≠ 0 → Disjoint X J → r ≤ (X ∩ A).card
  have bound : ∀ r, good r → r ≤ A.card := by
    rintro r ⟨J, hJ, _, h⟩
    exact (h S hs (hd.mono_right hJ)).trans (card_le_card inter_subset_right)
  let levels := (range (A.card + 1)).filter good
  have h0 : 0 ∈ levels := mem_filter.mpr ⟨mem_range.mpr (by omega),
    ∅, empty_subset _, by simp, fun _ _ _ => Nat.zero_le _⟩
  obtain ⟨r, hr, hmax⟩ := levels.exists_max_image id ⟨0, h0⟩
  have hgood := (mem_filter.mp hr).2
  have hb := bound r hgood
  obtain ⟨J, hJ, hj, hmin⟩ := hgood
  refine ⟨J, hJ, hj.trans (Nat.mul_le_mul_left _ hb), ?_⟩
  intro B hB hsize
  by_contra hbad
  have hn : good (r + 1) := by
    refine ⟨J ∪ B, union_subset hJ (hB.trans sdiff_subset), ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add hj hsize)
    intro X hx hdX
    have hxj := hdX.mono_right (subset_union_left (s₁ := J) (s₂ := B))
    by_contra hlt
    exact hbad ⟨X, hx, hxj, hdX.mono_right subset_union_right,
      fun Y hy hyj => le_trans (by omega : (X ∩ A).card ≤ r) (hmin Y hy hyj)⟩
  have hc : r + 1 ≤ r := hmax _ (mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (bound _ hn)), hn⟩)
  omega

/-- Exclusions are fixed before the opponent is known. The coefficient
used to detect the product may depend on the opponent. -/
theorem product_lemma {S C A : Finset (Fin n)} {f : Coeff K n}
    (L : ℕ) (hs : f S ≠ 0) (hSC : Disjoint S C) (hA : A ⊆ S)
    (sf : ∀ X, f X ≠ 0 → X ⊆ S ∪ C) :
    ∃ J ⊆ C, J.card ≤ L * A.card ∧
    ∀ (T D : Finset (Fin n)) (g : Coeff K n),
      g T ≠ 0 → Homogeneous g T.card → (∀ Y, g Y ≠ 0 → Y ⊆ T ∪ D) →
      Disjoint S T → Disjoint C D → S ∩ D ⊆ A →
      (C ∩ T).card ≤ L → Disjoint (C ∩ T) J → mulCoeff f g ≠ 0 := by
  obtain ⟨J,hJ,hsize,chooseM⟩ := exclusion A L f hs hSC
  refine ⟨J,hJ,hsize,?_⟩
  intro T D g hg hom sg hST hCD hSD hL hB
  have hsub : C ∩ T ⊆ C \ J := fun _ hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1, disjoint_left.mp hB hx⟩
  obtain ⟨M,hm,hmj,hmb,hmin⟩ := chooseM (C ∩ T) hsub hL
  have hmt : Disjoint M T := by
    apply disjoint_left.mpr
    intro i hi ht
    have hc := (mem_union.mp (sf M hm hi)).resolve_left (disjoint_right.mp hST ht)
    exact disjoint_left.mp hmb hi (mem_inter.mpr ⟨hc, ht⟩)
  have htj : Disjoint T J := disjoint_left.mpr fun _ ht hj =>
    disjoint_left.mp hB (mem_inter.mpr ⟨hJ hj, ht⟩) hj
  have hrem : ∀ Y, g Y ≠ 0 → M ∩ Y ⊆ A := by
    intro Y hy i hi
    obtain ⟨him,hiy⟩ := mem_inter.mp hi
    have hid := (mem_union.mp (sg Y hy hiy)).resolve_left (disjoint_left.mp hmt him)
    have his := (mem_union.mp (sf M hm him)).resolve_right (disjoint_right.mp hCD hid)
    exact hSD (mem_inter.mpr ⟨his,hid⟩)
  intro hz
  exact isolate hm hg hmt (hST.mono_left hA) (disjoint_union_left.mpr ⟨hmj,htj⟩)
    hom hrem hmin (congrFun hz _)

end OneSymbol
