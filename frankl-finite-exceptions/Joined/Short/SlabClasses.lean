module

public import Joined.Short.HyperPoint
public import Joined.Short.SlabSwap

@[expose] public section

/-! §28.2 in finite form: if both slabs are large, many count classes have mass of order
`1 / S²` at two ranks joined by swaps, so they cannot be mostly accepted at the
upper rank and mostly rejected at the lower one. -/

open Finset Window
open scoped BigOperators

namespace WindowShort

variable {a : Parameters}

/-- The size of a count class. -/
theorem card_countClass {b : Split a} {I O : Row a.n} (hm : b.m ≤ a.n)
    (hI : I ⊆ initialSegment a.n b.m) (hO : O ⊆ (initialSegment a.n b.m)ᶜ)
    {k l x y : ℕ} (hd : k + l = a.d) (hx : x ≤ k) (hy : y ≤ l) :
    (countClass b I O ((k : ℤ) - b.K) x y).card =
      hyperCount b.m I.card k x * hyperCount b.N O.card l y := by
  classical
  let P := initialSegment a.n b.m
  have hP : P.card = b.m := card_initialSegment hm
  have hQ : Pᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, hP]; rfl
  have c₁ := card_powerset_inter hI hx
  have c₂ := card_powerset_inter hO hy
  rw [show (initialSegment a.n b.m).card = b.m from hP] at c₁
  rw [show ((initialSegment a.n b.m)ᶜ).card = b.N from hQ] at c₂
  unfold countClass
  rw [card_filter, sum_rank b k l hd (fun X => if (X ∩ I).card = x ∧ (X ∩ O).card = y then 1 else 0),
    ← c₁, ← c₂, ← card_product, ← filter_product, card_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  have hA := (mem_powersetCard.mp h₁).1
  have hB := (mem_powersetCard.mp h₂).1
  have e₁ : (p.1 ∪ p.2) ∩ I = p.1 ∩ I := by
    rw [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp ((show Disjoint Pᶜ P from disjoint_compl_left).mono hB hI),
      union_empty]
  have e₂ : (p.1 ∪ p.2) ∩ O = p.2 ∩ O := by
    rw [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp ((show Disjoint P Pᶜ from disjoint_compl_right).mono hA hO),
      empty_union]
  rw [e₁, e₂]

/-- The mass of a set of classes of one rank inside an event. -/
theorem class_mass_le {b : Split a} {I O : Row a.n} {j : ℤ} (F E : Row a.n → Prop)
    [DecidablePred F] [DecidablePred E] (R : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ)
    (hf : Set.InjOn f R)
    (h : ∀ p ∈ R, ∀ X ∈ countClass b I O j (f p).1 (f p).2, F X → E X) :
    ∑ p ∈ R, (((countClass b I O j (f p).1 (f p).2).filter F).card : ℝ) ≤
      ((b.rank j).filter E).card := by
  classical
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ?_
  rw [← card_biUnion]
  · refine card_le_card fun X hX => ?_
    obtain ⟨p, hp, hX⟩ := mem_biUnion.mp hX
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1, h p hp X h₁ h₂⟩
  · intro p hp p' hp' hne
    refine disjoint_left.mpr fun X h₁ h₂ => hne (hf hp hp' ?_)
    obtain ⟨_, _, h₃, h₄⟩ := mem_countClass.mp (mem_filter.mp h₁).1
    obtain ⟨_, _, h₅, h₆⟩ := mem_countClass.mp (mem_filter.mp h₂).1
    exact Prod.ext (h₃.symm.trans h₅) (h₄.symm.trans h₆)

/-- **Finite contradiction.** If all classes of `R` have relative size at least `w` at both
ranks, the accepted mass below and the rejected mass above cannot both be small. -/
theorem slab_contradiction {b : Split a} {I O : Row a.n} {D : Family a.n} (hD : Shifted D)
    (hI : I ⊆ initialSegment a.n b.m) (hO : O ⊆ (initialSegment a.n b.m)ᶜ)
    {k : ℕ} (R : Finset (ℕ × ℕ)) {w : ℝ}
    (hR : ∀ p ∈ R, p.1 + k ≤ I.card ∧ p.2 + k ≤ O.card)
    (hne₀ : (b.rank 0).Nonempty) (hne₁ : (b.rank (-(k : ℤ))).Nonempty)
    (hw₀ : ∀ p ∈ R, w * (b.rank 0).card ≤ (countClass b I O 0 (p.1 + k) p.2).card)
    (hw₁ : ∀ p ∈ R, w * (b.rank (-(k : ℤ))).card ≤
      (countClass b I O (-(k : ℤ)) p.1 (p.2 + k)).card)
    (E₀ E₁ : Row a.n → Prop) [DecidablePred E₀] [DecidablePred E₁]
    (h₀ : ∀ p ∈ R, ∀ X ∈ countClass b I O 0 (p.1 + k) p.2, X ∉ D → E₀ X)
    (h₁ : ∀ p ∈ R, ∀ X ∈ countClass b I O (-(k : ℤ)) p.1 (p.2 + k), X ∈ D → E₁ X) :
    (R.card : ℝ) * w ≤ density (b.rank 0) E₀ + density (b.rank (-(k : ℤ))) E₁ := by
  classical
  have hp₀ : (0 : ℝ) < (b.rank 0).card := by exact_mod_cast hne₀.card_pos
  have hp₁ : (0 : ℝ) < (b.rank (-(k : ℤ))).card := by exact_mod_cast hne₁.card_pos
  have m₀ := class_mass_le (b := b) (I := I) (O := O) (j := 0) (fun X => X ∉ D) E₀ R
    (fun p => (p.1 + k, p.2)) (by
      intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2) h₀
  have m₁ := class_mass_le (b := b) (I := I) (O := O) (j := -(k : ℤ)) (fun X => X ∈ D) E₁ R
    (fun p => (p.1, p.2 + k)) (by
      intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)) h₁
  unfold density
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right m₀ hp₀.le)
    (div_le_div_of_nonneg_right m₁ hp₁.le))
  rw [sum_div, sum_div, ← sum_add_distrib, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun p hp => ?_
  dsimp only
  let A := countClass b I O 0 (p.1 + k) p.2
  let B := countClass b I O (-(k : ℤ)) p.1 (p.2 + k)
  have hsw := swaps_density (b := b) hD hI hO 0 k (hR p hp).1 (hR p hp).2
  rw [zero_sub] at hsw
  change density B _ ≤ density A _ at hsw
  have hA := hw₀ p hp
  have hB := hw₁ p hp
  change w * _ ≤ (A.card : ℝ) at hA
  change w * _ ≤ (B.card : ℝ) at hB
  change w ≤ ((A.filter fun X => X ∉ D).card : ℝ) / _ + ((B.filter fun X => X ∈ D).card : ℝ) / _
  rcases le_or_gt w 0 with hw | hw
  · exact hw.trans (by positivity)
  have hAp : (0 : ℝ) < A.card := (mul_pos hw hp₀).trans_le hA
  have hBp : (0 : ℝ) < B.card := (mul_pos hw hp₁).trans_le hB
  have hBs : ((B.filter fun X => X ∈ D).card : ℝ) + (B.filter fun X => X ∉ D).card = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) (fun X => X ∈ D)
  have hdB : density B (fun X => X ∉ D) = 1 - (B.filter fun X => X ∈ D).card / B.card := by
    unfold density
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, hBs, div_self hBp.ne']
  rw [hdB] at hsw
  have q₀ : w * density A (fun X => X ∉ D) ≤ ((A.filter fun X => X ∉ D).card : ℝ) /
      (b.rank 0).card := by
    unfold density
    rw [le_div_iff₀ hp₀, mul_comm w, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hAp]
    exact mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  have q₁ : w * (((B.filter fun X => X ∈ D).card : ℝ) / B.card) ≤
      ((B.filter fun X => X ∈ D).card : ℝ) / (b.rank (-(k : ℤ))).card := by
    rw [le_div_iff₀ hp₁, mul_comm w, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hBp]
    exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left hsw hw.le
  linarith

end WindowShort
