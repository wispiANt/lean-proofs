module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max
public import PachTardos.Sections

@[expose] public section

/-! Finite layer-cake comparison for the weighted witness flow. -/
noncomputable section
namespace PT.Rank
open Finset
open scoped Classical

private lemma step_sum {α : Type*} (C : Finset α) (w f : α → ℝ)
    (t : ℝ) {z : ℝ} (hzt : z < t)
    (hf : ∀ x ∈ C, f x ≤ z ∨ t ≤ f x) :
    ∑ x ∈ C, w x * min (f x) t =
      (∑ x ∈ C, w x * min (f x) z) + (∑ x ∈ C with z < f x, w x) * (t-z) := by
  rw [sum_filter, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rcases hf x hx with h | h
  · simp [min_eq_left h, min_eq_left (h.trans hzt.le), not_lt.mpr h]
  · rw [if_pos (hzt.trans_le h), min_eq_right h, min_eq_right (hzt.le.trans h)]
    ring

/-- Comparing every strict superlevel set compares the weighted sums.
No measure-theoretic integration is needed. -/
theorem layers {α β : Type*} (C : Finset α) (L : Finset β)
    (w : α → ℝ) (v : β → ℝ) (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ x ∈ C, 0 ≤ f x) (hg : ∀ y ∈ L, 0 ≤ g y)
    (hd : ∀ z : ℝ, 0 ≤ z →
      (∑ x ∈ C with z < f x, w x) ≤ ∑ y ∈ L with z < g y, v y) :
    ∑ x ∈ C, w x * f x ≤ ∑ y ∈ L, v y * g y := by
  let D := insert (0 : ℝ) (C.image f ∪ L.image g)
  have h0 : 0 ∈ D := mem_insert_self _ _
  have hx : ∀ x ∈ C, f x ∈ D := fun x h => mem_insert_of_mem
    (mem_union_left _ (mem_image_of_mem _ h))
  have hy : ∀ y ∈ L, g y ∈ D := fun y h => mem_insert_of_mem
    (mem_union_right _ (mem_image_of_mem _ h))
  have aux (n : ℕ) (t : ℝ) (ht : t ∈ D) (ht0 : 0 ≤ t)
      (hn : (D.filter (· < t)).card ≤ n) :
      ∑ x ∈ C, w x * min (f x) t ≤ ∑ y ∈ L, v y * min (g y) t := by
    induction n generalizing t with
    | zero =>
      have he : t = 0 := by
        by_contra h
        have hp := card_pos.mpr (show (D.filter (· < t)).Nonempty from
          ⟨0,mem_filter.mpr ⟨h0,lt_of_le_of_ne ht0 (Ne.symm h)⟩⟩)
        omega
      subst t
      rw [sum_eq_zero (s := C) (fun x h => by rw [min_eq_right (hf x h), mul_zero]),
          sum_eq_zero (s := L) (fun y h => by rw [min_eq_right (hg y h), mul_zero])]
    | succ n ih =>
      by_cases he : t = 0
      · subst t
        exact le_of_eq (by
          apply Eq.trans (b := (0 : ℝ))
          · exact sum_eq_zero fun x h => by rw [min_eq_right (hf x h), mul_zero]
          · exact Eq.symm (sum_eq_zero fun y h => by rw [min_eq_right (hg y h), mul_zero]))
      have ht' := lt_of_le_of_ne ht0 (Ne.symm he)
      have hmem : 0 ∈ D.filter (· < t) := mem_filter.mpr ⟨h0,ht'⟩
      let z := (D.filter (· < t)).max' ⟨0,hmem⟩
      have hz := le_max' _ 0 hmem
      have hzmem : z ∈ D.filter (· < t) := max'_mem _ _
      obtain ⟨hzd,hzt⟩ := mem_filter.mp hzmem
      have hgap (a : ℝ) (ha : a ∈ D) : a ≤ z ∨ t ≤ a := by
        rcases lt_or_ge a t with h | h
        · exact Or.inl (le_max' _ a (mem_filter.mpr ⟨ha,h⟩))
        · exact Or.inr h
      have hlt : (D.filter (· < z)).card < (D.filter (· < t)).card := by
        apply card_lt_card
        exact ⟨fun a h => mem_filter.mpr ⟨(mem_filter.mp h).1,
          (mem_filter.mp h).2.trans hzt⟩,
          fun h => (lt_irrefl z) (mem_filter.mp (h hzmem)).2⟩
      rw [step_sum C w f t hzt (fun x h => hgap _ (hx x h)),
          step_sum L v g t hzt (fun y h => hgap _ (hy y h))]
      exact add_le_add (ih z hzd hz (by omega))
        (mul_le_mul_of_nonneg_right (hd z hz) (sub_nonneg.mpr hzt.le))
  let t := D.max' ⟨0,h0⟩
  have h := aux _ t (max'_mem _ _) (le_max' _ 0 h0) le_rfl
  have h1 : ∑ x ∈ C, w x * min (f x) t = ∑ x ∈ C, w x * f x :=
    sum_congr rfl fun x h => by rw [min_eq_left (le_max' _ _ (hx x h))]
  have h2 : ∑ y ∈ L, v y * min (g y) t = ∑ y ∈ L, v y * g y :=
    sum_congr rfl fun y h => by rw [min_eq_left (le_max' _ _ (hy y h))]
  rwa [h1,h2] at h
end PT.Rank

namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ} {w : α → ℝ}
  {C L : Finset (Finset α)} {a : ℝ}

def neighbors (L D : Finset (Finset α)) :=
  L.filter fun T => ∃ E ∈ D, Disjoint E T

/-- The weighted neighborhood condition required only for sets with a witness. -/
def expands (w : α → ℝ) (I : Finset α) (k : ℕ) (C L : Finset (Finset α)) :=
  ∀ D ⊆ C, (∀ E ∈ D, 0 < missDown w I k L E) →
    weight w D ≤ weight w (neighbors L D)

lemma loss_le (hw : ∀ i ∈ I, 1 ≤ w i)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    (ha : 0 ≤ a) (hflow : expands w I k C L)
    (hlocal : ∀ E ∈ C, ∀ T ∈ L, Disjoint E T →
      missDown w I k L E ≤ a * missUp w I k C T) :
    R w I k C L ≤ a * S₀ w I k C L := by
  have hg (T) (ht : T ∈ L) : 0 ≤ missUp w I k C T := by
    refine sum_nonneg fun x hx => ?_
    split
    · exact le_rfl
    · exact (up_pos hw (hl ht) hx).le
  have hf (E) (he : E ∈ C) : 0 ≤ missDown w I k L E := by
    refine sum_nonneg fun x hx => ?_
    split
    · exact le_rfl
    · exact (down_pos hw (hc he) hx).le
  unfold R S₀
  rw [mul_sum]
  simp_rw [mul_left_comm a (wt w _) (missUp w I k C _)]
  refine layers C L (wt w) (wt w) _ _ hf (fun T h => mul_nonneg ha (hg T h)) ?_
  intro z hz
  let D := C.filter fun E => z < missDown w I k L E
  have hd : D ⊆ C := filter_subset _ _
  refine (hflow D hd (fun _ h => hz.trans_lt (mem_filter.mp h).2)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro T ht
    obtain ⟨ht,E,he,hdis⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, (mem_filter.mp he).2.trans_le (hlocal E (hd he) T ht hdis)⟩
  · intro T h _
    exact (wt_pos hw (mem_powersetCard.mp (hl (mem_filter.mp h).1)).1).le
end PT.Rank
