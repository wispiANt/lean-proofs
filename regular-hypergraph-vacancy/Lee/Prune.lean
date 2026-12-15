module

public import Lee.Perfect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Finset
variable {α : Type} [DecidableEq α] {V : Finset α} {H K : Finset (Finset α)} {k : ℕ}

def deg (H : Finset (Finset α)) (v : α) := (H.filter (v ∈ ·)).card

def deficit (V : Finset α) (H : Finset (Finset α)) (R : ℕ) :=
  ∑ v ∈ V, (R - deg H v)

lemma LinearOn.sub (g : LinearOn V H k) (h : K ⊆ H) : LinearOn V K k where
  edges e he := g.edges e (h he)
  uniform e he := g.uniform e (h he)
  linear e he f hf := g.linear e (h he) f (h hf)

lemma degree_sum (g : LinearOn V H k) :
    ∑ v ∈ V, (deg H v : ℝ) = H.card * (k : ℝ) := by
  simp only [deg, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ H, (k : ℝ) := by
      apply sum_congr rfl
      intro e he
      rw [sum_boole, show V.filter (· ∈ e) = e by
        ext v; exact mem_filter.trans ⟨And.right, fun h => ⟨g.edges e he h, h⟩⟩, g.uniform e he]
    _ = _ := by simp

/-- Remove a prescribed excess set at each vertex simultaneously. -/
theorem prune (g : LinearOn V H k) (R : ℕ) :
    ∃ K ⊆ H, (∀ v ∈ V, deg K v ≤ R) ∧
      (deficit V K R : ℝ) ≤ ((k : ℝ)+1) * ∑ v ∈ V, |(deg H v : ℝ) - R| := by
  have h : ∀ v, ∃ S ⊆ H.filter (v ∈ ·), S.card = deg H v - R :=
    fun v => exists_subset_card_eq (Nat.sub_le (deg H v) R)
  choose S hs hc using h
  let B := V.biUnion S
  let K := H \ B
  have hK : K ⊆ H := sdiff_subset
  have cap : ∀ v ∈ V, deg K v ≤ R := by
    intro v hv
    have he : K.filter (v ∈ ·) ⊆ H.filter (v ∈ ·) \ S v := by
      intro e he
      obtain ⟨he, hv'⟩ := mem_filter.mp he
      obtain ⟨he, hn⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,hv'⟩, fun h => hn (mem_biUnion.mpr ⟨v,hv,h⟩)⟩
    refine (card_le_card he).trans ?_
    rw [card_sdiff_of_subset (hs v), hc]
    change deg H v - (deg H v - R) ≤ R
    omega
  refine ⟨K,hK,cap,?_⟩
  have hb : (H.card : ℝ) - K.card ≤ ∑ v ∈ V, |(deg H v : ℝ) - R| := by
    have he : H.card ≤ B.card + K.card := by
      have h := card_sdiff_add_card_eq_card (show B ⊆ H from
        biUnion_subset.mpr fun v _ => (hs v).trans (filter_subset _ _))
      unfold K
      omega
    have ha : (B.card : ℝ) ≤ ∑ v ∈ V, ((S v).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine le_trans (sub_le_iff_le_add.mpr (by exact_mod_cast he)) (ha.trans ?_)
    apply sum_le_sum
    intro v _
    rw [hc]
    by_cases hv : R ≤ deg H v
    · rw [Nat.cast_sub hv]; exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hv), Nat.cast_zero]; exact abs_nonneg _
  have ha : ∑ v ∈ V, ((R : ℝ) - deg H v) ≤ ∑ v ∈ V, |(deg H v : ℝ) - R| :=
    sum_le_sum fun v _ => by rw [abs_sub_comm]; exact le_abs_self _
  have he : (deficit V K R : ℝ) = ∑ v ∈ V, ((R : ℝ) - deg K v) := by
    unfold deficit
    rw [Nat.cast_sum]
    exact sum_congr rfl fun v hv => Nat.cast_sub (cap v hv)
  rw [he, sum_sub_distrib, degree_sum (g.sub hK)]
  rw [sum_sub_distrib, degree_sum g] at ha
  linarith only [ha, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

end Lee
