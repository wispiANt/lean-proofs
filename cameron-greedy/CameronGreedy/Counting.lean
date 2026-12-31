module
public import CameronGreedy.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace CameronGreedy
open Finset Real
variable {n r : ℕ} (B : Finset (Point n r))

theorem sym_to_alt (h : IsBase (sym n) B) : IsBase (alt n) B := by
  rw [IsBase, Subgroup.eq_bot_iff_forall] at *
  intro g hg
  exact Subtype.ext (h g.val hg)

theorem distinct_count (h : IsBase (alt n) B) :
    n ≤ (univ.image (column B)).card + 1 := by
  by_cases hi : Function.Injective (column B)
  · simp [card_image_of_injective _ hi]
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,he,hne⟩ := hi
  have k := card_le_card (image_subset_image (f := column B) (erase_subset i univ))
  rw [card_image_of_injOn (alt_base_off B h i j hne he), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin] at k
  omega

theorem coverage (hr : 2 ≤ r) (hn : 2*r < n) (h : IsBase (alt n) B) :
    n ≤ B.card * r + 1 := by
  let W := univ.image (column B)
  have e := distinct_count B h
  change n ≤ W.card + 1 at e
  have total : ∑ U ∈ W, U.card ≤ B.card * r := by
    rw [← ones]
    exact sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  let small := insert ∅ (B.image fun x => ({x} : Finset (Point n r)))
  have sm : small.card ≤ B.card + 1 := (card_insert_le _ _).trans (by gcongr; exact card_image_le)
  have smallmem (U : Finset (Point n r)) (hU : U ∈ W) (hc : U.card = 1) : U ∈ small := by
    obtain ⟨x, hx⟩ := card_eq_one.mp hc
    have hsub : U ⊆ B := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hU
      exact filter_subset _ _
    exact mem_insert_of_mem (mem_image.mpr ⟨x,hsub (by simp [hx]),hx.symm⟩)
  have k : W.card * 2 ≤ ∑ U ∈ W, (U.card + (if U ∈ small then 1 else 0) +
      (if U = ∅ then 1 else 0)) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun U hU => ?_
    by_cases hz : U = ∅
    · subst U; simp [small]
    by_cases ho : U.card = 1
    · simp [ho, smallmem U hU ho]
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    omega
  rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter] at k
  have v : (W.filter (· ∈ small)).card ≤ small.card :=
    card_le_card (fun _ a => (mem_filter.mp a).2)
  have u : (W.filter (· = ∅)).card ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have := Nat.mul_le_mul_left B.card hr
  omega

theorem budget {b c d : ℕ} {t P : ℝ} (ht : 2 < t) (hb : 0 < b)
    (hr : 0 < r) (hc : c ≤ b)
    (hu : P ≤ 2 * b * (r : ℝ) * entropy t)
    (hd : 0 < d → d * (r : ℝ) * (entropy t / 2) < P) :
    c + d < 5*b := by
  by_cases h : 0 < d
  · have he : 0 < entropy t := by
      linarith [entropy_lower ht, log_pos (by norm_num : (1:ℝ) < 2)]
    have q : (d : ℝ) < 4 * b := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (r : ℝ) * entropy t by positivity)
      linarith [hd h]
    have : d < 4*b := by exact_mod_cast q
    omega
  omega

end CameronGreedy
