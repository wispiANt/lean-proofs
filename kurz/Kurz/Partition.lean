module

public import Kurz.One

public noncomputable section
namespace Kurz
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

private theorem count_spaces (C : Finset (Space V)) (x : V) :
    (∑ K ∈ C, ind (pts K) x) = ((C.filter fun K => x ∈ K).card : ℝ) := by
  simp only [ind, pts, mem_filter, mem_univ, true_and]
  exact sum_boole _ _

private theorem total_orders (C : Finset (Space V)) :
    (∑ x, ∑ K ∈ C, ind (pts K) x) = ∑ K ∈ C, ((pts K).card : ℝ) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro K _
  simpa using point_sum (pts K) (fun _ => 1)

theorem partition_of_exact {S : Finset V} {r d : ℕ} (h : Input S r d)
    (C : Finset (Space V)) (hk : ∀ K ∈ C, scale r ∣ (pts K).card)
    (he : ∀ x, weight S d x = ∑ K ∈ C, ind (pts K) x) : Splits S r d := by
  have hc : C.card = d := by
    simpa [weight, ind, h.zero, pts] using (he 0).symm
  refine ⟨C, hc, ?_, ?_⟩
  · have hl (K : Space V) (_hK : K ∈ C) : (scale r : ℝ) ≤ (pts K).card := by
      exact_mod_cast Nat.le_of_dvd (card_pos.mpr ⟨0, by simp [pts]⟩) (hk K _hK)
    have ht : (∑ K ∈ C, (scale r : ℝ)) = ∑ K ∈ C, ((pts K).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, hc, ← total_orders, ← card_real h]
      simpa [he] using (weighted_sum S d (fun _ => 1)).symm
    intro K hK
    apply Nat.pow_right_injective (a := 2) (by decide)
    change 2 ^ Module.finrank F K = scale r
    rw [← dimension_order]
    exact_mod_cast ((sum_eq_sum_iff_of_le hl).mp ht K hK).symm
  · intro x hx
    have h' := he x
    rw [count_spaces] at h'
    by_cases hs : x ∈ S <;> simpa [weight, ind, hs, hx] using h'.symm

theorem norm_bound (S : Finset V) (d : ℕ) (C : Finset (Space V)) :
    (∑ x, |weight S d x - ∑ K ∈ C, ind (pts K) x|) ≤
    (d : ℝ) + 2 * (S.filter fun x => ∀ K ∈ C, x ∉ K).card +
      (∑ K ∈ C, ((pts K).card : ℝ)) - S.card := by
  let A := S.filter fun x => ∀ K ∈ C, x ∉ K
  have sub (x : V) :
      ind S x ≤ ind A x + ∑ K ∈ C, ind (pts K) x := by
    rw [count_spaces]
    by_cases hs : x ∈ S
    · by_cases ha : ∀ K ∈ C, x ∉ K
      · have hx : x ∈ A := mem_filter.mpr ⟨hs, ha⟩
        simp [ind, hs, hx]
      · push Not at ha
        obtain ⟨K, hk, hx⟩ := ha
        have hc : (1 : ℝ) ≤ (C.filter fun K => x ∈ K).card := by
          exact_mod_cast one_le_card.mpr ⟨K, mem_filter.mpr ⟨hk, hx⟩⟩
        rw [show ind S x = 1 by simp [ind, hs]]
        exact hc.trans (le_add_of_nonneg_left (by unfold ind; split <;> norm_num))
    · simp only [ind, ite_eq_right hs]
      split <;> positivity
  calc
    _ ≤ ∑ x, ((if x = 0 then (d : ℝ) else 0) + 2 * ind A x +
          (∑ K ∈ C, ind (pts K) x) - ind S x) := by
        apply sum_le_sum
        intro x _
        have ha : 0 ≤ ind A x := by unfold ind; split <;> norm_num
        rw [abs_le, weight, Nat.cast_ite, Nat.cast_zero]
        have hz : 0 ≤ (if x = 0 then (d : ℝ) else 0) := by split <;> positivity
        constructor <;> linarith [sub x]
    _ = _ := by
        have count (T : Finset V) : (∑ x, ind T x) = (T.card : ℝ) := by
          simpa using point_sum T (fun _ => 1)
        rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, total_orders,
          count, count]
        simp [A]

end Kurz
