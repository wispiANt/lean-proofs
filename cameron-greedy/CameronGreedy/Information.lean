module
public import CameronGreedy.Columns
public import CameronGreedy.Entropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace CameronGreedy
open Real Finset

variable {n r : ℕ} (B : Finset (Point n r))

theorem ones :
    ∑ i, (column B i).card = B.card * r := by
  simp only [column, card_filter]
  rw [sum_comm]
  have h (x : Point n r) : ∑ i : Fin n, (if i ∈ x.val then 1 else 0 : ℕ) = r := by
    rw [← card_filter]
    simpa using x.property
  simp [h]

/-- The sum of code likelihoods over distinct observed words is at most one. -/
theorem likelihood_le {t : ℝ} (ht : 1 < t) (D : Finset (Fin n))
    (hinj : Set.InjOn (column B) D) :
    ∑ i ∈ D, ((1/t)^(column B i).card * ((t-1)/t)^(B.card - (column B i).card)) ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hp : 0 < t-1 := by linarith
  let w := fun U : Finset (Point n r) => (1/t)^U.card * ((t-1)/t)^(B.card - U.card)
  change ∑ i ∈ D, w (column B i) ≤ _
  rw [← sum_image hinj]
  have sub : D.image (column B) ⊆ B.powerset := by
    intro U h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold w; positivity)).trans ?_
  have e := prod_add (fun _ : Point n r => 1/t) (fun _ => (t-1)/t) B
  have eq : 1/t+(t-1)/t = 1 := by field_simp; ring
  simp only [eq, prod_const_one, prod_const] at e
  apply le_of_eq
  refine Eq.trans ?_ e.symm
  apply sum_congr rfl
  intro U hU
  rw [card_sdiff_of_subset (mem_powerset.mp hU)]

theorem repeated_log_bound (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (i j : Fin n) (hne : i ≠ j) (he : w i = w j)
    (h : ∑ k ∈ univ.erase i, w k ≤ n) :
    ∑ k, log (w k) ≤ 2 * log 2 := by
  let D := (univ.erase i).erase j
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hc : D.card + 2 = n := by
    have e := card_erase_add_one hj
    have f := card_erase_add_one (mem_univ i)
    rw [card_univ, Fintype.card_fin] at f
    unfold D
    omega
  have hc' : (D.card : ℝ) + 2 = n := by exact_mod_cast hc
  have a := sum_le_sum (s := D) (fun k _ => log_le_sub_one_of_pos (hw k))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at a
  have b := log_le_sub_one_of_pos (show 0 < w j / 2 by have := hw j; positivity)
  rw [log_div (hw j).ne' (by norm_num)] at b
  rw [← sum_erase_add _ _ hj] at h
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hj, he]
  unfold D at *
  linarith

theorem information (ht : 2 < (n : ℝ) / r) (hr : 0 < r)
    (hB : IsBase (alt n) B) :
    (n : ℝ) * log n - 2 * log 2 ≤ B.card * (r : ℝ) * entropy ((n : ℝ) / r) := by
  let t := (n : ℝ) / r
  have hr0 : (0 : ℝ) < r := by positivity
  have et : t * r = (n : ℝ) := div_mul_cancel₀ _ hr0.ne'
  have ht1 : 1 < t := by change 2 < t at ht; linarith
  have hn : (0 : ℝ) < n := et ▸ mul_pos (by linarith : 0 < t) hr0
  have ht0 : 0 < t := by linarith
  have hp : 0 < t-1 := by linarith
  let w := fun i => (n : ℝ)*((1/t)^(column B i).card * ((t-1)/t)^(B.card - (column B i).card))
  have hw (i) : 0 < w i := by unfold w; positivity
  have mass (D : Finset (Fin n)) (hd : Set.InjOn (column B) D) : ∑ i ∈ D, w i ≤ n := by
    unfold w
    rw [← mul_sum]
    exact mul_le_of_le_one_right hn.le (likelihood_le B ht1 D hd)
  have bound : ∑ i, log (w i) ≤ 2 * log 2 := by
    by_cases hi : Function.Injective (column B)
    · have a := sum_le_sum (s := univ) (fun k _ => log_le_sub_one_of_pos (hw k))
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at a
      linarith [mass univ hi.injOn, log_pos (by norm_num : (1 : ℝ) < 2)]
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hij,hne⟩ := hi
    exact repeated_log_bound w hw i j hne (by unfold w; rw [hij])
      (mass _ (alt_base_off B hB i j hne hij))
  have form (i : Fin n) : log (w i) = log n -
      (column B i).card * log t - ((B.card : ℝ) - (column B i).card) * log (t/(t-1)) := by
    unfold w
    rw [log_mul hn.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_div one_ne_zero ht0.ne', log_one,
      log_div hp.ne' ht0.ne', log_div ht0.ne' hp.ne',
      Nat.cast_sub (show (column B i).card ≤ B.card from card_filter_le _ _)]
    ring
  simp only [form, sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Nat.cast_sum, ones, Nat.cast_mul] at bound
  change _ ≤ _ * entropy t
  unfold entropy
  linarith only [bound, congrArg (fun x : ℝ => x * B.card * log (t/(t-1))) et]

end CameronGreedy
