module
public import Critical.Upper
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real
namespace Critical

theorem pm_sum (k : ℕ) (q : ℝ) : ∑ a ∈ range (k+1), pm k q a = 1 := by
  refine Eq.trans ?_ (show (q + (1-q))^k = 1 by simp)
  rw [add_pow]
  apply sum_congr rfl
  intro a _
  unfold pm
  ring

def flux (k : ℕ) (q : ℝ) (a : ℕ) := pm k q a * a * (1-q)
variable {k a b : ℕ} {q : ℝ}

theorem flux_succ (q : ℝ) (ha : a ≤ k) :
    flux k q (a+1) = pm k q a * ((k : ℝ)-a) * q := by
  rcases ha.eq_or_lt with e|h
  · subst a; simp [flux,pm]
  have d := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq k a)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha] at d
  unfold flux pm
  rw [show k-a = k-(a+1)+1 by omega,pow_succ q,pow_succ (1-q)]
  linarith only [congrArg (fun z => z*q^a*q*(1-q)^(k-(a+1))*(1-q)) d]

theorem flux_diff (q : ℝ) (ha : a ≤ k) :
    flux k q (a+1) - flux k q a = pm k q a * (k*q-a) := by
  rw [flux_succ q ha,flux]
  ring

theorem variance_le (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∑ a ∈ range (k+1), pm k q a * (k*q-a)^2 ≤ k := by
  let F := fun a : ℕ => flux k q a * (k*q-a)
  have e (a) (ha : a ∈ range (k+1)) :
      pm k q a * (k*q-a)^2 = flux k q (a+1) - (F a-F (a+1)) := by
    have d := flux_diff q (Nat.le_of_lt_succ (mem_range.mp ha))
    unfold F
    push_cast
    linarith only [congrArg (fun y => y*(k*q-a)) d]
  rw [sum_congr rfl e,sum_sub_distrib,drop_sum,show F 0 = 0 by simp [F,flux],
    show F (k+1) = 0 by simp [F,flux,pm],sub_zero,sub_zero]
  calc
    _ ≤ ∑ a ∈ range (k+1), pm k q a * k := by
      apply sum_le_sum
      intro a ha
      have u := Nat.le_of_lt_succ (mem_range.mp ha)
      rw [flux_succ q u,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pm_nonneg hq _ _)
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (by exact_mod_cast u)) hq.2.le).trans
        (sub_le_self _ (Nat.cast_nonneg _))
    _ = _ := by rw [← sum_mul,pm_sum,one_mul]

theorem flux_le (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hk : 0 < k) (hb : b ≤ k+1) :
    flux k q b ≤ √k := by
  let f := fun a : ℕ => pm k q a * k + pm k q a * (k*q-a)^2
  have e : ∑ a ∈ range b, 2*√k*(flux k q (a+1)-flux k q a) ≤ ∑ a ∈ range b, f a := by
    apply sum_le_sum
    intro a ha
    rw [flux_diff q (show a ≤ k by have := mem_range.mp ha; omega)]
    unfold f
    have u := mul_nonneg (pm_nonneg hq k a) (sq_nonneg (√k-(k*q-a)))
    nlinarith only [u,congrArg (fun y => pm k q a*y) (sq_sqrt (Nat.cast_nonneg k))]
  rw [← mul_sum,sum_range_sub,show flux k q 0 = 0 by simp [flux],sub_zero] at e
  have z : ∑ a ∈ range b, f a ≤ ∑ a ∈ range (k+1), f a := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hb)
    intro a _ _
    have := pm_nonneg hq k a
    unfold f; positivity
  have l := e.trans z
  unfold f at l
  rw [sum_add_distrib,← sum_mul,pm_sum] at l
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*√(k : ℝ))
  linarith [variance_le hq k,sq_sqrt (Nat.cast_nonneg k)]

theorem pm_bound (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hk : 0 < k) (ha : a ≤ k) :
    pm k q a ≤ (1 / (q*(1-q))) / √k := by
  have l := hq.1
  have u := sub_pos.mpr hq.2
  have h := mul_le_mul_of_nonneg_right (flux_le hq hk (Nat.succ_le_succ ha)) u.le
  rw [flux_succ q ha] at h
  have g := mul_le_mul_of_nonneg_right (flux_le hq hk (ha.trans (Nat.le_succ _))) l.le
  unfold flux at g
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √(k : ℝ))
  linarith only [g,h,congrArg (fun z => pm k q a*z*q*(1-q)) (sq_sqrt (Nat.cast_nonneg k))]

theorem band_card (s k : ℕ) (j : ℤ) : (band s k j).card ≤ s := by
  refine le_trans ?_ (card_range s).le
  apply card_le_card_of_injOn (fun a : ℕ => ((a : ℤ)-j).toNat)
  · intro a ha
    have h := (mem_filter.mp ha).2
    change ((a : ℤ)-j).toNat ∈ range s
    rw [mem_range]; omega
  intro a ha b hb e
  have u := (mem_filter.mp ha).2
  have v := (mem_filter.mp hb).2
  dsimp at e
  omega

theorem window_bound (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hk : 0 < k) (s : ℕ) :
    window s k q ≤ (s * (1/(q*(1-q)))) / √k := by
  change (⨆ j : ℤ, ∑ a ∈ band s k j, pm k q a) ≤ _
  apply ciSup_le
  intro j
  have l := hq.1
  have u := sub_pos.mpr hq.2
  refine le_trans (sum_le_sum (fun a ha =>
    pm_bound hq hk (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)))) ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast band_card s k j)
    (by positivity)) (sqrt_nonneg _)

end Critical
