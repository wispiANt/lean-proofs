module

public import Lee.Half
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lee
open Real Finset

noncomputable def rounds (x : ℝ) := 1 - log x / log 2
noncomputable def fee (q : ℕ) (Z D : ℝ) :=
  (2*density q*√(cutoff q) + Z + log D + 10) +
  ((q : ℝ)+2)*(√(cutoff q)+1)*q*2^q*(log D + Z + 1)

noncomputable def budget (q : ℕ) (Z D x : ℝ) :=
  rounds x * (fee q Z D * x / √(D*x^q))

variable {q d : ℕ} {z x A D : ℝ}

lemma rounds_ge (hx : 0 < x) (hx' : x ≤ 1) : 1 ≤ rounds x :=
  by unfold rounds; exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (log_nonpos hx.le hx')
    (log_nonneg (by norm_num))))

lemma rounds_step (hx : 0 < x) : rounds (2*x) = rounds x - 1 := by
  have h := log_pos (by norm_num : (1 : ℝ) < 2)
  unfold rounds
  rw [log_mul (by norm_num) hx.ne',add_div,div_self h.ne']
  ring

lemma fee_pos (q : ℕ) (ha : 0 < A) (hd : 1 ≤ D) : 0 < fee q A D := by
  have := log_nonneg hd
  unfold fee density
  positivity

lemma one_charge (hq : 2 ≤ q) (ha : 0 < A) (hd : 1 ≤ D) (hx : 0 < x) (hx' : x ≤ 1) :
    stageCost q A D + extraCost q A D ≤ fee q A D*x/√(D*x^q) := by
  have hd' : 0 < D := by linarith
  have hf := fee_pos q ha hd
  have h : √(D*x^q) ≤ √D*x := by
    rw [sqrt_mul hd'.le]
    exact mul_le_mul_of_nonneg_left ((sqrt_le_left hx.le).mpr
      (pow_le_pow_of_le_one hx.le hx' hq)) (sqrt_nonneg _)
  unfold stageCost extraCost
  rw [← add_div]
  change fee q A D / √D ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h hf.le).trans_eq (by ring)

lemma next_scale (q : ℕ) (hd : 0 < d) (hx : 0 < x) :
    (d : ℝ)*x^q ≤ nextD q d * (2*x)^q := by
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp
    (next_bounds q hd).1) (by positivity)

lemma budget_step (hq : 2 ≤ q) (ha : 0 < A) (hd : 0 < d) (hx : 0 < x) (hx' : x < 1/2) :
    stageCost q A d + extraCost q A d + budget q A (nextD q d) (2*x)/2 ≤ budget q A d x := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨_,hle,_,hr⟩ := next_bounds q hd
  have hr' : 0 < (nextD q d : ℝ) := by positivity
  have hf : fee q A (nextD q d) ≤ fee q A d := by
    unfold fee
    have h := log_le_log hr' hle
    gcongr
  have hp := fee_pos q ha hd'
  have he := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hf hx.le)
    (by positivity) (sqrt_le_sqrt (next_scale q hd hx))
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ rounds (2*x) from
    zero_le_one.trans (rounds_ge (by positivity) (by linarith)))
  rw [rounds_step hx] at ht
  unfold budget
  rw [rounds_step hx]
  simp only [div_eq_mul_inv] at ht ⊢
  have hh := one_charge hq ha hd' hx (by linarith)
  simp only [div_eq_mul_inv] at hh
  linarith only [ht,hh]

lemma lower_iteration (hq : 2 ≤ q) (ha : 0 < A) (j : ℕ)
    (hd : 0 < d) (hz : 0 < z) (hz' : z ≤ A) (hx : 0 < x) (hx' : x < 1)
    (hs : 2*density q*√(cutoff q) ≤ √(d*x^q))
    (hj : rounds x ≤ j) :
    LowerAt q d z (potential q d z x - budget q A d x) := by
  induction j generalizing d z x with
  | zero => push_cast at hj; linarith [rounds_ge hx hx'.le]
  | succ j ih =>
    intro β inst V H g hdiv
    by_cases hv : V.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
      exact log_nonneg (one_le_Z _ hz.le)
    have hs' : slack q d ≤ 1/2 := by
      unfold slack
      rw [div_le_iff₀ (by positivity)]
      have h := sqrt_le_sqrt (mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) d)
        (pow_le_one₀ (n := q) hx.le hx'.le))
      linarith
    by_cases ht : 1/2 ≤ x
    · refine le_trans ?_ (terminal g (by omega) hd hv hs' hz hz' ht hx')
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sub_le_sub_left
      have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
      have hl := log_nonneg hd'
      have hf := fee_pos q ha hd'
      have he : 0 ≤ extraCost q A d := by unfold extraCost; positivity
      exact (le_add_of_nonneg_right he).trans ((one_charge hq ha hd' hx hx'.le).trans
        (le_mul_of_one_le_left (by positivity) (rounds_ge hx hx'.le)))
    have ht' := lt_of_not_ge ht
    obtain ⟨h₁,h₂,h₃⟩ := split_z hz ht'
    have h₄ : rounds (2*x) ≤ j := by rw [rounds_step hx]; push_cast at hj; linarith
    have hi : LowerAt q (nextD q d) (nextZ z x) (potential q (nextD q d) (nextZ z x) (2*x) - budget q A (nextD q d) (2*x)) := ih (next_bounds q hd).2.2.2 h₂ (by linarith) (by positivity)
      (by linarith) (hs.trans (sqrt_le_sqrt (next_scale q hd hx))) h₄
    refine le_trans ?_ (half_step g (by omega) hd hv hdiv hs' hz hz' hx ht' hi)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (budget_step hq ha hd hx ht') _)
      (by positivity)

theorem lower_finite {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)}
    (g : Regular V H (q+1) d) (hq : 2 ≤ q) (hd : 0 < d) (hz : 0 < z)
    (hz' : z ≤ A) (hx : 0 < x) (hx' : x < 1)
    (hs : 2*density q*√(cutoff q) ≤ √(d*x^q)) :
    V.card * (potential q d z x - budget q A d x) ≤ log (Z H z) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (rounds x)
  have cap : ∀ v ∈ V, deg H v ≤ d := fun v hv => (g.degree v hv).le
  have hl : LowerAt q d z (potential q d z x - budget q A d x) := lower_iteration hq (hz.trans_le hz') j hd hz hz' hx hx' hs hj.le
  have h := transfer (by positivity : 0 < 2*(q+1)) (by omega : 0 < q) hd
    (show LinearOn V H (q+1) from ⟨g.edges,g.uniform,g.linear⟩) cap hz hl
  have he : deficit V H d = 0 :=
    sum_eq_zero fun v hv => by simp [deg,g.degree v hv]
  simpa [he] using h

end Lee
