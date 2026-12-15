module

public import Lee.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lee
open Finset Real
variable {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)} {d k : ℕ}

noncomputable def localWeight (a : ℝ) (U : Finset α) :=
  exp (U.card * (1 + log a) - if U ≠ ∅ then 1 else 0)

lemma local_sum (e : Finset α) {a : ℝ} (ha : 0 < a) :
    ∑ U ∈ e.powerset, localWeight a U =
      ((exp 1 * a + 1)^e.card - 1) / exp 1 + 1 := by
  calc
    _ = ∑ U ∈ e.powerset, ((exp 1 * a)^U.card * (exp 1)⁻¹ +
        if U = ∅ then 1 - (exp 1)⁻¹ else 0) := by
      apply sum_congr rfl
      intro U _
      by_cases hu : U = ∅
      · simp [hu, localWeight]
      · simp only [localWeight, hu, ne_eq, not_false_eq_true, ite_true, ite_false, add_zero]
        rw [exp_sub, exp_nat_mul, exp_add, exp_log ha, div_eq_mul_inv]
    _ = _ := by
      have h := sum_pow_mul_eq_add_pow (exp 1 * a) 1 e
      simp only [one_pow, mul_one] at h
      rw [sum_add_distrib, ← sum_mul, h, sum_ite_eq']
      simp only [empty_mem_powerset, ite_true]
      ring

lemma local_log (e : Finset α) {a : ℝ} (ha : 0 < a) (hu : e.card = k)
    (hsmall : k * (exp 1 * a) ≤ 1) :
    log (∑ U ∈ e.powerset, localWeight a U) ≤ k * a + exp 1 * (k * a)^2 := by
  have hp : 0 < ∑ U ∈ e.powerset, localWeight a U :=
    sum_pos (fun _ _ => exp_pos _) ⟨∅, empty_mem_powerset _⟩
  refine (log_le_sub_one_of_pos hp).trans ?_
  rw [local_sum e ha, hu, add_sub_cancel_right, div_le_iff₀ (exp_pos _)]
  have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (exp 1 * a)) k
  rw [← exp_nat_mul] at h
  have h' := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |(k : ℝ) * (exp 1 * a)| ≤ 1 by rwa [abs_of_nonneg (by positivity)]))).2
  linarith only [h, h']

def hits (H : Finset (Finset α)) (W : Finset α) :=
  H.filter fun e => W ∩ e ≠ ∅

lemma incidences (g : Regular V H k d) {W : Finset α} (hw : W ⊆ V) :
    ∑ e ∈ H, ((W ∩ e).card : ℝ) = W.card * (d : ℝ) := by
  exact_mod_cast sum_card_inter (B := H) (s := W) (n := d) (fun v hv => g.degree v (hw hv))

lemma balance (g : Regular V H k d) :
    (H.card : ℝ) * k = V.card * (d : ℝ) := by
  rw [← incidences g Subset.rfl]
  have he : ∀ e ∈ H, ((V ∩ e).card : ℝ) = k := fun e h => by
    rw [inter_eq_right.mpr (g.edges e h), g.uniform e h]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]

theorem vacancy_sum (g : Regular V H k d) (hd : 0 < d)
    {a : ℝ} (ha : 0 < a) (hsmall : k * (exp 1 * a) ≤ 1) :
    ∑ W ∈ V.powerset, exp (W.card * (1 + log a) - (hits H W).card / (d : ℝ)) ≤
      exp (V.card * (a + exp 1 * k * a^2)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := binary_holder hd g.degree (fun _ => localWeight a) (fun _ _ _ => exp_pos _)
  refine le_trans (le_of_eq ?_) (h.trans (exp_le_exp.mpr ?_))
  · apply sum_congr rfl
    intro W hw
    simp only [localWeight, log_exp, sum_sub_distrib, ← sum_mul,
      incidences g (mem_powerset.mp hw), sum_boole, hits]
    congr 1
    field_simp
  · rw [div_le_iff₀ hd']
    refine le_trans (sum_le_card_nsmul _ _ ((k : ℝ) * a + exp 1 * (k * a)^2)
      fun e he => local_log _ ha (by rw [inter_eq_right.mpr (g.edges e he), g.uniform e he])
        hsmall) ?_
    rw [nsmul_eq_mul]
    exact le_of_eq (by linear_combination (a + exp 1 * k * a^2) * balance g)

end Lee
