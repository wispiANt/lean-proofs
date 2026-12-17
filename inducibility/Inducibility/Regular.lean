module

public import Inducibility.ConditionalInsertion

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α)

theorem H_regular {r : ℝ} (hr : ∀ v, 0 < M.w v → M.d v = r) (hD : M.D = 0)
    (t : ℕ) : M.H t = baseline t r := by
  have hp : M.p = r := by
    unfold p
    conv_rhs => rw [← one_mul r, ← M.total, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rcases (M.pos v).eq_or_lt with h|h
    · simp [← h]
    rw [hr v h]
  have hd (v : α) : M.d v ≤ 1 := by
    rw [← M.total]
    exact sum_le_sum fun i _ => by unfold A; split <;> simp [M.pos i]
  have hh (n : ℕ) (hn : 1 ≤ n) : M.avg (M.h n) = M.H n := by
    cases n with
    | zero => omega
    | succ m => exact M.avg_h_succ m
  have hc (n : ℕ) : M.C n = 0 := by
    apply sum_eq_zero
    intro v _
    rcases (M.pos v).eq_or_lt with h|h
    · simp [← h]
    simp [g, hr v h, hp]
  have hm (n : ℕ) (hn : 1 ≤ n) : M.moment n = r^2 • M.H n := by
    rw [← hh n hn, ← avg_smul]
    apply sum_congr rfl
    intro v _
    rcases (M.pos v).eq_or_lt with h|h
    · simp [← h]
    simp [hr v h]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => simp [H, mass, pairs, Z, baseline, G, F]
    | 1 => rw [H_one]; norm_num [baseline,G,F,Nat.choose]
    | 2 => rw [H_two,hp]; norm_num [baseline,G,F,prod_range_succ]
    | n+3 =>
      have hi := M.insertion (n+2) (by omega) hd
      unfold Insertion at hi
      rw [hD, mul_zero] at hi
      have hl := (M.avg_size (fun v => M.h (n+3) v - M.prediction (n+2) v)).trans hi
      rw [avg_sub, hh _ (by omega)] at hl
      have heq : M.H (n+3) = M.avg (M.prediction (n+2)) := by
        apply sub_eq_zero.mp
        unfold size at hl
        exact Prod.ext (abs_nonpos_iff.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hl))
          (abs_nonpos_iff.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hl))
      rw [heq, avg_predict _ (hh _ (by omega)), hD, hc, hp, hm _ (by omega),
        ih (n+2) (by omega), ih (n+2-1) (by omega), baseline_succ (n+2)]
      ext <;> simp [flow, timesW, timesZ, smul_eq_mul] <;> ring

theorem uniform_formula (hi : ∀ i j, 0 < M.w i → 0 < M.w j → (M.rel i j ↔ i = j))
    (hu : ∀ i j, 0 < M.w i → 0 < M.w j → M.w i = M.w j) :
    ∃ q : ℕ, 0 < q ∧ ∀ t, M.H t = baseline t (1/(q : ℝ)) := by
  let s := univ.filter fun i => 0 < M.w i
  obtain ⟨a,ha⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, M.w i ≠ 0 by rw [M.total]; norm_num)
  have ha' := (M.pos a).lt_of_ne (Ne.symm ha.2)
  refine ⟨s.card, card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha'⟩⟩, ?_⟩
  have hs : (s.card : ℝ) * M.w a = 1 := by
    rw [← M.total, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact hu a i ha' (by assumption)
    · linarith [M.pos i]
  have hdeg (v : α) (hv : 0 < M.w v) : M.d v = 1 / (s.card : ℝ) := by
    rw [d, sum_eq_single v]
    · simp only [A, M.refl, ite_true,mul_one,hu v a hv ha']
      exact (eq_div_iff (by intro h; rw [h,zero_mul] at hs; norm_num at hs)).mpr
        (by rwa [mul_comm])
    · intro i _ h
      rcases (M.pos i).eq_or_lt with h0|h0
      · simp [← h0]
      simp [A,hi v i hv h0, Ne.symm h]
    · simp
  apply M.H_regular hdeg
  apply sum_eq_zero
  intro v _
  rcases (M.pos v).eq_or_lt with h|h
  · simp [← h]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rcases (M.pos i).eq_or_lt with hi'|hi'
  · simp [← hi']
  rcases (M.pos j).eq_or_lt with hj'|hj'
  · simp [← hj']
  simp only [A, hi v i h hi', hi v j h hj', hi i j hi' hj']
  split_ifs <;> simp_all

end Inducibility.Model
