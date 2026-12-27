module

public import Path
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open Finset
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Multilinear polynomials in S of degree at most k. -/
inductive Low (S : Finset I) (k : ℕ) : (Cube I → ℝ) → Prop
  | term (c : ℝ) (T : Finset I) (hs : T ⊆ S) (hk : T.card ≤ k) :
      Low S k (fun x => c * ∏ i ∈ T, spin (x i))
  | add {A B} (ha : Low S k A) (hb : Low S k B) : Low S k (fun x => A x + B x)

omit [Fintype I] [DecidableEq I] in
lemma low_const (S : Finset I) (k : ℕ) (c : ℝ) : Low S k (fun _ => c) := by
  simpa using Low.term (S := S) (k := k) c ∅ (empty_subset _) (by simp)

omit [Fintype I] [DecidableEq I] in
lemma constant_of_low {S : Finset I} {k : ℕ} {P : Cube I → ℝ}
    (h : Low S k P) (hz : S = ∅ ∨ k = 0) : ∃ c, P = fun _ => c := by
  induction h with
  | term c T hs hk =>
    have ht : T = ∅ := by
      rcases hz with h|h
      · simpa [h] using hs
      · simpa [h] using hk
    exact ⟨c, by simp [ht]⟩
  | add _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,rfl⟩

omit [Fintype I] in
lemma decompose {S : Finset I} {i : I} {k : ℕ} {P : Cube I → ℝ}
    (h : Low (insert i S) (k+1) P) :
    ∃ A B, Low S (k+1) A ∧ Low S k B ∧ ∀ x, P x = A x + spin (x i)*B x := by
  induction h with
  | term c T hs hk =>
    by_cases hi : i ∈ T
    · refine ⟨_,_,low_const S _ 0,Low.term c (T.erase i) ?_ ?_,?_⟩
      · intro j hj
        exact (mem_insert.mp (hs (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      · rw [card_erase_of_mem hi]; omega
      · intro x
        dsimp only
        rw [← mul_prod_erase _ _ hi]
        ring
    · refine ⟨_,_,Low.term c T ?_ hk,low_const S _ 0,by simp⟩
      exact fun j hj => (mem_insert.mp (hs hj)).resolve_left (by rintro rfl; contradiction)
  | add _ _ ha hb =>
    obtain ⟨A,B,a,b,e⟩ := ha
    obtain ⟨C,D,c,d,f⟩ := hb
    refine ⟨_,_,a.add c,b.add d,fun x => ?_⟩
    dsimp only
    rw [e,f]
    ring

omit [Fintype I] in
lemma invariant {S : Finset I} {i : I} {k : ℕ} {P : Cube I → ℝ}
    (h : Low S k P) (hi : i ∉ S) (x : Cube I) : P (toggle i x) = P x := by
  induction h with
  | add _ _ ha hb => dsimp only; rw [ha,hb]
  | term c T hs _ =>
    dsimp only
    congr 1
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi (hs hj)
    exact congrArg spin (Function.update_of_ne hji _ _)

def moment (P : Cube I → ℝ) (k : ℕ) := ∑ x, (P x)^k

lemma recurrence {S : Finset I} {i : I} {k : ℕ} {P A B : Cube I → ℝ}
    (ha : Low S (k+1) A) (hb : Low S k B) (hi : i ∉ S)
    (e : ∀ x, P x = A x + spin (x i)*B x) :
    moment P 2 = moment A 2 + moment B 2 ∧
    moment P 4 = moment A 4 + 6 * (∑ x, A x ^ 2 * B x ^ 2) + moment B 4 := by
  have pair (n : ℕ) : 2 * moment P n =
      ∑ x, ((A x + B x)^n + (A x - B x)^n) := by
    unfold moment
    rw [two_mul]
    conv_lhs => rhs; rw [← (toggle i).sum_comp (fun x => P x ^ n)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [e,e,invariant ha hi,invariant hb hi]
    have hx : toggle i x i = !(x i) := Function.update_self _ _ _
    rw [hx]
    cases x i <;> simp [spin,sub_eq_add_neg,add_comm]
  constructor
  · apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [pair]
    unfold moment
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [pair]
    unfold moment
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun x _ => by ring

lemma constant_bound {P : Cube I → ℝ} (k : ℕ) (hc : ∃ c, P = fun _ => c) :
    (Fintype.card (Cube I) : ℝ) * moment P 4 ≤ 9^k * moment P 2 ^ 2 := by
  obtain ⟨c,rfl⟩ := hc
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9) (n := k))
    (sq_nonneg (moment (fun _ : Cube I => c) 2))
  apply le_trans _ h
  simp [moment]
  exact le_of_eq (by ring)

theorem fourth {S : Finset I} {k : ℕ} {P : Cube I → ℝ} (h : Low S k P) :
    (Fintype.card (Cube I) : ℝ) * moment P 4 ≤ 9^k * moment P 2 ^ 2 := by
  induction S using Finset.induction_on generalizing k P with
  | empty => exact constant_bound k (constant_of_low h (.inl rfl))
  | @insert i S hi ih =>
    cases k with
    | zero => exact constant_bound 0 (constant_of_low h (.inr rfl))
    | succ k =>
      obtain ⟨A,B,ha,hb,e⟩ := decompose h
      obtain ⟨h₂,h₄⟩ := recurrence ha hb hi e
      let N : ℝ := Fintype.card (Cube I)
      let C := ∑ x, A x ^ 2 * B x ^ 2
      have cs : C^2 ≤ moment A 4 * moment B 4 := by
        have hh := sum_mul_sq_le_sq_mul_sq univ (fun x => A x ^ 2) (fun x => B x ^ 2)
        simpa only [← pow_mul,moment,show 2*2 = 4 by decide] using hh
      have mA : 0 ≤ moment A 2 := sum_nonneg fun _ _ => sq_nonneg _
      have mB : 0 ≤ moment B 2 := sum_nonneg fun _ _ => sq_nonneg _
      have mB' : 0 ≤ moment B 4 := sum_nonneg fun _ _ => by positivity
      have cross : N*C ≤ 3*9^k * moment A 2 * moment B 2 := by
        apply le_of_sq_le_sq _ (by positivity)
        calc
          _ ≤ N^2 * (moment A 4 * moment B 4) := by rw [mul_pow]; gcongr
          _ = (N*moment A 4)*(N*moment B 4) := by ring
          _ ≤ (9^(k+1)*moment A 2^2)*(9^k*moment B 2^2) :=
            mul_le_mul (ih ha) (ih hb) (by unfold N; positivity) (by positivity)
          _ = _ := by ring
      rw [h₂,h₄]
      have a := ih ha
      have b := ih hb
      rw [pow_succ] at a ⊢
      unfold C N at cross
      linarith only [a,b,cross,show 0 ≤ (9:ℝ)^k * moment B 2 ^ 2 by positivity]

/-- Squared first-moment inequality, with counting measure on the cube. -/
theorem first {S : Finset I} {k : ℕ} {P : Cube I → ℝ} (h : Low S k P) :
    (Fintype.card (Cube I) : ℝ) * moment P 2 ≤ 9^k * (∑ x, |P x|)^2 := by
  let L := ∑ x, |P x|
  let T := ∑ x, |P x| * (P x)^2
  have a : moment P 2 ^ 2 ≤ L * T := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    intro i _
    rw [← mul_assoc, ← sq, sq_abs, sq ((P i)^2)]
  have b : T^2 ≤ moment P 2 * moment P 4 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => sq_nonneg _)
      (fun i _ => by positivity)
    intro i _
    rw [mul_pow,sq_abs,← pow_mul]
  have hn : 0 ≤ moment P 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz, mul_zero]; positivity
  let N : ℝ := Fintype.card (Cube I)
  apply (mul_le_mul_iff_right₀ (pow_pos hp 3)).mp
  calc
    _ = N * (moment P 2 ^ 2)^2 := by ring
    _ ≤ N * (L*T)^2 := by unfold N; gcongr
    _ = N * L^2 * T^2 := by ring
    _ ≤ N * L^2 * (moment P 2 * moment P 4) := by unfold N; gcongr
    _ = L^2 * moment P 2 * (N * moment P 4) := by ring
    _ ≤ L^2 * moment P 2 * (9^k * moment P 2 ^ 2) :=
      mul_le_mul_of_nonneg_left (fourth h) (by positivity)
    _ = _ := by unfold L; ring

end ExactSplit
