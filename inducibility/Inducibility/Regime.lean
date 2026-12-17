module
public import Inducibility.Exchange
public import Inducibility.Pair

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α) {t n : ℕ} {Δ : ℝ}

theorem reg_A (v i : α) : 0 ≤ M.A v i ∧ M.A v i ≤ 1 := by
  unfold A
  split <;> norm_num

theorem reg_d (v : α) : 0 ≤ M.d v :=
  sum_nonneg fun i _ => mul_nonneg (M.pos i) (M.reg_A v i).1

theorem reg_Dv (v : α) : 0 ≤ M.Dv v ∧ M.Dv v ≤ M.d v ^ 2 := by
  unfold Dv d
  rw [sq, sum_mul]
  simp only [mul_sum]
  have h (i j : α) : 0 ≤ M.w i * M.w j * M.A v i * M.A v j :=
    mul_nonneg (mul_nonneg (mul_nonneg (M.pos i) (M.pos j)) (M.reg_A _ _).1)
      (M.reg_A _ _).1
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (h i j)
      (sub_nonneg.mpr (M.reg_A _ _).2)
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact (mul_le_of_le_one_right (h i j) (sub_le_self _ (M.reg_A _ _).1)).trans
      (le_of_eq (by ring))

theorem reg_variance : M.V = ∑ v, M.w v * (M.d v)^2 - M.p^2 := by
  unfold V
  have e (v : α) : M.w v * (M.d v - M.p)^2 = M.w v * M.d v ^ 2 - M.w v * M.d v * (2*M.p) + M.w v * M.p^2 := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, M.total]
  unfold p
  ring

theorem reg_R (deg : ∀ v, M.d v ≤ Δ) : M.R ≤ 2 * Δ * M.p := by
  have b : ∑ v, M.w v * (M.d v)^2 ≤ Δ*M.p := by
    rw [p, mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm Δ, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (deg i) (M.reg_d i)) (M.pos i)
  have e : M.D ≤ Δ*M.p := (sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (M.reg_Dv v).2 (M.pos v)).trans b
  unfold R
  linarith [M.reg_variance, sq_nonneg M.p]

theorem reg_norm (f : (Fin n → α) → ℕ) :
    size (∑ x, M.mass x • Z (f x)) ≤ 1 := by
  have h : ∑ x : Fin n → α, M.mass x = 1 := by
    unfold mass
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ a => M.w a)]
    simp [M.total]
  refine (size_sum_pair _).trans (LE.le.trans ?_ (le_of_eq h))
  apply sum_le_sum
  intro x _
  have hx : 0 ≤ M.mass x := prod_nonneg fun _ _ => M.pos _
  rw [rec_smul hx]
  apply mul_le_of_le_one_right hx
  match f x with
  | 0 | 1 | _+2 => norm_num [Z,size]

theorem reg_C₁ : M.C 1 = 0 := by
  have hx (a : α) : M.h 1 a = (1,0) := by
    simp [h,mass,pairs,hits, Z]
  simp only [C, hx]
  rw [avg_scale]
  simp [g, mul_sub, sum_sub_distrib, ← sum_mul, M.total, p]

theorem reg_C₂ : M.C 2 = timesW (M.V • M.H 1) := by
  have hx (a : α) : M.h 2 a = (1-M.d a,M.d a) := by
    change M.E 1 (fun x => Z ((M.pairs x).card + (M.hits a x).card)) = _
    rw [E_cons]
    have he (i : α) : M.E 0 (fun x =>
        Z ((M.pairs (Fin.cons i x : Fin 1 → α)).card +
           (M.hits a (Fin.cons i x : Fin 1 → α)).card)) = (1-M.A a i,M.A a i) := by
      simp only [E, pairs_cons]
      by_cases hi : M.rel a i <;>
        simp [A, hi, hits, filter_singleton, pairs, mass, Z]
    simp_rw [he]
    ext <;> simp [d,Prod.fst_sum,Prod.snd_sum,smul_eq_mul,mul_sub,sum_sub_distrib,M.total]
  have h : M.C 2 = M.avg (fun v => M.g v • M.H 2) +
      M.avg (fun v => M.g v ^ 2 • timesW (M.H 1)) := by
    rw [C, ← avg_add]
    congr 1
    funext v
    ext <;> simp [hx,H_two,H_one,timesW,smul_eq_mul,g] <;> ring
  rw [h,avg_scale,avg_scale]
  have e : ∑ v, M.w v * M.g v = 0 := by
    simp [g, mul_sub, sum_sub_distrib, ← sum_mul, M.total, p]
  rw [e, zero_smul, zero_add]
  change M.V • _ = _
  ext <;> simp [timesW,smul_eq_mul,mul_sub]

theorem reg_couple (n : ℕ) :
    ∑ v, M.w v * size (M.Ah n v - M.d v • M.h n v) ≤ 4*(n:ℝ)*M.D := by
  rw [show 4*(n:ℝ)*M.D = (2*n)*(2*M.D) by ring, ← M.delta_avg, mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm (2*(n:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (M.pos v)
  rw [Ah,d,sum_smul,← sum_sub_distrib,mul_sum]
  apply (size_sum_pair _).trans
  apply sum_le_sum
  intro i _
  have h := mul_nonneg (M.pos i) (M.reg_A v i).1
  rw [← smul_sub, rec_smul h, mul_left_comm (2*(n:ℝ))]
  exact mul_le_mul_of_nonneg_left (M.h_coupling_rev n v i) h

theorem reg_del (n : ℕ) : size (M.H (n+1) - M.H n) ≤ 2*(n:ℝ)*M.p := by
  have h : M.H (n+1) - M.H n = M.avg (fun v => M.h (n+1) v - M.H n) := by
    rw [avg_sub,avg_const]
    exact congrArg (· - M.H n) (M.avg_h_succ n).symm
  rw [h]
  exact M.rec_expect _ M.d _ (M.h_deletion n)

theorem reg_insertion_bounds (deg : ∀ v, M.d v ≤ Δ) (sm : (t:ℝ)*Δ ≤ 1/16)
    (ins : ∀ n < t, 2 ≤ n → M.Insertion n Δ) : M.InsertionBounds t Δ where
  hv := sum_nonneg fun v _ => mul_nonneg (M.pos _) (sq_nonneg _)
  hd := sum_nonneg fun v _ => mul_nonneg (M.pos _) (M.reg_Dv v).1
  hdv v := (M.reg_Dv v).1
  hp := sum_nonneg fun v _ => mul_nonneg (M.pos _) (M.reg_d v)
  hΔ := by
    calc
      _ ≤ ∑ v, M.w v * Δ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (deg i) (M.pos i)
      _ = _ := by rw [← sum_mul,M.total,one_mul]
  deg v := ⟨M.reg_d v, deg v⟩
  small := sm
  norm n _ := M.reg_norm (n := n) (fun x => (M.pairs x).card)
  normh n _ v := M.reg_norm (n := n-1) (fun x => (M.pairs x).card + (M.hits v x).card)
  mean n _ lo := by
    cases n with
    | zero => omega
    | succ n => exact M.avg_h_succ n
  del n _ := M.reg_del n
  fix n _ v := (M.h_deletion n v).trans (mul_le_mul_of_nonneg_left (deg _) (by positivity))
  couple n _ _ := M.reg_couple n
  ins := ins
  init := M.reg_C₁
  two := M.reg_C₂

theorem expansion_of_insertion (ht : 2 ≤ t) (deg : ∀ v, M.d v ≤ Δ)
    (sm : (t:ℝ)*Δ ≤ 1/16) (bd : (t:ℝ)^2 * M.p ≤ 3)
    (ins : ∀ n < t, 2 ≤ n → M.Insertion n Δ) :
    size (M.H t - baseline t M.p - (t.choose 3 : ℝ) • M.Q (M.H t)) ≤
      26480 * (t:ℝ)^4 * Δ * M.R := by
  apply M.expansion (M.reg_insertion_bounds deg sm ins) ht (M.reg_R deg) bd
  · norm_num [M.H_one,baseline,G,F,prod_range_succ,Nat.choose]
  · norm_num [M.H_two,baseline,G,F,prod_range_succ,Nat.choose]

end Inducibility.Model
