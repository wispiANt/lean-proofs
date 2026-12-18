module

public import TT.Interpolation

@[expose] public section

/-! Independent uniform samples of distinct coordinates and the singleton floor. -/
namespace TT
open Finset Cells
noncomputable section
variable {n N : ℕ} {F : Family (n+1)}

theorem uniform_shortfall (hr : Right F) (hN : N ≤ n+1) (k : ℕ) :
    k * mass Q F ≤ N * degree F (Fin.last n) + cost N k := by
  let S := (univ : PointSet (n+1)).powersetCard N
  have hp : (0:ℝ) < S.card := by
    unfold S
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hN
  have h (C : PointSet (n+1)) (hc : C ∈ S) :
      k * mass Q F ≤ N * degree F (Fin.last n) + cost N k := by
    have hf := shortfall C k hr
    rw [(mem_powersetCard.mp hc).2] at hf
    apply hf.trans
    apply add_le_add_right
    apply sum_le_sum
    intro j _
    have hq : Q ≤ 1-lo := sub_le_sub_left bracket.1 _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ Q_pos.le hq j) (pow_le_pow_left₀ P_pos.le bracket.2 _)
      (pow_nonneg P_pos.le _) (pow_nonneg (Q_pos.le.trans hq) _)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have avg := sum_le_sum h
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at avg
  exact le_of_mul_le_mul_left avg hp

theorem sample_bounds (hr : Right F) {M V : ℝ} (hm : M ≤ mass Q F)
    (hM : 0 < M) (hv : P^n ≤ V) (he : V = mass Q (present F))
    (hN : N ≤ n+1) :
    (N = n+1 → Q ≤ Q*V/M*(P+N*Q)) ∧
    ∀ k : ℕ, (k-N*(Q*V/M))*M ≤ cost N k := by
  have hp := P_pos
  have hq := Q_pos
  constructor
  · rintro rfl
    have h := shortfall (univ : PointSet (n+1)) 1 hr
    rw [card_univ,Fintype.card_fin,last_degree,← he] at h
    simp only [Nat.cast_one,one_mul,sum_range_one,Nat.choose_zero_right,wt,pow_zero,
      tsub_zero,mul_one] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hM]
    have h' := mul_le_mul_of_nonneg_left (hm.trans h) hq.le
    rw [pow_succ] at h'
    linarith only [h',mul_le_mul_of_nonneg_left hv (mul_pos hq hp).le]
  intro k
  have h := uniform_shortfall hr hN k
  rw [last_degree,← he] at h
  rw [sub_mul,mul_assoc (N:ℝ),div_mul_cancel₀ _ hM.ne']
  linarith only [h,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)]

theorem entry {M V D : ℝ} (hr : Right F) (hm : M ≤ mass Q F)
    (hM : 0 < M) (hv : P^n ≤ V) (he : V = mass Q (present F)) (hlt : V < M)
    (hg : D ≤ normPow (e n) M * R (deg n) (Q*V/M)) :
    Entry (min (n+1) 9) (deg n) (deg (n+1)) D (normPow (e (n+1)) M)
      (normPow (e n) M) (Q*V/M) := by
  have hp := P_pos
  have hq := Q_pos
  have hv' := (pow_pos hp _).trans_le hv
  have hn := sample_bounds hr hm hM hv he (min_le_left (n+1) 9)
  have h (m : ℕ) : normPow (e m) M ^ deg m = M/P^3 :=
    root_pow (deg_pos m) (by positivity)
  refine ⟨Real.rpow_pos_of_pos (by positivity) _,Real.rpow_pos_of_pos (by positivity) _,
    (h n).trans (h _).symm,by positivity,(div_lt_iff₀ hM).mpr
      (mul_lt_mul_of_pos_left hlt hq),fun h9 => hn.1 (by omega),fun k => ?_,hg⟩
  rw [h,mul_assoc,mul_div_cancel₀ _ (pow_pos hp 3).ne']
  exact hn.2 k
end
end TT
