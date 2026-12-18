module

public import Brace.Shadow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A common random restriction reduces the comparison at two biases
whose sum is at most one to reflection. No differentiation needed. -/
open Finset EF
namespace Brace
variable {n s : ℕ} {A : Family n} {u v : ℝ}

private theorem restrict_sum (X : PointSet n) (b c : ℝ) :
    (∑ U : PointSet n with X ⊆ U, b^(U.card-X.card)*c^(n-U.card)) =
      (b+c)^(n-X.card) := by
  have he := sum_pow_mul_eq_add_pow b c Xᶜ
  rw [card_compl,Fintype.card_fin] at he
  rw [← he]
  apply sum_bij' (fun U _ => U \ X) (fun Y _ => X ∪ Y)
  · intro U _
    apply mem_powerset.mpr
    intro i hi
    exact mem_compl.mpr (mem_sdiff.mp hi).2
  · intro Y _
    exact mem_filter.mpr ⟨mem_univ _,subset_union_left⟩
  · intro U hU
    exact union_sdiff_of_subset (mem_filter.mp hU).2
  · intro Y hY
    have sub := mem_powerset.mp hY
    ext a
    have hn : a ∈ Y → a ∉ X := fun ha => mem_compl.mp (sub ha)
    simp only [mem_sdiff,mem_union]
    tauto
  · intro U hU
    have sub := (mem_filter.mp hU).2
    have := card_le_card sub
    rw [card_sdiff_of_subset sub,show n-X.card-(U.card-X.card) = n-U.card by omega]

private theorem norm_sum (A : Family n) (pair : ∀ X ∈ A, ∀ Y ∈ A, s ≤ (X ∩ Y).card)
    (hu : 0 < u) (v : ℝ) :
    μ u A / u^s = ∑ U : PointSet n, (1-u-v)^(n-U.card) *
      ∑ X ∈ A with X ⊆ U, u^(X.card-s)*v^(U.card-X.card) := by
  simp only [mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm]
  unfold μ
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun X hx => ?_
  have h := pair X hx X hx
  rw [inter_self] at h
  rw [← sum_filter]
  have h1 : u^X.card * (1-u)^(n-X.card) * (u^s)⁻¹ =
      u^(X.card-s)*(1-u)^(n-X.card) := by
    rw [← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hu.ne'),mul_right_comm _ _ (u^s),
      ← pow_add,Nat.sub_add_cancel h]
  rw [h1,show 1-u = v + (1-u-v) by ring,← restrict_sum,mul_sum]
  apply sum_congr rfl
  intro U _
  ring

theorem compare_mass (up : Up A) (pair : ∀ X ∈ A, ∀ Y ∈ A, s ≤ (X ∩ Y).card)
    (hu : 0 < u) (uv : u ≤ v) (hsum : u + v ≤ 1) :
    μ u A / u^s ≤ μ v A / v^s := by
  rw [norm_sum A pair hu v,norm_sum A pair (hu.trans_le uv) u,
    show 1-v-u = 1-u-v by ring]
  apply sum_le_sum
  intro U _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  rw [← sub_nonneg,← sum_sub_distrib]
  apply pairedSum up pair U (fun k => v^(k-s)*u^(U.card-k) - u^(k-s)*v^(U.card-k))
  intro k hsk hk
  constructor
  · apply sub_nonpos.mpr
    have e : U.card-k = (k-s)+(U.card+s-2*k) := by omega
    rw [e,pow_add,pow_add v (k-s)]
    calc
      _ = u^(k-s)*(v^(k-s)*u^(U.card+s-2*k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu.le uv _) (pow_nonneg (hu.le.trans uv) _)) (pow_nonneg hu.le _)
  · rw [show U.card+s-k-s = U.card-k by omega, show U.card-(U.card+s-k) = k-s by omega]
    ring

end Brace
