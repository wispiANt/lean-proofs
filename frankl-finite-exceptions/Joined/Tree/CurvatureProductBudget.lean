module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- A coordinate of an independent finite product is uniform in its own set. -/
theorem curvature_product_coordinate_expectation {q : ℕ} {Ω : Fin q → Type*}
    [∀ i, DecidableEq (Ω i)] (S : (i : Fin q) → Finset (Ω i))
    (hS : ∀ i, (S i).Nonempty) (i : Fin q) (f : Ω i → ℝ) :
    (𝔼 X ∈ Fintype.piFinset S, f (X i)) = 𝔼 Y ∈ S i, f Y := by
  classical
  let P := Fintype.piFinset S
  let R (X : (j : Fin q) → Ω j) (Y : Ω i) := X i = Y
  have hleft (X : (j : Fin q) → Ω j) (hX : X ∈ P) : (S i).filter (R X) = {X i} := by
    have hi : X i ∈ S i := Fintype.mem_piFinset.mp hX i
    ext Y
    simp only [mem_filter,mem_singleton,R]
    exact ⟨fun h => h.2.symm,fun h => ⟨h ▸ hi,h.symm⟩⟩
  have hright (Y : Ω i) (hY : Y ∈ S i) :
      (P.filter (fun X => R X Y)).card = ∏ j ∈ univ.erase i, (S j).card :=
    Fintype.card_filter_piFinset_eq_of_mem S i hY
  have hpos : 0 < ∏ j ∈ univ.erase i, (S j).card :=
    prod_pos fun j _ => card_pos.mpr (hS j)
  have he := expect_regular_incidence P (S i) R
    (fun X hX => (congrArg card (hleft X hX)).trans (card_singleton _)) hright (fun _ Y => f Y)
  have he₁ : (𝔼 X ∈ P, 𝔼 Y ∈ (S i).filter (R X), f Y) = 𝔼 X ∈ P, f (X i) := by
    exact expect_congr rfl fun X hX => by rw [hleft X hX,expect_singleton]
  have he₂ : (𝔼 Y ∈ S i, 𝔼 X ∈ P.filter (fun X => R X Y), f Y) = 𝔼 Y ∈ S i, f Y := by
    refine expect_congr rfl fun Y hY => ?_
    rw [expect_const (card_pos.mp ((hright Y hY).symm ▸ hpos))]
  rwa [he₁,he₂] at he

/-- A conditional error on the full product is controlled by the base
error and the sum of its coordinate-wise mean-square budgets. -/
theorem curvature_product_error_mean_square {q : ℕ} {Ω : Fin q → Type*}
    [∀ i, DecidableEq (Ω i)] (S : (i : Fin q) → Finset (Ω i))
    (hS : ∀ i, (S i).Nonempty) (e : ((i : Fin q) → Ω i) → ℝ)
    (c : (i : Fin q) → Ω i → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (he : ∀ X ∈ Fintype.piFinset S, |e X| ≤ B + ∑ i, |c i (X i)|) :
    (𝔼 X ∈ Fintype.piFinset S, (e X)^2) ≤
      2*B^2+2*(q : ℝ)*(∑ i, 𝔼 Y ∈ S i, (c i Y)^2) := by
  let P := Fintype.piFinset S
  have hP : P.Nonempty := by
    choose x hx using hS
    exact ⟨x,Fintype.mem_piFinset.mpr hx⟩
  have ht (X : (i : Fin q) → Ω i) (hX : X ∈ P) :
      (e X)^2 ≤ 2*B^2+2*(q : ℝ)*(∑ i, (c i (X i))^2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (he X hX) 2
    rw [sq_abs] at h
    let T := ∑ i, |c i (X i)|
    have hq : T^2 ≤ (q : ℝ)*∑ i, (c i (X i))^2 := by
      have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin q)) (fun _ => (1 : ℝ)) (fun i => |c i (X i)|)
      simpa only [T,one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] using hh
    change (e X)^2 ≤ (B+T)^2 at h
    nlinarith only [h,hq,sq_nonneg (B-T)]
  refine (expect_le_expect ht).trans_eq ?_
  simp only [expect_add_distrib,expect_const hP,← mul_expect,expect_sum_comm,P]
  congr 2
  exact sum_congr rfl fun i _ => curvature_product_coordinate_expectation S hS i (fun Y => (c i Y)^2)

end WindowTree
