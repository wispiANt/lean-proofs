module

public import AlonThree.Setup
public import AlonThree.Recursion
public import AlonThree.AmplifyBounds

@[expose] public section

/-! # Uniform numerical budgets at a descent

The scale threshold depends only on the fixed parameters, before choosing
the child graph, the quota exponent or the site probability increment.
-/
namespace AlonThree.Plan
open Descent.Setup Stage Filter

structure Numeric (b C v τ D x N : ℕ) (Δ : ℝ) : Prop where
  pay : 2^(3*r b v)*x ≤ D
  blocks : (2^τ)^b ≤ D
  lists : 3*W b v ≤ x
  order : 2^(1001*v^2+2*r b v+3) ≤ N
  menu : 6*W b v+2 ≤ 2^(2*(C*v))
  log_units : 6*τ ≤ 2^(2*(C*v))
  margin : 3 ≤ (2:ℝ)^(8*growth b*v)*Δ
  slots : (N:ℝ)/2^(v^2) ≤ D*(slotRate b (C*v)/8)^2
  sites : (N:ℝ)/2^(v^2) ≤ (x:ℝ)/3*(Δ/6)^2
  eight : 8 ≤ (N:ℝ)/2^(v^2)
  omitted : H b v τ*2^(v+3) ≤ 2^τ
  radius : v+3 ≤ 25*r b v
  grows : v+3 ≤ C*v
  units : 10*v ≤ τ

namespace Numeric
variable {b C v τ D x N : ℕ} {Δ : ℝ}

private theorem tails (slot : N ≤ D * 2^(4*(C*v))) (site : 3*N ≤ x * 2^(4*(C*v)))
    (hΔ : 1/2^(6*growth b*v) ≤ Δ)
    (first : 4*(C*v) + 2*(4*growth b*(C*v)+3) ≤ v^2)
    (second : 4*(C*v) + 2*(6*growth b*v+3) ≤ v^2) :
    (N:ℝ)/2^(v^2) ≤ D*(slotRate b (C*v)/8)^2 ∧
    (N:ℝ)/2^(v^2) ≤ (x:ℝ)/3*(Δ/6)^2 := by
  constructor
  · apply neg_le_neg_iff.mp
    apply Real.exp_le_exp.mp
    apply Amplify.tail_budget (Nat.cast_nonneg N) _ _ first
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast slot
    · unfold slotRate
      rw [pow_add, div_div]
      norm_num
  · apply neg_le_neg_iff.mp
    apply Real.exp_le_exp.mp
    apply Amplify.tail_budget (Nat.cast_nonneg N) _ _ second
    · rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (3:ℝ)]
      exact_mod_cast site
    · rw [pow_add, ← div_div]
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ) < 6)
        (by norm_num : (6:ℝ) ≤ 2^3)).trans (div_le_div_of_nonneg_right hΔ (by norm_num))

private theorem density (hΔ : 1/2^(6*growth b*v) ≤ Δ) (hv : 1 ≤ growth b*v) :
    3 ≤ (2:ℝ)^(8*growth b*v)*Δ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hΔ (by positivity))
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 2^2) (by positivity)).trans ?_
  rw [← pow_add,mul_assoc 6,mul_assoc 8]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem lengths {u r w : ℕ} (hw : 100*r ≤ w) (hr : u ≤ r) (hu : 1 ≤ u)
    (big : w ≤ v^2) (many : 2000*v^2 ≤ τ) (hb : 1 ≤ b)
    (size : 2^(10*b*τ) ≤ N) (large : N ≤ x * 2^(2*w)) :
    3*2^(10*u) ≤ x ∧ 2^(1001*v^2+2*r+3) ≤ N ∧
    6*2^(10*u)+2 ≤ 2^(2*w) ∧ 8 ≤ (N:ℝ)/2^(v^2) := by
  have count : 2^τ ≤ N := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.le_mul_of_pos_left τ (by omega : 0 < 10*b))).trans size
  refine ⟨?_,(Nat.pow_le_pow_right (by decide) (by omega)).trans count,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(2*w))
    refine le_trans ?_ (count.trans large)
    rw [mul_assoc,← pow_add]
    refine (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hp : 0 < (2:ℕ)^(10*u) := by positivity
    refine le_trans (by omega : _ ≤ 8*2^(10*u)) ?_
    rw [show (8:ℕ)=2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [le_div_iff₀ (by positivity)]
    have bd : 8 * (2:ℕ)^(v^2) ≤ N := by
      rw [show (8:ℕ)=2^3 by decide,← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans count
    exact_mod_cast bd

end Numeric

theorem eventual_numeric (b C F : ℕ) (hb : 500000 ≤ b) (hC : 2000000*(b+1) ≤ C) :
    ∀ᶠ v : ℕ in atTop, ∀ (τ D x N a : ℕ) (Δ : ℝ),
      v^8 ≤ τ → τ ≤ v^F → N = D*a+x → a ≤ 2^(growth b*v) →
      x*2^((C*v+1)/2) ≤ N → N ≤ x*2^(2*(C*v)) → 2^(10*b*τ) ≤ N →
      1/2^(6*growth b*v) ≤ Δ → Numeric b C v τ D x N Δ := by
  filter_upwards [ScaleBounds.eventual_monomial 6 F, eventually_ge_atTop 2000,
    eventually_ge_atTop (4*C+2*(4*growth b*C+6*growth b+3))] with v poly hv huge
  intro τ D x N a Δ lo hi count block small large size hΔ
  have many : 2000*v^2 ≤ τ := by
    refine le_trans ?_ lo
    refine (Nat.mul_le_mul_right _ hv).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hw : 100*r b v ≤ C*v := by
    unfold r
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right v hC
  have hr : growth b*v ≤ r b v := Nat.mul_le_mul_right _ (by unfold growth; omega)
  have hu : v ≤ growth b*v := Nat.le_mul_of_pos_left _ (by unfold growth; omega)
  have big : C*v ≤ v^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu' : 1 ≤ growth b*v := by omega
  have hτ : growth b*v ≤ τ := by omega
  obtain ⟨pay,slot,site,blocks⟩ := list_sizes count block
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 50*r b v ≤
      (C*v+1)/2))).trans small) large size hu' hr hw (by omega) hτ
  obtain ⟨lists,order,menu,eight⟩ := Numeric.lengths hw hr hu' big many (by omega) size large
  have bound := Nat.mul_le_mul_right v huge
  rw [add_mul,mul_assoc, mul_assoc 2, add_mul,add_mul,mul_assoc _ C,← sq] at bound
  obtain ⟨slots,sites⟩ := Numeric.tails slot site hΔ
    (by omega)
    (by omega)
  refine ⟨pay,blocks,?_,order,?_,?_,Numeric.density hΔ hu',slots,sites,eight,
    ?_,by omega,by omega,by omega⟩
  · simpa only [W,mul_assoc 10] using lists
  · simpa only [W,mul_assoc 10] using menu
  · exact ((Nat.mul_le_mul_left 6 hi).trans poly.le).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold H
    rw [← pow_add,mul_assoc 500]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end AlonThree.Plan
