module

public import Joined.ActualCentralResidual
public import Joined.CentralPairConditionalMean

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem uniform_prefix_exists {n k : ℕ} (hk : k ≤ n)
    (U : Row n) (hU : U ∈ slice n k) : ∃ q : Equiv.Perm (Fin n), orderedPrefix q k = U := by
  classical
  by_contra! hn
  have H := uniform_order_prefix hk (fun W => if W = U then (1 : ℝ) else 0)
  have he : (𝔼 q : Equiv.Perm (Fin n), (if orderedPrefix q k = U then (1 : ℝ) else 0)) = 0 :=
    expect_eq_zero (fun q _ => if_neg (hn q))
  rw [he,expect_eq_sum_div_card,sum_ite_eq',if_pos hU] at H
  exact (one_div_ne_zero (by exact_mod_cast (card_pos.mpr ⟨U,hU⟩).ne')) H.symm

theorem central_order_fiber_nonempty {a : Parameters} {b : Split a}
    (hk : b.K ≤ b.m) (hl : b.g ≤ b.N) (U : Row b.m) (V : Row b.N)
    (hU : U ∈ slice b.m b.K) (hV : V ∈ slice b.N b.g) :
    (centralOrderFiber b U V).Nonempty := by
  obtain ⟨p,hp⟩ := uniform_prefix_exists hk U hU
  obtain ⟨q,hq⟩ := uniform_prefix_exists hl V hV
  exact ⟨(p,q),mem_filter.mpr ⟨mem_univ _,hp,hq⟩⟩

/-- Conditional variance of the private residual at the fixed central
row, including the unobserved parts of the chain orders. -/
noncomputable def centralResidualVariance {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (μ : ℝ) (c : Fin a.n → ℝ) (U : Row b.m) (V : Row b.N) : ℝ :=
  Last.Lev.realExpect (centralOrderFiber b U V) (fun o =>
    ∑ u, f.weight u*((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0)-
      centralResidualMean f μ c U V)^2)

private theorem finite_conditional_moment {Ω Λ : Type*} [Fintype Λ]
    (S : Finset Ω) (hS : S.Nonempty) (w : Λ → ℝ) (hw : ∑ u, w u = 1)
    (F : Ω → Λ → ℝ) :
    let m := 𝔼 o ∈ S, ∑ u, w u*F o u
    (𝔼 o ∈ S, ∑ u, w u*(F o u)^2) =
      (𝔼 o ∈ S, ∑ u, w u*(F o u-m)^2)+m^2 := by
  intro m
  have hSq (o : Ω) (u : Λ) :
      w u*(F o u-m)^2 = w u*(F o u)^2-(2*m)*(w u*F o u)+w u*m^2 := by ring
  simp only [hSq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hw,one_mul,
    expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hS]
  change _ = _ - (2*m)*m + m^2+m^2
  ring

/-- The actual residual second moment splits into the mean conditional
variance and the squared norm of the conditional residual. -/
theorem actual_central_residual_second_moment {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hk : b.K ≤ b.m) (hl : b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) :
    f.average (fun o u => ((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0))^2) =
    𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
      (centralResidualVariance f μ c U V+(centralResidualMean f μ c U V)^2) := by
  let R (o : ChainOrders b) (u : Fin f.count) :=
    (f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0)
  rw [PrivateRankTests.average,Window.expectation,← expect_eq_sum_div_card]
  change (𝔼 o : ChainOrders b, ∑ u, f.weight u*(R o u)^2) = _
  rw [central_row_conditioned_mean hk hl]
  exact expect_congr rfl (fun U hU => expect_congr rfl (fun V hV =>
    finite_conditional_moment (centralOrderFiber b U V)
      (central_order_fiber_nonempty hk hl U V hU hV) f.weight hf.2.1 R))

end WindowRanks
