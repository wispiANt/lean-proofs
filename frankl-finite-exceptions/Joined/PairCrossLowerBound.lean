module

public import Joined.PairCentralCrossMoment

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 380000

/-- Each cross moment with the actual aggregate dominates the
corresponding cross moment with the two cutoffs, up to the merger and
finite-rank errors. -/
theorem pair_cross_moment_lower_bounds :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hLo : -(M : ℤ) ≤ L) (hL : L ≤ (M : ℤ))
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (hSize : b.K+b.g = a.d),
    let E := 4*(M : ℝ)*mergerGain f+C*(M : ℝ)^3/min b.K b.g
    centralPairMean f (fun o u v => (f.cutoff o.1 u : ℝ)*
        ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)))-E ≤
      centralPairMean f (fun o u _ => (f.cutoff o.1 u : ℝ)*centralAggregateMean f o) ∧
    centralPairMean f (fun o u v => (f.cutoff o.2 v : ℝ)*
        ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ)))-E ≤
      centralPairMean f (fun o _ v => (f.cutoff o.2 v : ℝ)*centralAggregateMean f o) := by
  obtain ⟨K₀,C,hC,H⟩ := pair_central_conditional_cross_bound
  let c := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
  have hc : 0 ≤ c := tsum_nonneg fun _ => by positivity
  refine ⟨K₀,C+32+48*c,by positivity,?_⟩
  intro a b M L f hf hm hLo hL hKM hgM hKi hgi hK₀ hSize E
  let X (o : ChainOrders b × ChainOrders b) (u : Fin f.count) := (f.cutoff o.1 u : ℝ)
  let Y (o : ChainOrders b × ChainOrders b) (v : Fin f.count) := (f.cutoff o.2 v : ℝ)
  let A := centralAggregateMean f
  let Q (o : ChainOrders b) := pairProjectionFieldValue f ((chainOfOrders o).row 0)
  let c' := c/(((min b.K b.g : ℕ) : ℝ)/2)
  have hSelf := pair_central_self_moment f hf hm hLo hL hKM hgM hKi hgi hSize
  have hSelf' : centralPairMean f (fun o u _ => (X o u)^2) -
      ((M : ℝ)*(4*mergerGain f+32*(M : ℝ)^2/b.K)+24*(M : ℝ)^3*c') ≤
    centralPairMean f (fun o u _ => X o u*Q o.1) := by
    rw [central_pair_mean_first f hf hm (by omega) (by omega) (fun o u => (f.cutoff o u : ℝ)^2),
      central_pair_mean_first f hf hm (by omega) (by omega) (fun o u => (f.cutoff o u : ℝ)*Q o)]
    exact hSelf
  have hDiff : -(centralPairMean f (fun o u v => X o u*(A o-Y o v-Q o.1))) ≤
      C*(M : ℝ)^3/min b.K b.g := by
    refine (le_abs_self _).trans ?_
    rw [abs_neg]
    exact H f hf hm hKM hgM hKi hgi hK₀ hSize hL
  have hSub :
      centralPairMean f (fun o u v => X o u*(A o-Y o v-Q o.1)) =
      centralPairMean f (fun o u _ => X o u*A o)-
        centralPairMean f (fun o u v => X o u*Y o v)-
          centralPairMean f (fun o u _ => X o u*Q o.1) := by
    simp only [mul_sub,central_pair_mean_sub]
  rw [hSub] at hDiff
  have hXY :
      centralPairMean f (fun o u v => X o u*(X o u+Y o v)) =
        centralPairMean f (fun o u _ => (X o u)^2)+centralPairMean f (fun o u v => X o u*Y o v) := by
    have h : (fun (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) =>
        X o u*(X o u+Y o v)) =
      (fun o u v => (X o u)^2-(0-X o u*Y o v)) := by
      funext o u v
      ring
    rw [h,central_pair_mean_sub,central_pair_mean_sub]
    simp [centralPairMean,Last.Lev.realExpect]
  have hScale :
      (M : ℝ)*(4*mergerGain f+32*(M : ℝ)^2/b.K)+24*(M : ℝ)^3*c'+
          C*(M : ℝ)^3/min b.K b.g ≤ E := by
    have hMin : (0 : ℝ) < ((min b.K b.g : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < min b.K b.g by omega)
    have hKB : ((min b.K b.g : ℕ) : ℝ) ≤ b.K := by exact_mod_cast min_le_left b.K b.g
    have hK := div_le_div_of_nonneg_left
      (show 0 ≤ 32*(M : ℝ)^3 by positivity) hMin hKB
    have hEqual : 24*(M : ℝ)^3*c' = (48*c)*(M : ℝ)^3/min b.K b.g := by
      unfold c'
      ring
    rw [hEqual]
    unfold E
    linear_combination hK
  have hFirst : centralPairMean f (fun o u v => X o u*(X o u+Y o v))-E ≤
      centralPairMean f (fun o u _ => X o u*A o) := by
    rw [hXY]
    linarith only [hSelf',hDiff,hScale]
  refine ⟨hFirst,?_⟩
  change centralPairMean f (fun o u v => Y o v*(X o u+Y o v))-E ≤
      centralPairMean f (fun o _ v => Y o v*A o)
  rw [central_pair_mean_swap f (fun o u v => Y o v*(X o u+Y o v)),
    central_pair_mean_swap f (fun o _ v => Y o v*A o)]
  have hLeft : (fun (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) =>
      Y o.swap u*(X o.swap v+Y o.swap u)) = (fun o u v => X o u*(X o u+Y o v)) := by
    funext o u v
    dsimp only [X,Y,Prod.fst_swap,Prod.snd_swap]
    rw [add_comm]
  rw [hLeft]
  simpa only [X,Y,A,Prod.fst_swap,Prod.snd_swap,central_aggregate_mean_swap] using hFirst

end WindowRanks
