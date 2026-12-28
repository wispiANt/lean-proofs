module

public import Joined.CentralResidualMoments
public import Joined.ChainFirstStopTransition

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Conditioning the actual weighted first-stop contribution on the
current row gives the unused-label first-stop kernel. The multiplier
can be any function of the observed row. -/
theorem actual_first_stop_row_disintegration {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (i : ℤ) (hi : -(M : ℤ) ≤ i)
    (hI₀ : 0 ≤ (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i ≤ b.N)
    (d : Row a.n → ℝ) :
    let k := ((b.K : ℤ)+i).toNat
    let l := ((b.g : ℤ)-i).toNat
    f.average (fun o u => if f.cutoff o u = i then d ((chainOfOrders o).row i) else 0) =
    𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l,
      (𝔼 x ∈ Uᶜ, 𝔼 y ∈ V,
        (private_rank_mean f i (rankPairRow b hm (U,V)) -
          private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y))))*
      d (rankPairRow b hm (U,V)) := by
  classical
  intro k l
  let R (o : ChainOrders b) := (chainOfOrders o).row i
  unfold PrivateRankTests.average Window.expectation
  rw [← expect_eq_sum_div_card,rank_row_conditioned_mean k l (by omega) (by omega)]
  apply expect_congr rfl
  intro U hU
  apply expect_congr rfl
  intro V hV
  let S := univ.filter (fun o : ChainOrders b => orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V)
  obtain ⟨e,he⟩ := uniform_prefix_exists (by omega) U hU
  obtain ⟨p,hp⟩ := uniform_prefix_exists (by omega) V hV
  have hEq : S = univ.filter (fun o : ChainOrders b => R o = R (e,p)) := by
    ext o
    simp only [S,mem_filter,mem_univ,true_and,R,chain_row_as_rank_pair hm,
      (rankPairRow_injective b hm).eq_iff,Prod.mk.injEq]
    change (orderedPrefix o.1 k = U ∧ orderedPrefix o.2 l = V) ↔
      orderedPrefix o.1 k = orderedPrefix e k ∧ orderedPrefix o.2 l = orderedPrefix p l
    rw [he,hp]
  have hRow (o : ChainOrders b) (ho : o ∈ S) : R o = rankPairRow b hm (U,V) := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ho).2
    dsimp only [R]
    rw [chain_row_as_rank_pair hm]
    change rankPairRow b hm (orderedPrefix o.1 k,orderedPrefix o.2 l) = _
    rw [h₁,h₂]
  have hTerm (o : ChainOrders b) (ho : o ∈ S) :
      (∑ u, f.weight u*(if f.cutoff o u = i then d (R o) else 0)) =
      (∑ u, f.weight u*(if f.cutoff o u = i then (1 : ℝ) else 0))*d (rankPairRow b hm (U,V)) := by
    rw [hRow o ho,sum_mul]
    exact sum_congr rfl (fun _ _ => by split_ifs <;> ring)
  rw [expect_congr (s := S) rfl hTerm,← expect_mul,hEq]
  have H := chain_conditioned_first_stop_mass f hf hm i hi hI₀ hI hO₀ hO (e,p)
  dsimp only [Prod.fst,Prod.snd] at H
  change (𝔼 o ∈ univ.filter (fun o => R o = R (e,p)),
      ∑ u, f.weight u*(if f.cutoff o u = i then (1 : ℝ) else 0)) =
    𝔼 x ∈ (orderedPrefix e k)ᶜ, 𝔼 y ∈ orderedPrefix p l,
      (private_rank_mean f i (rankPairRow b hm (orderedPrefix e k,orderedPrefix p l)) -
        private_rank_mean f (i+1)
          (rankPairRow b hm (insert x (orderedPrefix e k),(orderedPrefix p l).erase y))) at H
  rw [he,hp] at H
  rw [H]

end WindowRanks
