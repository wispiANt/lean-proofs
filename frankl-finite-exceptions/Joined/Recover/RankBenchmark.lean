module

public import Mathlib.Algebra.Field.GeomSum
public import Joined.Recover.RankLocalWindow

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- Summing the local negative ranks gives a finite lower bound on the
pure block, with the exponential loss from the local log-count estimate. -/
theorem rank_benchmark_sum (a : Parameters) (J S : ℕ) {M : ℝ}
    (hm : width a J ≤ a.n) (hJ : J ≤ a.d) (hda : a.d ≤ a.n) (hM : 0 < M)
    (hK₀ : M ≤ J) (hm₀ : M ≤ (width a J : ℝ)-J)
    (hg₀ : M ≤ (Split.pure a J).g) (hN₀ : M ≤ ((Split.pure a J).N : ℝ)-(Split.pure a J).g)
    (hs : (S : ℝ)+1 ≤ M/2)
    (hSlope : 0 < centeredRankSlope (Split.pure a J)) :
    let q := Real.exp (-centeredRankSlope (Split.pure a J))
    let E := 8*((S : ℝ)+1)^2/M
    (pureAtom a J) * Real.exp (-E) * ((1-q^(S+1))/(1-q)) ≤ (block a J).card := by
  classical
  dsimp only
  let b := Split.pure a J
  let R (i : ℕ) := b.rank (-(i : ℤ))
  let q := Real.exp (-centeredRankSlope b)
  let E := 8*((S : ℝ)+1)^2/M
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hSlope)
  have hD : (0 : ℝ) < (slice a.n a.d).card := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hda
  have hnonempty (i : ℕ) (hi : i ≤ S) : (R i).Nonempty := by
    have hi' : (i : ℝ) ≤ S := by exact_mod_cast hi
    have hM' : (S : ℝ) < M := by linarith
    have he₁ : (i : ℝ) ≤ b.K := hi'.trans (hM'.le.trans hK₀)
    have he₂ : (b.g : ℝ)+i ≤ b.N := by
      change M ≤ (b.N : ℝ)-b.g at hN₀
      linarith only [hN₀,hi',hM']
    have he₃ : b.K ≤ b.m := by
      change M ≤ (b.m : ℝ)-b.K at hm₀
      exact_mod_cast (show (b.K : ℝ) ≤ b.m by linarith only [hm₀,hM])
    apply rank_nonempty_of_bounds hm hJ
    · have h : (i : ℤ) ≤ b.K := by exact_mod_cast he₁
      omega
    · have h : (b.K : ℤ) ≤ b.m := by exact_mod_cast he₃
      omega
    · omega
    · have h : (b.g : ℤ)+i ≤ b.N := by exact_mod_cast he₂
      omega
  have hW (i : ℕ) (hi : i ≤ S) : 0 < b.W (-(i : ℤ)) := by
    unfold Split.W
    exact div_pos (by exact_mod_cast card_pos.mpr (hnonempty i hi)) hD
  have hc : (b.rank 0).card = pureAtom a J := pure_rank_count a hJ hm
  have hbound (i : ℕ) (hi : i ≤ S) : pureAtom a J*Real.exp (-E)*q^i ≤ (R i).card := by
    have h0 : 0 < b.W 0 := by simpa using hW 0 (by omega)
    have hAbs : |(-(i : ℤ))| ≤ S := by rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg i)]; omega
    have hh := rank_local_log_count b hm hJ hM hK₀ hm₀ hg₀ hN₀ hs hAbs
    change |Real.log (b.W (-(i : ℤ))/b.W 0)-centeredRankSlope b*↑(-(i : ℤ))| ≤ E at hh
    have h₀ := (neg_le_abs _).trans hh
    have h₁ : -E + (-centeredRankSlope b)*(i : ℝ) ≤ Real.log (b.W (-(i : ℤ))/b.W 0) := by
      push_cast at h₀
      linarith only [h₀]
    have h₂ := Real.exp_le_exp.mpr h₁
    rw [Real.exp_add,mul_comm (-centeredRankSlope b),Real.exp_nat_mul,Real.exp_log (div_pos (hW i hi) h0)] at h₂
    have hh' := (le_div_iff₀ h0).mp h₂
    change Real.exp (-E)*q^i*b.W 0 ≤ b.W (-(i : ℤ)) at hh'
    unfold Split.W at hh'
    rw [hc] at hh'
    rw [show Real.exp (-E)*q^i*(pureAtom a J/(slice a.n a.d).card) =
      (pureAtom a J*Real.exp (-E)*q^i)/(slice a.n a.d).card by ring] at hh'
    exact (div_le_div_iff_of_pos_right hD).mp hh'
  have hRdis : ∀ i ∈ range (S+1), ∀ j ∈ range (S+1), i ≠ j → Disjoint (R i) (R j) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro X hXi hXj
    have he₁ : b.offset X = -(i : ℤ) := (mem_filter.mp hXi).2
    have he₂ : b.offset X = -(j : ℤ) := (mem_filter.mp hXj).2
    omega
  have hsub : (range (S+1)).biUnion R ⊆ block a J := by
    intro X hX
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hX
    obtain ⟨hsl,hoff⟩ := mem_filter.mp hi
    have hoff' : ((prefixCount (width a J) X : ℕ) : ℤ)-J=-(i : ℤ) := hoff
    exact mem_filter.mpr ⟨hsl,by omega⟩
  have hsum : (∑ i ∈ range (S+1), (R i).card) ≤ (block a J).card := by
    rw [← card_biUnion hRdis]
    exact card_le_card hsub
  change pureAtom a J*Real.exp (-E)*((1-q^(S+1))/(1-q)) ≤ _
  have he : (1-q^(S+1))/(1-q) = ∑ i ∈ range (S+1), q^i := by
    rw [geom_sum_eq hq.ne]
    rw [show q^(S+1)-1=-(1-q^(S+1)) by ring,show q-1=-(1-q) by ring,neg_div_neg_eq]
  rw [he, mul_sum]
  exact (sum_le_sum fun i hi => hbound i (by have := mem_range.mp hi; omega)).trans (by exact_mod_cast hsum)

end Window.Recover
