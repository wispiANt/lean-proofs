module

public import Joined.LastTools.SliceNormal
public import Joined.Location.PrefixNormal
public import Joined.Location.RankDisintegration

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The rank's signed mean and centered second moment are computed
exactly, retaining the centering cancellation used in likelihood
normalization. -/
theorem rank_signed_moments {a : Parameters} (b : Split a) (S : Finset ℤ)
    (hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S)
    (hn : 0 < a.n) (hd : a.d ≤ a.n) (hm : b.m ≤ a.n) :
    let μ := a.p*b.m
    (∑ j ∈ S, b.W j*(j:ℝ)) = μ-b.K ∧
    (∑ j ∈ S, b.W j*((j:ℝ)-(μ-b.K))^2) =
      vfac (univ : Row a.n) a.d * (b.m*(1-(b.m:ℝ)/a.n)) := by
  intro μ
  let v := prefixCoeff a.n b.m
  have hμ : μ = (a.d:ℝ)*(b.m/(a.n:ℝ)) := by dsimp [μ,Parameters.p]; ring
  have hpoint (X : Row a.n) (hX : X.card = a.d) :
      (b.offset X:ℝ)-(μ-b.K) = ∑ x ∈ X, v x := by
    have hh := score_prefix_coeff (m := b.m) (mem_slice.mpr hX)
    rw [hμ]
    change _ = score v X
    rw [hh]
    push_cast [Split.offset]
    ring
  have hv : ∑ x ∈ (univ : Row a.n), v x = 0 := prefix_coeff_centered hn hm
  have hd' : a.d ≤ (univ : Row a.n).card := by simpa using hd
  have hE (f : Test a.n) : expectation (slice a.n a.d) f = smean (univ : Row a.n) a.d f := by
    rw [smean_eq]
    simp only [expectation,slice,card_powersetCard]
  constructor
  · rw [rank_weighted_sum b S hS, hE]
    have he : smean (univ : Row a.n) a.d (fun X => (b.offset X:ℝ)-(μ-b.K)) = 0 := by
      rw [smean_congr (fun X _ hX => hpoint X hX),smean_linear hd',hv,mul_zero]
    rw [smean_sub,smean_const hd'] at he
    linarith
  · rw [rank_weighted_sum b S hS, hE,
      smean_congr (fun X _ hX => congrArg (fun x : ℝ => x^2) (hpoint X hX)),smean_sq' hd' hv]
    exact congrArg (fun x => vfac (univ : Row a.n) a.d*x) (prefix_coeff_second_moment hn hm)

end Window.Location
