module

public import Joined.Tree.CutoffMoments
public import Joined.Tree.LastPassing

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- Convert the positive survival and negative rejection bounds of an
actual clipped, nested rank test to an absolute moment bound. On the
negative side the tail at j rejects at rank 1−j. -/
theorem clipped_chain_absolute_moment
    (S : Finset Ω) (μ : Ω → ℝ) (pass : Ω → ℤ → Prop)
    [∀ x : Ω, DecidablePred (pass x)]
    (M L a h p : ℕ) (ha : 0 < a) (hh : 2 ≤ h) (hp : h+1 ≤ p)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hnorm : ∑ x ∈ S, μ x = 1)
    (hnest : ∀ x ∈ S, ∀ z t : ℤ, -(M : ℤ) < z → z ≤ t → t ≤ (L : ℤ) →
      pass x t → pass x z)
    (hpos : ∀ j : ℕ, 1 ≤ j → j ≤ L →
      (∑ x ∈ S.filter (fun x => pass x j), μ x) ≤ C*((a : ℝ)/j)^p)
    (hneg : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      (∑ x ∈ S.filter (fun x => ¬pass x (1-j : ℤ)), μ x) ≤ C*((a : ℝ)/j)^p+B/j) :
    let T := fun x => lastPassing (-(M : ℤ)) L (pass x)
    (∑ x ∈ S, μ x*(|(T x : ℝ)|)^h) ≤
      (h : ℝ)*(2*(1+C)*(a : ℝ)^h + B*(M : ℝ)^(h-1)) := by
  intro T
  let P x := (T x).toNat
  let N x := (-T x).toNat
  have ht (x : Ω) : -(M : ℤ) ≤ T x ∧ T x ≤ (L : ℤ) :=
    lastPassing_bounds (by omega) (pass x)
  have hP x : P x ≤ L := by dsimp [P]; have h := (ht x).2; omega
  have hN x : N x ≤ M := by dsimp [N]; have h := (ht x).1; omega
  have hPt (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j ≤ L) :
      S.filter (fun x => j ≤ P x) = S.filter (fun x => pass x j) := by
    ext x
    simp only [mem_filter]
    refine and_congr_right fun hx => ?_
    have he : j ≤ P x ↔ (j : ℤ) ≤ T x := by dsimp [P]; omega
    exact he.trans (lastPassing_survival (pass x) (mem_Ioc.mpr ⟨by omega,by omega⟩) (hnest x hx))
  have hNt (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j ≤ M) :
      S.filter (fun x => j ≤ N x) = S.filter (fun x => ¬pass x (1-j : ℤ)) := by
    ext x
    simp only [mem_filter]
    refine and_congr_right fun hx => ?_
    have he : j ≤ N x ↔ ¬ (1-j : ℤ) ≤ T x := by dsimp [N]; omega
    exact he.trans (not_congr (lastPassing_survival (pass x)
      (mem_Ioc.mpr ⟨by omega, by omega⟩) (hnest x hx)))
  have hposMom := cutoff_rejection_moment S μ P a L h p ha hh hp C 0 hC le_rfl hμ hnorm
    (fun x _ => hP x) (fun j hj hjL => by
      rw [hPt j hj hjL, zero_div, add_zero]
      exact hpos j hj hjL)
  have hnegMom := cutoff_rejection_moment S μ N a M h p ha hh hp C B hC hB hμ hnorm
    (fun x _ => hN x) (fun j hj hjM => by rw [hNt j hj hjM]; exact hneg j hj hjM)
  have hadd (x : Ω) : |(T x : ℝ)|^h = (P x : ℝ)^h+(N x : ℝ)^h := by
    rcases le_total 0 (T x) with hx | hx
    · have he : (P x : ℝ) = (T x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
      have hn : N x = 0 := by dsimp [N]; omega
      rw [he, hn, Nat.cast_zero, zero_pow (by omega : h ≠ 0), add_zero, abs_of_nonneg (by exact_mod_cast hx)]
    · have he : (N x : ℝ) = -(T x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hx)
      have hn : P x = 0 := by dsimp [P]; omega
      rw [he, hn, Nat.cast_zero, zero_pow (by omega : h ≠ 0), zero_add, abs_of_nonpos (by exact_mod_cast hx)]
  simp_rw [hadd, mul_add, sum_add_distrib]
  exact (add_le_add hposMom hnegMom).trans_eq (by ring)

end WindowTree
