module

public import BalanWang.Conditional
public import OAI.Geometry.HeilbronnTriangle.Main

@[expose] public section

/-!
# Unconditional disproof of Conjecture 5.2

The Heilbronn power bound is `OAI.Problem355.heilbronn_power_lower_bound` from
<https://github.com/openai/math> at commit 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

open Filter

namespace BalanWang

theorem heilbronnPowerBound : HeilbronnPowerBound := by
  obtain ⟨hη, N, P, hN, hP⟩ := OAI.Problem355.heilbronn_power_lower_bound
  refine ⟨OAI.Problem355.heilbronnExponent, hη, fun m => ?_⟩
  obtain ⟨j, hj⟩ := (hN.eventually_ge_atTop m).exists
  obtain ⟨-, hcard, hsq, harea⟩ := hP j
  let e := (P j).equivFinOfCardEq hcard
  have hne : ∀ {a b}, a ≠ b → (e.symm a : ℝ × ℝ) ≠ e.symm b := fun h h' =>
    h (e.symm.injective (Subtype.ext h'))
  exact ⟨N j, hj, fun i => e.symm i, fun i => hsq _ (e.symm i).2, fun a b c hab hac hbc =>
    harea _ (e.symm a).2 _ (e.symm b).2 _ (e.symm c).2 (hne hab) (hne hac) (hne hbc)⟩

/-- There are `η, c > 0` and arbitrarily large `n` with an `n × (n+3)` real matrix `F`, with
orthonormal rows and columns of norm at most one, such that `c n^(-5/2 + η) ≤ τ(F)`. -/
theorem large_tau :
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ 1 ≤ n ∧
      ∃ F : Matrix (Fin n) (Fin (n + 3)) ℝ, F * F.transpose = 1 ∧ (∀ j, ‖column F j‖ ≤ 1) ∧
        c * (n : ℝ) ^ (-(5 / 2) + η) ≤ tau F :=
  exists_large_tau heilbronnPowerBound

/-- Already for `k = 3` no `C(3, n) = O(log^q n)` works. -/
theorem not_polylogBoundAt_three : ¬ PolylogBoundAt 3 :=
  not_polylogBoundAt_three_of_heilbronn heilbronnPowerBound

/-- The polylogarithmic relaxation is false. -/
theorem not_polylogBound : ¬ PolylogBound :=
  not_polylogBound_of_heilbronn heilbronnPowerBound

/-- Conjecture 5.2 as stated in the arXiv version is false. -/
theorem not_arxivConjecture : ¬ ArxivConjecture :=
  not_arxivConjecture_of_heilbronn heilbronnPowerBound

end BalanWang
