module

public import Joined.ArtificialWideMerger

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeEval {m N n : ℕ} (A : ArtificialOrder m N n) (R : Row n)
    (a : ℕ) (cap : AdjacentRankCap) (f : ℤ → ℝ) :=
  ∑ c : Bool, capCoinWeight cap.weight c *
    ((∑ π : OrderPair m N, f (artificialCappedBlock A R a cap c π 0 0)) /
      (Fintype.card (OrderPair m N) : ℝ))

noncomputable def rankEnergy (E : (ℤ → ℝ) → ℝ) (h : ℝ) :=
  let p (t : ℝ) := (E (fun i => |(i:ℝ) - E (fun j => (j:ℝ))|^t))^(1/t)
  (p (↑(2:ℕ):ℝ))^2 + (1/(↑(260:ℕ):ℝ))*(p h)^2

theorem rank_energy_eq {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (T : Ω → ℤ)
    (E : (ℤ → ℝ) → ℝ) (h : ℝ) (he : ∀ f, (∑ x, w x * f (T x)) = E f) :
    finiteEnergy univ w (fun x => (T x:ℝ)) h (1/260) = rankEnergy E h := by
  have hf (p : ℝ) : centeredPowerNorm univ w p (fun x => (T x:ℝ)) =
      (E (fun i => |(i:ℝ) - E (fun j => (j:ℝ))|^p))^(1/p) := by
    unfold centeredPowerNorm weightedPowerNorm
    rw [he (fun i => (i:ℝ)),he (fun i => |(i:ℝ) - E (fun j => (j:ℝ))|^p)]
  simp only [finiteEnergy,rankEnergy,Nat.cast_ofNat,hf]

end Window.Pairs
