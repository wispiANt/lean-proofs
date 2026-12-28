module

public import Joined.BridgeInfiniteCoordinates

@[expose] public section

/-! Truncation preserves the count and Gaussian prefixes of the
infinite-coordinate construction. -/

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

theorem bridge_gsum_congr (l : ℕ) : ∀ (α i : ℕ) (S : ℝ) (w v : ℕ → ℝ),
    (∀ m, α < m → m < α+l → w m = v m) → gsum l α S i w = gsum l α S i v := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α i S w v hw
    by_cases h₁ : l ≤ 1
    · rw [gsum,gsum.eq_1 l α S i v,ite_eq_left h₁,ite_eq_left h₁]
    · have hmid : w (α+l/2) = v (α+l/2) := hw _ (by omega) (by omega)
      have hls : lsum l α S w = lsum l α S v := by unfold lsum; rw [hmid]
      by_cases h₂ : i ≤ l/2
      · rw [gsum_left (by omega) h₂,gsum_left (by omega) h₂,hls]
        exact ih _ (by omega) _ _ _ _ _ fun m hm hm' => hw m hm (by omega)
      · have hi : i = l/2+(i-l/2) := by omega
        nth_rw 1 2 [hi]
        rw [gsum_right (by omega),gsum_right (by omega),hls]
        congr 1
        exact ih _ (by omega) _ _ _ _ _ fun m hm hm' => hw m (by omega) (by omega)

theorem bridge_raw_root_error (M k j : ℕ) (hM : 1 ≤ M) (hj : j ≤ M) (w : ℕ → ℝ) :
    let g := bridgeGaussianVector M hM w
    let a := (k : ℝ)/M
    bridgeError a (cset M hM k g) g j =
      bridgeLocalDeviation (Real.sqrt (a*(1-a))) M 0 k j (Real.sqrt M*w 0) w := by
  intro g a
  let x : Vec M := WithLp.toLp 2 (fun i : Fin M => w i.val)
  let v := ext0 x.ofLp
  have hEq (i : ℕ) (hi : i < M) : v i = w i := by simp [v,x,ext0,hi]
  rw [show g = giso M hM x by rfl,bridge_root_error_identity hM hj]
  change bridgeLocalDeviation _ M 0 k j (Real.sqrt M*v 0) v = _
  unfold bridgeLocalDeviation
  rw [hEq 0 (by omega)]
  have hc : cnt M 0 k j v = cnt M 0 k j w := by
    unfold cnt
    rw [bridgeBuild_congr _ _ _ _ _ (fun m _ hm => hEq m (by omega))]
  rw [hc,bridge_gsum_congr _ _ _ _ _ _ (fun m _ hm => hEq m (by omega))]

end Diffuse
