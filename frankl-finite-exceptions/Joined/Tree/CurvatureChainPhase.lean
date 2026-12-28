module

public import Joined.Tree.CurvatureActualScoreBudget
public import Joined.Tree.CurvatureChainEndpoint
public import Joined.Tree.CurvaturePartnerDrift

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- A bounded smooth real phase of the normalized score satisfies
the same path-scale drift rate as a bounded partner test. -/
theorem curvature_chain_phase_step {Ω H : Type*} [Fintype Ω] [Fintype H]
    (hist : Ω → H) (x Δ : Ω → ℝ) (p p' : ℝ → ℝ) (M P K L : ℝ)
    (hM : 0 ≤ M) (hP : 0 < P) (hK : 0 < K) (hMP : M ≤ P) (hL : 0 ≤ L)
    (hp : ∀ y, |p y| ≤ 1) (hp' : ∀ y, |p' y| ≤ L)
    (hTaylor : ∀ y d, |p (y+d)-p y-p' y*d| ≤ L*d^2)
    (hLip : ∀ y d, |p (y+d)-p y| ≤ L*|d|)
    (hMeas : ∀ y z, hist y = hist z → x y = x z)
    (hD : (𝔼 o : Ω, |finiteHistoryAverage (fun _ => 1) Δ hist o|) ≤ 4*M/(K*P))
    (hE : (𝔼 o : Ω, (Δ o)^2) ≤ 4*M^2/(K*P^2)) :
    (𝔼 o : Ω, |finiteHistoryAverage (fun _ => 1)
      (fun y => p (x y+Δ y)-p (x y)) hist o|) ≤ 8*L/K := by
  have h := curvature_history_product_drift hist (fun _ => 1) x Δ (fun _ => 0) p p'
    1 1 L L zero_le_one zero_le_one hL hL (fun _ => by norm_num) (fun y => hp _)
    (fun y => hp' _) (fun y z he => ⟨rfl,hMeas y z he⟩)
    (fun y => hTaylor _ _) (fun y => hLip _ _)
  have hz : ∀ o, finiteHistoryAverage (fun _ : Ω => 1) (fun _ => 0) hist o = 0 := by
    intro o
    simp [finiteHistoryAverage]
  simp only [add_zero,one_mul,hz,abs_zero,Fintype.expect_const,zero_pow (by decide : (2 : ℕ) ≠ 0),
    Real.sqrt_zero,zero_mul,mul_zero] at h
  have hzero : (𝔼 _ : Ω, (0 : ℝ)) = 0 := by simp [expect_eq_sum_div_card]
  simp only [hzero,Real.sqrt_zero,zero_mul,mul_zero,add_zero] at h
  have h₁ : 4*M/(K*P) ≤ 4/K := by
    calc
      _ = (4/K)*(M/P) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hP).mpr hMP)
  have h₂ : 4*M^2/(K*P^2) ≤ 4/K := by
    calc
      _ = (4/K)*(M/P)^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) ((div_le_one hP).mpr hMP))
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left (hD.trans h₁) hL)
    (mul_le_mul_of_nonneg_left (hE.trans h₂) hL)).trans_eq (by ring))

/-- The phase transport in a single trial summand under the
private continuation. The partner factor is evaluated at the
central row and uses the avoiding-field drift. -/
theorem curvature_single_phase_move {a : Parameters} {b : Split a} {M : ℕ}
    (hm : b.m ≤ a.n) (hI : b.K+M ≤ b.m) (hO : b.g+M ≤ b.N)
    (F p w : Row a.n → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hF : ∀ X, |F X| ≤ 1) (hp : ∀ X, |p X| ≤ 1) (hw : ∀ X, |w X| ≤ 1)
    (hForward : ∀ i ∈ Ico (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun t => p ((chainOfOrders t).row (i+1))-p ((chainOfOrders t).row i)) (forwardChainHistory i) o|) ≤ B ∧
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun t => w ((chainOfOrders t).row (i+1))-w ((chainOfOrders t).row i)) (forwardChainHistory i) o|) ≤ D)
    (hBackward : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun t => p ((chainOfOrders t).row (i-1))-p ((chainOfOrders t).row i)) (backwardChainHistory i) o|) ≤ B ∧
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun t => w ((chainOfOrders t).row (i-1))-w ((chainOfOrders t).row i)) (backwardChainHistory i) o|) ≤ D)
    (i : ℤ) (hi : |i| ≤ (M : ℤ)) :
    let r (o : ChainOrders b) (j : ℤ) := (chainOfOrders o).row j
    |𝔼 o : ChainOrders b, F (r o i)*(p (r o i)-p (r o 0))*w (r o 0)| ≤
      i.natAbs*B+Real.sqrt (2*(i.natAbs*D))*Real.sqrt (2*(i.natAbs*B)) := by
  intro r
  have hz : |(0 : ℤ)| ≤ (M : ℤ) := by simp
  let t := (i.natAbs : ℝ)
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hpp (G : Row a.n → ℝ) (hG : ∀ X, |G X| ≤ 1) (c d : ℤ)
      (hc : |c| ≤ (M : ℤ)) (hd : |d| ≤ (M : ℤ)) :
      |𝔼 o : ChainOrders b, G (r o c)*(p (r o d)-p (r o c))| ≤ (d-c).natAbs*B :=
    curvature_chain_endpoint_pairing hm hI hO G p B hB hG
      (fun j hj => (hForward j hj).1) (fun j hj => (hBackward j hj).1) c d hc hd
  have hww (c d : ℤ) (hc : |c| ≤ (M : ℤ)) (hd : |d| ≤ (M : ℤ)) :
      |𝔼 o : ChainOrders b, w (r o c)*(w (r o d)-w (r o c))| ≤ (d-c).natAbs*D :=
    curvature_chain_endpoint_pairing hm hI hO w w D hD hw
      (fun j hj => (hForward j hj).2) (fun j hj => (hBackward j hj).2) c d hc hd
  have ht' : (0-i).natAbs = i.natAbs := by rw [zero_sub,Int.natAbs_neg]
  have h₁ := hpp p hp i 0 hi hz
  have h₂ := hpp p hp 0 i hz hi
  rw [ht'] at h₁
  rw [sub_zero] at h₂
  have he : (𝔼 o : ChainOrders b, (p (r o i)-p (r o 0))^2) ≤ 2*(t*B) := by
    have hEqu : (𝔼 o : ChainOrders b, (p (r o i)-p (r o 0))^2) =
        -(𝔼 o : ChainOrders b, p (r o i)*(p (r o 0)-p (r o i)))-
        (𝔼 o : ChainOrders b, p (r o 0)*(p (r o i)-p (r o 0))) := by
      rw [← expect_neg_distrib,← expect_sub_distrib]
      exact expect_congr rfl fun _ _ => by ring
    rw [hEqu]
    change _ ≤ 2*((i.natAbs : ℝ)*B)
    linarith only [h₁,h₂,neg_le_abs (𝔼 o : ChainOrders b, p (r o i)*(p (r o 0)-p (r o i))),
      neg_le_abs (𝔼 o : ChainOrders b, p (r o 0)*(p (r o i)-p (r o 0)))]
  have hG (X : Row a.n) : |F X*w X| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (hF X) (abs_nonneg _) (hw X)
  have hFG := hpp (fun X => F X*w X) hG i 0 hi hz
  rw [ht'] at hFG
  have hFG' : |𝔼 o : ChainOrders b, (F (r o i)*w (r o i))*(p (r o i)-p (r o 0))| ≤ t*B := by
    have hh : (𝔼 o : ChainOrders b, (F (r o i)*w (r o i))*(p (r o i)-p (r o 0))) =
        -(𝔼 o : ChainOrders b, (F (r o i)*w (r o i))*(p (r o 0)-p (r o i))) := by
      rw [← expect_neg_distrib]
      exact expect_congr rfl fun _ _ => by ring
    rwa [hh,abs_neg]
  have hw₁ := hww i 0 hi hz
  have hw₂ := hww 0 i hz hi
  rw [ht'] at hw₁
  rw [sub_zero] at hw₂
  exact curvature_endpoint_phase_pairing (fun o => F (r o i)) (fun o => p (r o i)) (fun o => p (r o 0))
    (fun o => w (r o i)) (fun o => w (r o 0)) (t*B) (t*D) (t*D) (2*(t*B))
    (by positivity) (by positivity) (by positivity) (fun _ => hF _) hFG' hw₁ hw₂ he
    |>.trans_eq (by rw [two_mul (t*D)])

end WindowTree
