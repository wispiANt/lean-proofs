module

public import Joined.NodeLeafSizes
public import Joined.NodeRelativePopulation
public import Joined.NodeRelativeSlots

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_relative_geometry {m N r K g k l s z t L M : ℕ} (hr : 16 ≤ r)
    (P S D Y d : ℝ) (hp : 64*Y ≤ P) (hd : 1 ≤ D) (hy : 2 ≤ Y) (hg : P^2 ≤ Y*g)
    (hk : (K:ℝ) = P^2) (ht : (t:ℝ) ≤ r*D) (hs : ((s:ℝ)+z)*P^2 ≤ r*g*D)
    (hsmall : 72*Y*D ≤ P^2) (hw : 4*D ≤ P)
    (hm : m = r*K+t) (hn : N+s+z = r*g) (ha : k = r*K+z) (hb : l+s = N)
    (hz : z ≤ t) (hL : 3*L ≤ M) (hM : 128*Y*M ≤ P^2)
    (hS : 1 ≤ S) (hSP : S ≤ P) (hvar : 32*d*S^2 ≤ P^2) :
    let W := 4*Y*D*g/P^2
    let α := 2*Y*D/P^2
    19*(r*K) ≤ 20*m ∧ 19*(r*g) ≤ 20*N ∧ 4*(r*g) ≤ 5*l ∧ 20*M ≤ K ∧ 20*M ≤ g ∧
    |(m:ℝ)-r*K| ≤ r*(4*D) ∧ |(N:ℝ)-r*g| ≤ r*W ∧
    (t:ℝ) ≤ r*W ∧ (s:ℝ) ≤ r*W ∧
    (∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g ∧ (↑(s/b+1:ℕ):ℝ) ≤ W) ∧
    (t:ℝ)+r ≤ α*(r*K) ∧ (s:ℝ)+r ≤ α*(r*g) ∧ α ≤ 1/36 ∧
    NodeLeafScales k l r K g L M P S W (4*D) (2*Y) d := by
  intro W α
  have hp' : 0 < P := by linarith
  have hr' : 0 < r := by omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := node_relative_population hr' P D Y hp' hd hy hg hs hsmall hn hb
  obtain ⟨hD,h₉,h₁₀⟩ := node_relative_slots (s:=s) hr' P D Y hp' hd hy hg
    (by linarith only [hs,show 0 ≤ (z:ℝ)*P^2 by positivity]) (by nlinarith)
  have hMK : 20*M ≤ K := by
    exact_mod_cast (show 20*(M:ℝ) ≤ K by nlinarith)
  have hMg : 20*M ≤ g := by
    exact_mod_cast (show 20*(M:ℝ) ≤ g by
      apply le_of_mul_le_mul_left _ (show 0 < Y by linarith); nlinarith)
  have hm' : (m:ℝ) = r*K+t := by exact_mod_cast hm
  have ha' : (k:ℝ) = r*K+z := by exact_mod_cast ha
  have hz' : (z:ℝ) ≤ t := by exact_mod_cast hz
  have hrD : 0 ≤ (r:ℝ)*D := by positivity
  have hw' : D ≤ W := hD
  refine ⟨by omega,h₁,h₂,hMK,hMg,abs_le.mpr (by constructor <;> linarith),h₃,
    ht.trans (mul_le_mul_of_nonneg_left hw' (by positivity)),h₉,h₁₀,?_,h₇,h₈,?_⟩
  · unfold α
    rw [hk,mul_comm (r:ℝ),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    nlinarith only [ht,mul_le_mul_of_nonneg_right hy hrD,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg r : (0:ℝ) ≤ r),hrD]
  · simp only [NodeLeafScales,Nat.cast_ofNat]
    have hki : P^2*r ≤ (k:ℝ) := by rw [← hk];nlinarith
    exact ⟨hr,hL,by omega,by omega,by omega,h₂,by linarith,by linarith,
      by linarith,hw,by linarith,hki.trans (le_mul_of_one_le_left (by positivity) (by linarith)),
      h₄,abs_le.mpr (by constructor <;> linarith),h₅,hS,hSP,hvar,by positivity,h₆⟩

end Window.Pairs
