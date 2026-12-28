module

public import Joined.NodeCyclicMarked
public import Joined.NodeFullTilt

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cyclic_full {n r g M marks W : ℕ}
    (hr : 0 < r) (hg : 0 < g) (hM : 20*M ≤ g) (hn : 19*(r*g) ≤ 20*n)
    (hslots : ∀ rows : ℕ, r ≤ 3*rows → marks/rows+1 ≤ W)
    (w : Fin n → ℝ) (ε osc B : ℝ) (he : 0 < ε) (ho : 0 ≤ osc) (hB : 0 ≤ B)
    (hw : ∀ x, ε ≤ w x) (hwidth : ∀ x y, |w x-w y| ≤ osc) :
    let η := max (2*(W:ℝ)/g) ((marks:ℝ)/n)
    η ≤ 1/6 → 2*(8*η/ε)*osc ≤ B →
    NodeCyclicTilt r g M marks w
      (12*(1+Real.exp B+B)*(16/ε)^2*(η^2*(∑ x,(w x-1)^2)/(r:ℝ))) := by
  intro η hη hosc b rows j i I hb hbr hrows hi hj hz k hk hl
  have hW := hslots rows hrows
  have hu := hz.trans (receivedMarkedSlots_card marks rows I)
  rw [hi] at hu
  have hi' := hu.trans (Nat.mul_le_mul_left b hW)
  have hk' : b*g ≤ 2*k := by nlinarith [Nat.mul_le_mul_left b (show g ≤ 2*(g-M) by omega)]
  have hp : 0 < k := by nlinarith
  have hfrac : (i:ℝ)/k ≤ 2*(W:ℝ)/g := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show i*g ≤ 2*W*k by
      nlinarith [Nat.mul_le_mul_right g hi', Nat.mul_le_mul_right W hk'])
  have het : max ((i:ℝ)/k) (((j+i:ℕ):ℝ)/n) ≤ η := by
    rw [hj]
    exact max_le_max hfrac le_rfl
  have ht := node_full_tilt (i:=i) (j:=j) hr hg hbr hb hM hn hk hl w ε osc B he ho hw hwidth
    (het.trans hη) (le_trans (by gcongr) hosc)
  obtain ⟨a,d,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩ := ht
  refine ⟨a,d,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄.trans ?_⟩
  rw [← mul_assoc, mul_comm (b:ℝ)]
  gcongr

end Window.Pairs
