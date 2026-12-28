module

public import Joined.NodeDesignSizes

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeLeafScales (m N r K g L M : ℕ) (P S W W₀ Y d : ℝ) : Prop :=
  16 ≤ r ∧ 3*L ≤ M ∧ 8*M ≤ K ∧ 8*M ≤ g ∧ r*K ≤ m ∧ 4*(r*g) ≤ 5*N ∧
  1 ≤ Y ∧ (↑(32:ℕ):ℝ)*Y ≤ P ∧ 0 ≤ W ∧ W₀ ≤ P ∧ (↑(64:ℕ):ℝ)*Y*M ≤ P^2 ∧
  P^2*r ≤ Y*m ∧ P^2*r ≤ Y*N ∧ |(m:ℝ)-r*K| ≤ r*W₀ ∧ |(N:ℝ)-r*g| ≤ r*W ∧
  1 ≤ S ∧ S ≤ P ∧ (↑(32:ℕ):ℝ)*d*S^2 ≤ P^2 ∧ 0 ≤ W₀ ∧ W*P^2 ≤ Y*W₀*((N:ℝ)/r)

theorem node_leaf_sizes {m N r K g L M : ℕ} {P S W W₀ Y d : ℝ}
    (hs : NodeLeafScales m N r K g L M P S W W₀ Y d)
    (x y z : ℕ) (hx : x ≤ g ∧ ((g-x:ℕ):ℝ) ≤ W) (hy : y ≤ g ∧ ((g-y:ℕ):ℝ) ≤ W)
    (hz : z ≤ g ∧ ((g-z:ℕ):ℝ) ≤ W) :
    let t := (m:ℝ)/r
    let u := (N:ℝ)/r
    let ρ := 2*W₀/P^2
    PairDesignSizes m K K (-(M:ℤ)) L r t P Y ρ ∧
    PairDesignSizes N x y (-(L:ℤ)) (- -(M:ℤ)) r u P Y ρ ∧
    TripleDesignSizes m K K K (-(M:ℤ)) L r t P (2*Y) ∧
    TripleDesignSizes N x y z (-(L:ℤ)) (- -(M:ℤ)) r u P (2*Y) := by
  simp only [NodeLeafScales,Nat.cast_ofNat] at hs
  obtain ⟨hr,hl,_,_,_,_,hY,hP,hW,hw,hm,hi,ho,hk,hg,_,_,_,hw₀,hrel⟩ := hs
  have h (i : ℕ) (hu : i ≤ g ∧ ((g-i:ℕ):ℝ) ≤ W) : |(i:ℝ)-g| ≤ W := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu.1)),← Nat.cast_sub hu.1]
    exact hu.2
  have h₁ : |(K:ℝ)-K| ≤ W₀ := by simpa using hw₀
  have h₂ : |(L:ℤ)| ≤ M := by rw [abs_le]; omega
  have h₃ : |-(M:ℤ)| ≤ M := by rw [abs_le]; omega
  have i := node_design_sizes m r K M K K K _ _ P Y W₀ W₀ hr hY hP hw hw₀ (by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hi hw₀]) hm h₃ h₂ hi hk h₁ h₁ h₁
  have o := node_design_sizes N r g M x y z (-(L:ℤ)) (- -(M:ℤ)) P Y W W₀ hr hY hP hw hw₀ hrel hm
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) ho hg (h x hx) (h y hy) (h z hz)
  exact ⟨i.1,o.1,i.2,o.2⟩

end Window.Pairs
