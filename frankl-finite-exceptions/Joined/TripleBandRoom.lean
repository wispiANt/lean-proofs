module

public import Joined.TrialEarlierBound

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TripleBand (n m a b x y : ℕ) (η P : ℝ) : Prop :=
  0 < m ∧ 16*m ≤ n ∧ (η*P)^2 ≤ m ∧
  m ≤ a ∧ a ≤ 4*m ∧ m ≤ b ∧ b ≤ 4*m ∧
  m ≤ x ∧ x ≤ 4*m ∧ m ≤ y ∧ y ≤ 4*m

theorem triple_band_room (n m a b x y : ℕ) (η P : ℝ) (h : TripleBand n m a b x y η P) :
    0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ (η*P)^2 ≤ a ∧ (η*P)^2 ≤ b ∧
    (η*P)^2 ≤ x ∧ (η*P)^2 ≤ y ∧
    ∀ u v w : ℕ, m ≤ u → u ≤ 4*m → m ≤ v → v ≤ 4*m → m ≤ w →
    (u : ℝ)+v ≤ (4/5 : ℝ)*n ∧ (u : ℝ) ≤ 6*v ∧ (v : ℝ) ≤ 6*w ∧
    u-1+2*v ≤ n ∧ u+v ≤ n ∧ (η*P)^2 ≤ (n : ℝ) - ↑(u+v : ℕ) := by
  obtain ⟨hm,hn,hs,ha,_,hb,_,hx,_,hy,_⟩ := h
  refine ⟨hm.trans_le ha,hm.trans_le hb,hm.trans_le hx,hm.trans_le hy,
    hs.trans (by exact_mod_cast ha),hs.trans (by exact_mod_cast hb),
    hs.trans (by exact_mod_cast hx),hs.trans (by exact_mod_cast hy),?_⟩
  intro u v w hu hu' hv hv' hw
  refine ⟨?_,?_,?_,by omega,by omega,hs.trans ?_⟩
  · have hh : (u : ℝ) + v ≤ (n : ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast (show (u+v)*2 ≤ n by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact_mod_cast (show u ≤ 6*v by omega)
  · exact_mod_cast (show v ≤ 6*w by omega)
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show m+(u+v) ≤ n by omega)

end Window.Pairs
