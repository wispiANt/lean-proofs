module

public import Joined.TripleBandRoom

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TripleMargins (n m a b : ℕ) (l h : ℤ) (η P : ℝ) : Prop :=
  0 < m ∧ 16*m ≤ n ∧ (η*P)^2 ≤ m ∧
  (m : ℤ) ≤ a+(l+l-h) ∧ (a : ℤ)+(h+h-l) ≤ 4*m ∧
  (m : ℤ) ≤ b+(l+l-h) ∧ (b : ℤ)+(h+h-l) ≤ 4*m

theorem triple_margin_band (n m a b : ℕ) (l h : ℤ) (η P : ℝ)
    (hl : l ≤ 0) (hh : 0 ≤ h) (hm : TripleMargins n m a b l h η P)
    (i j : ℤ) (hi : i ∈ Icc (l+l-h) (h+h-l)) (hj : j ∈ Icc (l+l-h) (h+h-l)) :
    TripleBand n m a b ((a : ℤ)+i).toNat ((b : ℤ)+j).toNat η P := by
  obtain ⟨hm,hn,he,h₁,h₂,h₃,h₄⟩ := hm
  rw [mem_Icc] at hi hj
  refine ⟨hm,hn,he,?_⟩
  repeat' constructor <;> omega

end Window.Pairs
