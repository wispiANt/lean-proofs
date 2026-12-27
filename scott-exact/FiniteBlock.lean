module

public import FiniteCut
public import Knots

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Cells
open Reduced

/-- Each cell may use a free bound from interpolation or an entropy price.
The certified lower slack g can be strictly smaller than the actual slack. -/
def Price (n : ℕ) (ρ τ R : ℝ) : Prop :=
  ∃ g K : ℝ, 0 ≤ g ∧ g ≤ 1-τ ∧ 0 ≤ K ∧ (1-g)*K ≤ R ∧
    ((∃ m, n ≤ m ∧ FreeBound m ρ g K) ∨
     (∃ N L : ℝ, (n:ℝ) ≤ N ∧ n*ρ ≤ N ∧ 1 ≤ L ∧ L-1-log L ≤ N*g ∧ N/L ≤ K))

lemma Price.sound {n : ℕ} {ρ τ R : ℝ} (h : Price n ρ τ R)
    (hn : 0 < n) (hp : 0 < ρ) (ht : 0 < τ) : Ceiling n ρ (1-τ) (R/τ) := by
  obtain ⟨g,K,hg,hgt,hk,hR,hs⟩ := h
  have hu : K ≤ R/τ := (le_div_iff₀ ht).mpr (by nlinarith)
  have hc : Ceiling n ρ (1-τ) K := by
    rcases hs with ⟨m,hm,hf⟩|⟨N,L,hN,hr,hl,he,hk'⟩
    · exact hf.ceiling hn hm hp hg hgt
    have hx := Entropy.ceiling hn hp (hg.trans hgt) hN hr hl
      (he.trans (mul_le_mul_of_nonneg_left hgt ((Nat.cast_nonneg n).trans hN)))
    intro s t M hs hs' ht ht' hm hm' w u X α ha
    exact (hx s t M hs hs' ht ht' hm hm' ha).trans hk'
  intro s t M hs hs' ht ht' hm hm' w u X α ha
  exact (hc s t M hs hs' ht ht' hm hm' ha).trans hu

end TwoColours.Cells
