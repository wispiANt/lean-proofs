module

public import Saving
public import FiniteRanges
public import TailRates
public import TailOrdinary
public import TailExtra
public import TailLate

@[expose] public section

open Set Real
namespace TwoColours
open Tail Entropy

/-- Uniform large-rank estimates for L ≥ 173. -/
theorem largeWeighted {r : ℕ} (hr : 29929 ≤ r) : Weighted r := by
  apply Tail.reduce hr
  intro L hl he k
  have s : SmoothClock k.clock k.strip.dh k.strip.data.dy k.strip.m :=
    k.strip.data.smooth (by omega)
  have u := uniform hr hl he k
  have h := shape k
  obtain ⟨A,ha,ha'⟩ := ordinary hr hl he s u
  obtain ⟨B,hb,hb'⟩ := Tail.extra hr hl he s h u
  obtain ⟨D,hd,hd'⟩ := Tail.late hr hl he k u
  refine ⟨fun j => A j + B j + D j,?_,?_⟩
  · intro j hj l p q hl0 hlp hp hlq hq
    have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl0.trans_le hlp,hp⟩
    rw [mul_add]
    refine add_le_add (h.pointwise s hj (by omega) hl0 hlp hp
      (add_nonneg (ha j hj).1 (hb j hj).1) ?_) (hd j hj q ⟨hl0.trans_le hlq,hq⟩)
    intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl0.trans hv.1,hv.2.trans hp⟩
    have ho := (h.ordinary (j := j) s hv' hp' hv.2.le).trans ((ha j hj).2 v hv')
    rw [s.single_eq hj hv']
    split
    next ht => linarith only [ho,(hb j hj).2 v hv' p hp' hv.2.le ht]
    next => linarith only [ho,(hb j hj).1]
  · rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith only [ha',hb',hd']

/-- The certified blocks overlap the analytic tail. -/
theorem weighted_upper {r : ℕ} (hr : 94 ≤ r) : Weighted r := by
  rcases lt_or_ge r 29929 with h|h
  · exact upperBlocksWeighted hr (by omega)
  exact largeWeighted h

end TwoColours
