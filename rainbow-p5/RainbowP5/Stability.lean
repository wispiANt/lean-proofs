module

public import RainbowP5.Edits

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type}

private theorem deficit {k p : R} {m n : Nat} (hp : 0 ≤ p)
    (h : scale k m ≤ scale k n + p) : scale k (m-n) ≤ p := by
  by_cases e : n ≤ m
  · have := congrArg (scale k) (Nat.sub_add_cancel e)
    rw [scale_add] at this; grind
  · rw [show m-n = 0 by omega]; unfold scale; grind

private theorem cut {k r e : R} (hk : 0 ≤ k) (he : 0 ≤ e)
    (l : List V) (hl : l.Nodup) (hn : scale k l.length = 3+r)
    (m : Nat) (hm : 3*m ≤ l.length) (round : Rounded k m)
    (t : V → Label) (nearby : Near r e (wt k l t)) :
    ∃ u, (∀ i, groupSize l u i = sizes l.length m i) ∧
      scale k (mass l t S + changes l (group ∘ t) u) ≤ 35800*e + 3*k := by
  obtain ⟨u,hu,cu⟩ := balance l hl _ (sizes_total _ _ hm) (group ∘ t)
  obtain ⟨hs,_,_,_,_,ha⟩ := nearby
  have side (i : Color) (hi : i ≠ 0) :
      1 ≤ scale k (groupSize l (group ∘ t) i) + 3700*e ∧
      scale k (groupSize l (group ∘ t) i) ≤ 1+7300*e := by
    rw [groupCount l t i hi]
    exact ha i hi
  have sm (i : Color) (hi : i ≠ 0) :
      scale k (sizes l.length m i - groupSize l (group ∘ t) i) ≤ 3700*e := by
    have := (side i hi).1
    have := round.1
    rw [show sizes l.length m i = m by simp [sizes,hi]]
    apply deficit <;> grind -ext
  have big : scale k (sizes l.length m 0 - groupSize l (group ∘ t) 0) ≤ 21900*e+3*k := by
    have tot := congrArg (scale k) (partition l (group ∘ t))
    simp only [scale_add,hn] at tot
    have := (side 1 (by decide)).2
    have := (side 2 (by decide)).2
    have := (side 3 (by decide)).2
    have := (roundedSizes hk hn hm round).2.2.2.2.1
    rw [show sizes l.length m 0 = l.length-3*m by rfl]
    apply deficit <;> grind -ext
  refine ⟨u,hu,?_⟩
  have hh := scale_mono hk cu
  simp only [total4,scale_add] at hh
  have := sm 1 (by decide)
  have := sm 2 (by decide)
  have := sm 3 (by decide)
  rw [scale_add]
  unfold wt at hs
  grind -ext

private theorem estimate {k r e : R} {n p g f d : Nat}
    (hk : 0 ≤ k) (hr : r ≤ 3) (hn : scale k n = 3+r) (he : 144*k ≤ e)
    (hp : scale k p ≤ 35800*e + 3*k)
    (hg : 9 ≤ scale (k^2) g + e) (hf : scale (k^2) f ≤ 9+27*k)
    (hd : d+g ≤ f+50*n+4*p*n) : scale (k^2) d ≤ 900000*e := by
  have hs := scale_mono (show 0 ≤ k^2 by have := mul_nonneg hk hk; grind) hd
  rw [scale_add,scale_add,scale_add,scaledConst (k^2) 50,scale_mul k (4*p) n,
    scaledConst k 4,hn] at hs
  have := linearError hk hr hn
  have := mul_nonneg (scale_nn hk p) (show 0 ≤ 3-r by grind)
  grind

/-- Quantitative edit stability, with exactly the rounded sizes. Use e equal
to the normalized deficit plus 144k to cover the initial deletions. -/
theorem stabilityOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    {k r e : R} (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (he : 144*k ≤ e) (tiny : 1000000*e ≤ 1)
    (G : Graph V) (free : G.Free) (l : List V) (hl : l.Nodup)
    (hn : scale k l.length = 3+r)
    (h : ∀ c, 9+144*k ≤ scale (k^2) (G.ordered l c)+e) :
    ∃ (c : Color) (m : Nat) (u : V → Color), Rounded k m ∧
      (∀ i, groupSize l u i = sizes l.length m i) ∧
      ∀ i, scale (k^2) (distance G (figure u) l (other c i) i) ≤ 900000*e := by
  obtain ⟨t,ht⟩ := G.countReduction free l hl
  have hb := sqrtBounds hr hp
  have r3 : r ≤ 3 := by grind -ext
  have he0 : 0 ≤ e := by grind -ext
  have all (c : Color) : 9 ≤ scale (k^2) (capacity l t c)+e := by
    have hh := scale_mono (show 0 ≤ k^2 by have := mul_nonneg hk hk; grind) (ht c).1
    rw [scale_add,scaledConst] at hh
    have := linearError hk r3 hn
    have := h c
    grind -ext
  obtain ⟨c,hc⟩ := stableOfPositive pos he0 tiny hk hr hp l t hn all
  obtain ⟨m,hm,round⟩ := rounding hk hp hn
  obtain ⟨u,hu,cu⟩ := cut hk he0 l hl hn m hm round _ hc
  refine ⟨c,m,u,round,hu,fun i => ?_⟩
  have ed := editTransfer G l hl t c i u (ht _).2
  have hf := (figureEstimate hk hr hp l hl hn m hm round u hu i).2
  exact estimate hk r3 hn he cu (by have := h (other c i); grind -ext) hf ed

end RainbowP5
