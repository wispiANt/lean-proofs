module

public import RainbowP5.Scale

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem sqrtBounds {r : R} (hr : r^2 = 8) (hp : 0 ≤ r) :
    2825 ≤ 1000*r ∧ 1000000*r ≤ 2828428 := by
  constructor
  · by_cases h : 1000*r < 2825
    · have := mul_pos (show 0 < 2825-1000*r by grind) (show 0 < 2825+1000*r by grind)
      grind
    grind
  · by_cases h : 2828428 < 1000000*r
    · have := mul_pos (show 0 < 1000000*r-2828428 by grind)
        (show 0 < 1000000*r+2828428 by grind)
      grind
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem scaledConst (k : R) (a n : Nat) :
    scale k (a*n) = (a : R) * scale k n := by unfold scale; grind

theorem rounded {k r : R} {n e : Nat} (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (hn : scale k n = 3+r) (h : 9000000 ≤ 1000000*scale (k^2) e + 1) : 264935*n^2 ≤ 1000000*e := by
  have hb := sqrtBounds hr hp
  by_cases bad : 1000000*e ≤ 264935*n^2
  · have hh := scale_mono (show 0 ≤ k^2 by have := mul_nonneg hk hk; grind) bad
    rw [scaledConst,scaledConst,Nat.pow_two,scale_mul,hn] at hh
    grind
  omega

variable {V : Type}

theorem stableOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    {k r e : R} (he : 0 ≤ e) (tiny : 1000000*e ≤ 1) (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (l : List V) (t : V → Label) (hn : scale k l.length = 3+r)
    (h : ∀ c, 9 ≤ scale (k^2) (capacity l t c)+e) :
    ∃ c, Near r e (wt k l (turn c ∘ t)) := by
  have hl : l ≠ [] := by
    intro e
    subst l
    simp only [List.length_nil,scale] at hn
    grind
  obtain ⟨c,hc⟩ := concentration l hl t (fun i => rounded hk hr hp hn (by have := h i; grind)) pos
  have hb := sqrtBounds hr hp
  have hs := scale_mono hk (Nat.le_of_lt hc)
  rw [scaledConst,scaledConst,hn] at hs
  refine ⟨c, stableCounts hk hr hb.1 (by grind) he tiny l _ hn ?_ ?_⟩
  · unfold wt; grind
  · intro i
    rw [rotated]
    exact h _

theorem equalityOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    {k r : R} (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (l : List V) (t : V → Label) (hn : scale k l.length = 3+r)
    (h : ∀ c, 9 ≤ scale (k^2) (capacity l t c)) :
    ∃ c, let f := wt k l (turn c ∘ t)
         f S = 0 ∧ f A = 3 ∧ f (a 1) = 1 ∧ f (a 2) = 1 ∧ f (a 3) = 1 ∧ f B = r := by
  obtain ⟨c,hc⟩ := stableOfPositive pos (e := 0) (by grind) (by grind) hk hr hp l t hn
    (fun i => by have := h i; grind)
  exact ⟨c,exact_of_near (scale_nn hk _) hc⟩

theorem capacityOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    {k r : R} (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (l : List V) (t : V → Label) (hn : scale k l.length = 3+r) :
    ∃ c, scale (k^2) (capacity l t c) ≤ 9 := by
  apply Classical.byContradiction
  intro bad
  have h (c : Color) : 9 ≤ scale (k^2) (capacity l t c) := by
    have : ¬scale (k^2) (capacity l t c) ≤ 9 := fun e => bad ⟨c,e⟩
    grind
  obtain ⟨c,_,he,_⟩ := equalityOfPositive pos hk hr hp l t hn h
  have hh := primaryBound l (turn c ∘ t)
  rw [rotated,show other c 0 = c by simp [other],Nat.pow_two] at hh
  have hs := scale_mono (show 0 ≤ k^2 by have := mul_nonneg hk hk; grind)
    (Nat.le_trans (Nat.le_add_right _ _) hh)
  rw [scale_mul] at hs
  unfold wt at he
  rw [he] at hs
  exact bad ⟨c,by grind⟩

/-- The additive error is 24n on ordered endpoints, hence 12n on edges.
Here r = 2√2, and k = (3+r)/n. -/
theorem graphOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    {k r : R} (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (G : Graph V) (h : G.Free) (l : List V) (hl : l.Nodup)
    (hn : scale k l.length = 3+r) :
    ∃ c, scale (k^2) (G.ordered l c) ≤ 9 + scale (k^2) (24*l.length) := by
  obtain ⟨t,ht⟩ := G.countReduction h l hl
  obtain ⟨c,hc⟩ := capacityOfPositive pos hk hr hp l t hn
  have hs := scale_mono (show 0 ≤ k^2 by have := mul_nonneg hk hk; grind) (ht c).1
  rw [scale_add] at hs
  exact ⟨c,by grind⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem densityIdentity {r : R} (hr : r^2 = 8) :
    (153-54*r)*(3+r)^2 = 9 := by
  have := congrArg (fun x => x*r) hr
  grind

end RainbowP5
