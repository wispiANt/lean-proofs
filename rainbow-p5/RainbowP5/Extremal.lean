module

public import RainbowP5.Stability
public import RainbowP5.Optimizers

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type}

theorem normalizer (r : R) (hp : 0 ≤ r) (n : Nat) (hn : 0 < n) :
    ∃ k : R, 0 < k ∧ scale k n = 3+r := by
  have he := Measure.castMono (R := R) (show 1 ≤ n by omega)
  have hh : 0 < (n : R) := by grind
  have hi := Field.IsOrdered.inv_pos_iff.mpr hh
  refine ⟨(3+r)*(n:R)⁻¹,mul_pos (by grind) hi,?_⟩
  rw [scale,Semiring.mul_assoc,Field.inv_mul_cancel (show (n:R) ≠ 0 by grind),Semiring.mul_one]

theorem cancelSquare {k x y : R} (hk : 0 < k) (h : k^2*x ≤ k^2*y) : x ≤ y := by
  by_cases bad : y < x
  · have := mul_pos (mul_pos hk hk) (show 0 < x-y by grind)
    grind
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem scaledDensity {r k : R} {n : Nat} (hr : r^2 = 8) (hn : scale k n = 3+r) :
    k^2*((153-54*r)*(n:R)^2) = 9 := by
  rw [show k^2*((153-54*r)*(n:R)^2) = (153-54*r)*(scale k n)^2 by unfold scale; grind,
      hn,densityIdentity hr]

theorem upper_of_positive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (r : R) (hr : r^2 = 8) (hp : 0 ≤ r)
    (G : Graph V) (free : G.Free) (l : List V) (hl : l.Nodup) :
    ∃ c, (G.ordered l c : R) ≤ (153-54*r)*(l.length:R)^2 + 24*l.length := by
  by_cases h : l = []
  · subst l
    exact ⟨0,by simp only [Graph.ordered,square,tally_nil,List.length_nil]; grind⟩
  obtain ⟨k,hk,hn⟩ := normalizer r hp l.length (by cases l <;> simp_all)
  obtain ⟨c,hc⟩ := graphOfPositive pos (by grind) hr hp G free l hl hn
  refine ⟨c,cancelSquare hk ?_⟩
  rw [Semiring.left_distrib,scaledDensity hr hn]
  rw [scaledConst] at hc
  unfold scale at hc
  grind

theorem lower (r : R) (hr : r^2 = 8) (hp : 0 ≤ r)
    (l : List V) (hl : l.Nodup) :
    ∃ G : Graph V, G.Free ∧ ∀ c,
      (153-54*r)*(l.length:R)^2 ≤ (G.ordered l c : R) + 24*l.length := by
  by_cases h : l = []
  · subst l
    refine ⟨figure (fun _ => 0),figureFree _,fun c => ?_⟩
    simp only [Graph.ordered,square,tally_nil,List.length_nil]; grind
  obtain ⟨k,hk,hn⟩ := normalizer r hp l.length (by cases l <;> simp_all)
  obtain ⟨G,free,hG⟩ := construction (by grind) hr hp l hl hn
  refine ⟨G,free,fun c => cancelSquare hk ?_⟩
  rw [scaledDensity hr hn,Semiring.left_distrib]
  have hc := hG c
  have hh : k ≤ k^2*(l.length:R) := by
    have e : k^2*(l.length:R) = k*(3+r) := by rw [← hn]; unfold scale; grind
    have := mul_pos hk (show 0 < 2+r by grind)
    grind
  unfold scale at hc
  grind

end RainbowP5
