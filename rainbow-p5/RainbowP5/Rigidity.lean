module

public import RainbowP5.Local
public import RainbowP5.Incidence

@[expose] public section
namespace RainbowP5.Incidence
open Lean.Grind Std OrderedRing
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Near (r e : R) (F : (Label → Nat) → R) : Prop :=
  F S ≤ 2800*e ∧ F A ≤ 3+2700*e ∧ 3 ≤ F A+e ∧
  F B ≤ r+e ∧ r ≤ F B+5500*e ∧
  ∀ i : Color, i ≠ 0 → 1 ≤ F (a i)+3700*e ∧ F (a i) ≤ 1+7300*e

set_option maxHeartbeats 5000000
theorem near_of_bounds {r e : R} (hr : r^2 = 8) (hr' : 2825 ≤ 1000*r) (hr3 : r ≤ 3)
    (he : 0 ≤ e) (tiny : 1000000*e ≤ 1)
    (F : (Label → Nat) → R) (nn : ∀ f, 0 ≤ F f)
    (add : ∀ f g, F (fun x => f x + g x) = F f + F g)
    (mono : ∀ {f g}, (∀ x, f x ≤ g x) → F f ≤ F g)
    (hn : F (fun _ => 1) = 3+r)
    (small : 10 * F S ≤ 3)
    (main : 9+2*(F (a 1)*F (v 1) + F (a 2)*F (v 2) +
      F (a 3)*F (v 3)) ≤ F A ^ 2 + e)
    (sc : ∀ i : Color, i ≠ 0 → 9 + 2 * F B * F (m i) + 2 * F (a i) * F (u i) ≤
      F outside ^ 2 + F (z i) ^ 2 + F S ^ 2 + e) : Near r e F := by
  have total : F A + F outside = 3+r := by
    rw [← add, show (fun x => A x + outside x) = (fun _ => 1) from
      funext fun x => (unary x).1,hn]
  have split : F outside = F B + F w := by
    rw [← add, show outside = (fun x => B x + w x) from
      funext fun x => (unary x).2.1]
  have off := congrArg F (funext fun x => (unary x).2.2.1)
  have miss := mono fun x => (unary x).2.2.2.1
  have su := mono fun x => (unary x).2.2.2.2.1
  simp only [add] at off miss su
  have zi (i : Color) (hi : i ≠ 0) :
      F (a i) ≤ F (z i) ∧ F (z i) ≤ F (a i) + F S := by
    rw [← add]
    exact ⟨mono fun x => ((unary x).2.2.2.2.2 i hi).1,
      mono fun x => ((unary x).2.2.2.2.2 i hi).2⟩
  clear add mono
  have lower : 3 ≤ F A + e := by
    have nz (i : Color) := mul_nonneg (nn (a i)) (nn (v i))
    have := nz 1
    have := nz 2
    have := nz 3
    have := nn A
    by_cases h : F A + e < 3
    · have := mul_pos (show 0 < 3-F A by grind -ext) (show 0 < 2+F A by grind -ext)
      grind -ext
    grind -ext
  have := nn A
  have := nn outside
  obtain ⟨d, hd, hdr, hd₁, hd₂⟩ : ∃ d : R, 0 ≤ d ∧ d ≤ r ∧
      F A ≤ 3+d ∧ 3+d ≤ F A+e := by
    by_cases h : F A ≤ 3
    · exact ⟨0,by grind -ext⟩
    · exact ⟨F A-3,by grind -ext⟩
  have first : F A ^ 2 ≤ (3+d)^2 := by
    have := mul_nonneg (show 0 ≤ 3+d-F A by grind -ext) (show 0 ≤ 3+d+F A by grind -ext)
    grind -ext
  have second : F outside ^ 2 ≤ (r-d)^2 + 7*e := by
    have := mul_nonneg (show 0 ≤ r-d+e-F outside by grind -ext)
      (show 0 ≤ r-d+e+F outside by grind -ext)
    have := mul_nonneg he (show 0 ≤ 7-2*(r-d)-e by grind -ext)
    grind -ext
  have aux (i : Color) (hi : i ≠ 0) :
      9 + 2 * F B * F (m i) + 2 * F (a i) * F (u i) ≤
        (r-d)^2 + F (z i)^2 + (F S^2+8*e) := by
    have := sc i hi
    grind -ext
  have res := localStability r d (F B) (F S) (F w) e (F S^2+8*e) he rfl tiny
    (F (a 1)) (F (a 2)) (F (a 3)) (F (z 1)) (F (z 2)) (F (z 3))
    (F (m 1)) (F (m 2)) (F (m 3)) (F (u 1)) (F (u 2)) (F (u 3))
    (F (v 1)) (F (v 2)) (F (v 3))
    hr hr' hd hdr (nn _) (nn _) (by grind -ext) (nn _) (nn _) (nn _) (nn _) (nn _) (nn _) miss
    (nn _) (nn _) (nn _) (nn _) (nn _) (nn _) off small
    (zi 1 (by decide)) (zi 2 (by decide)) (zi 3 (by decide)) (by grind -ext)
    (by grind -ext) (aux 1 (by decide)) (aux 2 (by decide)) (aux 3 (by decide))
  have := nn w
  have := nn (u 1)
  have := nn (u 2)
  have := nn (u 3)
  have := nn (v 1)
  have := nn (v 2)
  have := nn (v 3)
  have := mul_nonneg (nn S) (show 0 ≤ 3-10*F S by grind -ext)
  have z1 := zi 1 (by decide)
  have z2 := zi 2 (by decide)
  have z3 := zi 3 (by decide)
  refine ⟨res.1,by grind -ext,lower,by grind -ext,by grind -ext,?_⟩
  intro i hi
  have cases4 : ∀ j : Color, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases4 i hi with rfl|rfl|rfl <;> grind -ext

end RainbowP5.Incidence
