module

public import RainbowP5.Attainment
public import RainbowP5.FiniteGraph

@[expose] public section
attribute [local instance] RainbowP5.fourNonzero RainbowP5.labelsNonzero
namespace RainbowP5
open Incidence

namespace Incidence
def iterate (c : Color) : Nat → Label → Label
  | 0, x => x
  | n+1, x => iterate c n (turn c x)

theorem cycle : ∀ c x, iterate c 12 x = x := by decide +kernel

theorem inject (c : Color) (x y : Label) (h : turn c x = turn c y) : x = y := by
  calc
    x = iterate c 11 (turn c x) := (cycle c x).symm
    _ = iterate c 11 (turn c y) := by rw [h]
    _ = y := cycle c y

theorem surject (c : Color) (y : Label) : ∃ x, turn c x = y := by
  have commute (n : Nat) (z : Label) : turn c (iterate c n z) = iterate c (n+1) z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => exact ih (turn c z)
  exact ⟨iterate c 11 y,(commute 11 y).trans (cycle c y)⟩

theorem identities : ∀ x : Label,
    S x + a 1 x + a 2 x + a 3 x + B x = 1 ∧
    a 1 x + a 2 x + a 3 x ≤ A x ∧ A x ≤ a 1 x + a 2 x + a 3 x + S x ∧
    (x ≠ 2 → x ≠ 7 → x ≠ 23 → x ≠ 52 → S x = 1) := by decide +kernel
end Incidence

open Lean.Grind Std OrderedRing
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Figure 9 as a vector in the pilot's survivor order. -/
def shape (r : R) (x : Label) : R :=
  if x = 2 then 1 else if x = 7 then 1 else if x = 23 then 1 else if x = 52 then r else 0

def point (x y : Label) : Nat := if y = x then 1 else 0

namespace Measure
variable (μ : Measure R)

theorem fromVector (w : Label → R) (hw : ∀ i, 0 ≤ w i) (x : Label) :
    (ofWeights w hw).mass (point x) = w x := by
  have aux (l : List Label) (hl : l.Nodup) :
      integrate w l (fun y => (point x y : R)) = if x ∈ l then w x else 0 := by
    induction l with
    | nil => simp [integrate]
    | cons y l ih =>
      obtain ⟨hy,hn⟩ := List.nodup_cons.mp hl
      rw [integrate,ih hn]
      by_cases e : y = x
      · subst y; simp [point,hy,Semiring.natCast_one,Semiring.mul_one,Semiring.add_zero]
      · simp [point,e,Ne.symm e,Semiring.natCast_zero,Semiring.mul_zero]; grind
  exact (aux _ (distinctVertices 64)).trans (if_pos (allVertices x))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pushPoint (c : Color) (x : Label) :
    (μ.push (turn c)).mass (point (turn c x)) = μ.mass (point x) := by
  change μ.I (fun y => (point (turn c x) (turn c y) : R)) = μ.I (fun y => (point x y : R))
  congr 1
  funext y
  have e : turn c y = turn c x ↔ y = x :=
    ⟨inject c y x,fun h => congrArg _ h⟩
  simp [point,e]

theorem points {r : R} (hn : μ.total = 3+r) :
    μ.optimal r ↔ ∀ x, μ.mass (point x) = shape r x := by
  constructor
  · rintro ⟨hs,_,h1,h2,h3,hb⟩ x
    unfold shape
    split
    · subst x; exact h1
    split
    · subst x; exact h2
    split
    · subst x; exact h3
    split
    · subst x; exact hb
    have sx : S x = 1 := (identities x).2.2.2 (by assumption) (by assumption)
      (by assumption) (by assumption)
    have hh : μ.mass (point x) ≤ μ.mass S := by
      apply μ.massMono
      intro y
      unfold point
      split
      · subst y; rw [sx]; exact Nat.le_refl _
      · exact Nat.zero_le _
    have := μ.massNN (point x)
    grind -ext
  · intro h
    have h1 : μ.mass (a 1) = 1 := (h 2).trans (by simp [shape])
    have h2 : μ.mass (a 2) = 1 := (h 7).trans (by simp [shape])
    have h3 : μ.mass (a 3) = 1 := (h 23).trans (by simp [shape])
    have hb : μ.mass B = r := (h 52).trans (by simp [shape])
    have eq := congrArg μ.mass (funext fun x => (identities x).1)
    have lo := μ.massMono fun x => (identities x).2.1
    have hi := μ.massMono fun x => (identities x).2.2.1
    have unit : μ.mass (fun _ => 1) = μ.total := by simp only [mass,total,Semiring.natCast_one]
    simp only [massAdd,unit,h1,h2,h3,hb,hn] at eq lo hi
    exact ⟨by grind -ext,by grind -ext,h1,h2,h3,hb⟩

theorem vectorOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (w : Label → R) (hw : ∀ i, 0 ≤ w i) (r : R) (hr : r^2 = 8) (hp : 0 ≤ r)
    (hn : (ofWeights w hw).total = 3+r) :
    (∀ c, 9 ≤ (ofWeights w hw).form c) ↔ ∃ c, ∀ x, w x = shape r (turn c x) := by
  rw [(ofWeights w hw).equalityOfPositive pos hr hp hn]
  apply exists_congr
  intro c
  rw [points ((ofWeights w hw).push (turn c)) (r := r) hn]
  constructor
  · intro h x
    rw [← fromVector w hw x,← pushPoint _ c,h]
  · intro h y
    obtain ⟨x,rfl⟩ := surject c y
    rw [pushPoint,fromVector,h]

end Measure
end RainbowP5
