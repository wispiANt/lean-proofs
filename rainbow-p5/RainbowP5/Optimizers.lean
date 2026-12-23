module

public import RainbowP5.Upper
public import RainbowP5.Core
public import RainbowP5.Weighted

@[expose] public section
attribute [local instance] RainbowP5.fourNonzero RainbowP5.labelsNonzero
namespace RainbowP5.Measure
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable (μ : Measure R)

def optimal (r : R) : Prop := μ.mass S = 0 ∧ μ.mass A = 3 ∧
  μ.mass (a 1) = 1 ∧ μ.mass (a 2) = 1 ∧ μ.mass (a 3) = 1 ∧ μ.mass B = r

theorem stableOfPositive {r e : R} (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (hr : r^2 = 8) (hp : 0 ≤ r) (he : 0 ≤ e) (tiny : 1000000*e ≤ 1)
    (hn : μ.total = 3+r) (h : ∀ c, 9 ≤ μ.form c + e) :
    ∃ c, Near r e (μ.push (turn c)).mass := by
  have bound := sqrtBounds hr hp
  obtain ⟨c,hc⟩ := μ.concentrate pos hr hp bound.2 tiny hn h
  let ν := μ.push (turn c)
  have all (i : Color) : 9 ≤ ν.form i + e := by
    unfold ν
    rw [rotatedForm]
    exact h _
  refine ⟨c,near_of_bounds hr bound.1 (by grind -ext) he tiny ν.mass ν.massNN
    ν.massAdd (fun h => ν.massMono h) ?_ hc ?_ ?_⟩
  · simp only [mass,Semiring.natCast_one]
    exact hn
  · have := ν.mainBound
    have := all 0
    grind -ext
  · intro i hi
    have := ν.otherBound i hi
    have := all i
    grind -ext

theorem optimal_forms {r : R} (hr : r^2 = 8) (h : μ.optimal r) :
    ∀ i, 9 ≤ μ.form i := by
  obtain ⟨hs,ha,h1,h2,h3,hb⟩ := h
  intro i
  by_cases hi : i = 0
  · subst i
    have le := μ.doubleMono primaryCore
    rw [product,doubleAdd,doubleAdd,ha] at le
    have ez : μ.double (fun x _ => S x) = 0 := by
      have he : (fun x y => S x) = (fun x (_ : Label) => S x * 1) := by simp
      rw [he,product,hs]; grind
    rw [ez,doubleFlip μ (fun x _ => S x),ez] at le
    unfold form
    grind -ext
  · have le := μ.doubleMono (otherCore i hi)
    rw [doubleAdd,product,product,hb] at le
    have cases4 : ∀ j : Color, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have hai : μ.mass (a i) = 1 := by
      rcases cases4 i hi with rfl|rfl|rfl <;> assumption
    rw [hai] at le
    unfold form
    grind -ext

theorem equalityOfPositive {r : R} (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (hr : r^2 = 8) (hp : 0 ≤ r) (hn : μ.total = 3+r) :
    (∀ c, 9 ≤ μ.form c) ↔ ∃ c, (μ.push (turn c)).optimal r := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := μ.stableOfPositive pos hr hp (e := 0) (by grind) (by grind) hn
      (fun i => by have := h i; grind)
    exact ⟨c,exact_of_near ((μ.push (turn c)).massNN S) hc⟩
  · rintro ⟨c,hc⟩ j
    obtain ⟨i,rfl⟩ := onto c j
    rw [← rotatedForm]
    exact (μ.push (turn c)).optimal_forms hr hc i

theorem upperOfPositive {r : R} (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (hr : r^2 = 8) (hp : 0 ≤ r) (hn : μ.total = 3+r) : ∃ c, μ.form c ≤ 9 := by
  apply Classical.byContradiction
  intro bad
  have h (c : Color) : 9 ≤ μ.form c := by
    have : ¬μ.form c ≤ 9 := fun le => bad ⟨c,le⟩
    grind
  obtain ⟨c,hc⟩ := (μ.equalityOfPositive pos hr hp hn).mp h
  let ν := μ.push (turn c)
  have hh := ν.mainBound
  have ha : ν.mass A = 3 := hc.2.1
  rw [ha] at hh
  have nz (i : Color) := mul_nonneg (ν.massNN (a i)) (ν.massNN (v i))
  have := nz 1
  have := nz 2
  have := nz 3
  have le : ν.form 0 ≤ 9 := by grind -ext
  unfold ν at le
  rw [rotatedForm] at le
  exact bad ⟨_,le⟩

end RainbowP5.Measure
