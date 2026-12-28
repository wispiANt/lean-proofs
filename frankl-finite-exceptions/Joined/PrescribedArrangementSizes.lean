module

public import Joined.PrescribedArrangement

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

open Classical in
def PrescribedArrangementOnSizes (m n : ℕ)
    (h k l u v : ℕ) (p : RowPair m n → ℝ) (R C : ℝ) : Prop :=
    k ≤ u → l ≤ v → h*u ≤ m → h*v ≤ n → 0 < h → PrescribedPool m n k l u v R C p →
    let S := productSlice m n k l
    let Λ := Fin h → (RowPair m n × RowPair m n)
    ∃ T : Finset Λ, ∃ w : Λ → ℝ,
      IsFiniteLaw T w ∧
      (∀ X ∈ T, ∀ i, (X i).1 ∈ S ∧ (X i).2 ∈ S ∧ 0 < p (X i).1) ∧
      (∀ X ∈ T, ∀ i j, i ≠ j → PartDisjoint (X i).2 (X j).2) ∧
      (∑ X ∈ T, w X * (∑ i : Fin h,
        ((((X i).1.1 \ (X i).2.1).card : ℝ) +
          (((X i).1.2 \ (X i).2.2).card : ℝ)))) ≤
        (h : ℝ) * (C * (1 + cost S p / Real.log R)) ∧
      let P := productSlice m n (h*k) (h*l)
      let union (X : Λ) := pairTargetUnion (fun i => (X i).2)
      let law (Y : RowPair m n) := ∑ X ∈ T.filter (fun X => union X = Y), w X
      (∀ X ∈ T, union X ∈ P) ∧ IsFiniteLaw P law ∧ cost P law ≤ (h : ℝ) * (5 * cost S p)

/-- Size-only form of the prescribed disjoint arrangement. This applies
after deleting the protected outside label. -/
theorem prescribed_arrangement_on_sizes (m n h k l u v : ℕ) :
    ∀ (p : RowPair m n → ℝ) (R C : ℝ), PrescribedArrangementOnSizes m n h k l u v p R C := by
  let a : Parameters := ⟨0,0,m+n,0⟩
  let b : Split a := ⟨m,0⟩
  have hN : b.N = n := by change (m+n)-m = n; omega
  have hm : b.m ≤ a.n := by change m ≤ m+n; omega
  have H : ∀ (p : RowPair m b.N → ℝ) (R C : ℝ),
      PrescribedArrangementOnSizes m b.N h k l u v p R C := by
    intro p R C hk hl hU hV hh hP
    exact prescribed_disjoint_arrangement b hm h k l u v hk hl hU hV hh p R C hP
  exact hN ▸ H

end WindowRanks
