module
public import FourHoles.Sharp.Transfer
public import FourHoles.Sharp.FirstExclude
public import FourHoles.Sharp.SameExclude
public import FourHoles.Sharp.DiffExclude
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
open Window
variable {n m : Nat} (d : Drawing n) (e : Drawing m)

theorem notFirst (lo : Bottom d) (hi : Side d .first) (sz : 9 ≤ n) : False := by
  have w : Window n 0 9 := ⟨by decide,by omega⟩
  exact Corner.First.exclude _ (bottomView d w lo) (sideView d .first w (.inl ⟨rfl,rfl⟩) hi)

def CornerExclusion := ∀ p : Drawing 22, Bottom p → Side p .corner → False

theorem notLast (cert : CornerExclusion) (lo : Bottom e) (hi : Side e .corner) (sz : 22 ≤ m) : False := by
  have w : Window m (m-22) 22 := ⟨by decide,by omega⟩
  exact cert _ (bottomView e w lo) (sideView e .corner w (.inr ⟨rfl,by omega⟩) hi)

theorem twoSidedBound (p : Drawing 10) (lo : Bottom p)
    (hi : Top p .same ∨ Top p .different) : False :=
  hi.elim (Corner.Same.exclude p lo) (Corner.Diff.exclude p lo)
end FourHoles.CornerGeometry
