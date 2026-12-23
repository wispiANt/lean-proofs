module
public import FourHoles.Sharp.Profile
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n i k : Nat} (d : Drawing n)

/-- The lower chord is below all gap sites. Each pair of gap sites
    has both endpoints strictly below its line. -/
structure HighGap (i k : Nat) : Prop where
  chord : ∀ j, i < j → j < k → ¬d.up i j k
  left : ∀ a b, i < a → a < b → b < k → ¬d.up i a b
  right : ∀ a b, i < a → a < b → b < k → ¬d.up a b k

theorem nextClear (i : Nat) : ¬hidden d i (i+1) := by
  rintro ⟨j,a,b,_⟩
  omega

theorem oneGap (lo : Bottom d) (h : HighGap d i k) (kn : k < n) : k ≤ i+2 := by
  by_contra larger
  have left : ∀ a, i < a → a < k → ¬hidden d i a := by
    rintro a _ ak ⟨j,ij,ja,u⟩
    exact h.left _ _ ij ja ak u
  have right : ∀ a, i < a → a < k → ¬hidden d a k := by
    rintro a ia _ ⟨j,aj,jk,u⟩
    exact h.right _ _ ia aj jk u
  have chord : ¬hidden d i k := by
    rintro ⟨j,ij,jk,u⟩
    exact h.chord j ij jk u
  by_cases ri : d.red i
  · have bk : ¬d.red k := fun rk => chord (lo.pair i k (by omega) kn ri rk)
    have gap : ∀ a, i < a → a < k → ¬d.red a := fun a ia ak ra =>
      left _ ia ak (lo.pair _ _ ia (ak.trans kn) ri ra)
    have cap := lo.cap (i+1) (i+2) k (by omega) (by omega) kn
      (gap _ (by omega) (by omega)) (gap _ (by omega) (by omega)) bk
      (h.right _ _ (by omega) (by omega) (by omega))
    exact cap.elim (nextClear d _) (right _ (by omega) (by omega))
  by_cases rk : d.red k
  · have gap : ∀ a, i < a → a < k → ¬d.red a := fun a ia ak ra =>
      right _ ia ak (lo.pair _ _ ak kn ra rk)
    have cap := lo.cap i (i+1) (i+2) (by omega) (by omega) (by omega) ri
      (gap _ (by omega) (by omega)) (gap _ (by omega) (by omega))
      (h.left _ _ (by omega) (by omega) (by omega))
    exact cap.elim (nextClear d _) (nextClear d _)
  have gap : ∀ a, i < a → a < k → d.red a := by
    intro a ia ak
    by_contra blue
    exact (lo.cap i a k ia ak kn ri blue rk (h.chord _ ia ak)).elim (left _ ia ak) (right _ ia ak)
  exact nextClear d (i+1) (lo.pair _ _ (by omega) (by omega) (gap _ (by omega) (by omega))
    (gap _ (by omega) (by omega)))
end FourHoles.CornerGeometry
