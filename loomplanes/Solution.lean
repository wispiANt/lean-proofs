module
public import Loom.Shared
public import Loom.Two
public import Loom.Extend
public import Loom.Six

public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {r m : ℕ}

theorem classification [Fintype V] (hr : 2 ≤ r) (hm : r+2 ≤ m)
    (H : Fin m → Family V) (hs : System r H) (h : ∀ i, Lower (H i) (threshold r)) :
    ∃ L, Plane r L ∧ ∀ i, H i = L := by
  apply extend_classification hr hm H hs h
  intro A sys low
  obtain ⟨B,w,d,inc⟩ := normalise hr sys low
  have pl (i) : Plane r (B i) := by
    rcases hr.eq_or_lt with eq|lt
    · subst r
      exact d.two rfl i
    exact d.planes lt rfl i
  let a : Fin (r+2) := ⟨0,by omega⟩
  refine ⟨B a,pl a,(pl a).recover hr (by omega) sys ?_⟩
  intro i e he
  by_cases hi : a = i
  · subst i
    exact inc a he
  exact inc i ((pl i).blocker hr e (d.hs.1 a e he) (d.hs.2 a i hi e he))

theorem bound [Fintype V] (hr : 2 ≤ r) (hm : r+2 ≤ m)
    (H : Fin m → Family V) (hs : System r H) :
    ∃ i, ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ e ∈ H i, 1 ≤ ∑ v ∈ e, y v) ∧
      ∑ v, y v ≤ threshold r :=
  bound_of_classification hr (by omega) (classification hr hm H hs)

theorem conjecture34 (hr : 2 ≤ r) (hm : r+2 ≤ m) :
    sSup (values r m) ≤ threshold r ∧ (sSup (values r m) = threshold r ↔ HasPlane r) :=
  conjecture_of_classification hr hm (fun _ H hs h => classification hr hm H hs h)
end Loom
