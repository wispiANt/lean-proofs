module

public import MCycles.Six.CycleWalks
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# A tournament on 6 vertices has at most 5 Hamiltonian cycles

A finite check by the Lean kernel. The 120 cyclic orders are listed by their arcs. The 15 arcs are
decided one after another and the orders with a wrong arc are discarded. The branch stops as soon as
at most five orders remain.
-/

namespace SixGap

/-- The code of the arc `i → j`. -/
def acode (i j : ℕ) : ℕ := 6 * i + j

/-- Decide the listed pairs, keep the compatible orders, and require at most five at the end. -/
def atMostFive : List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], L => L.length.ble 5
  | p :: ps, L => L.length.ble 5 ||
      (atMostFive ps (L.filter fun c => !c.elem (acode p.2 p.1)) &&
        atMostFive ps (L.filter fun c => !c.elem (acode p.1 p.2)))

theorem atMostFive_sound (f : ℕ → Bool) : ∀ (ps : List (ℕ × ℕ)) (L : List (List ℕ)),
    (∀ p ∈ ps, f (acode p.1 p.2) = false ∨ f (acode p.2 p.1) = false) → atMostFive ps L = true →
    (L.filter fun c => c.all f).length ≤ 5 := by
  have drop : ∀ (a : ℕ) (L : List (List ℕ)), f a = false →
      (L.filter fun c => !c.elem a).filter (fun c => c.all f) = L.filter fun c => c.all f := by
    intro a L ha
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    by_cases h : c.all f = true
    · have : a ∉ c := fun m => by have := List.all_eq_true.mp h a m; simp [ha] at this
      simp [h, this]
    · simp [h]
  have short : ∀ L : List (List ℕ), L.length.ble 5 = true →
      (L.filter fun c => c.all f).length ≤ 5 := fun L h =>
    le_trans (List.length_filter_le _ _) (Nat.le_of_ble_eq_true h)
  intro ps
  induction ps with
  | nil => intro L _ h; exact short L h
  | cons p ps ih =>
    intro L hp h
    simp only [atMostFive, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact short L h
    · have hp' := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      rcases hp p List.mem_cons_self with g | g
      · rw [← drop _ L g]; exact ih _ hp' h2
      · rw [← drop _ L g]; exact ih _ hp' h1

def pairs6 : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- The 120 orderings of the vertices `1, ..., 5`. -/
def orders6 : List (List ℕ) := do
  let a ← [1,2,3,4,5]
  let b ← [1,2,3,4,5].filter (fun x => !(x == a))
  let c ← [1,2,3,4,5].filter (fun x => !(x == a) && !(x == b))
  let d ← [1,2,3,4,5].filter (fun x => !(x == a) && !(x == b) && !(x == c))
  let e ← [1,2,3,4,5].filter (fun x => !(x == a) && !(x == b) && !(x == c) && !(x == d))
  [[a, b, c, d, e]]

def arcsOf : List ℕ → List ℕ
  | [a, b, c, d, e] => [acode 0 a, acode a b, acode b c, acode c d, acode d e, acode e 0]
  | _ => []

theorem ham_check : atMostFive pairs6 (orders6.map arcsOf) = true := by decide +kernel

end SixGap
