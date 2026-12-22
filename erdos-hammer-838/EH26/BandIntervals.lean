module

public import EH26.BandTrack

/-! Longest weighted predecessor chains give the two interval
systems. Rational endpoints use the [left,right) convention. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Erdos838.Core

structure Intervals (xs : List Point) (r : Point → Point → Prop) (w : Point → Rat) where
  start : Point → Rat
  pos : ∀ x ∈ xs, 0 < w x
  lower : ∀ x ∈ xs, 0 ≤ start x
  upper : ∀ x ∈ xs, start x + w x ≤ 1
  apart : ∀ x ∈ xs, ∀ y ∈ xs, r x y → start x + w x ≤ start y
  canonical : ∀ x ∈ xs, ∀ y ∈ xs, (∀ z, r z x ↔ r z y) → start x = start y

namespace Intervals
variable {xs : List Point} {r : Point → Point → Prop} {w : Point → Rat}
variable (I : Intervals xs r w) {a b : Point}

def sees (x : Point) (u : Rat) := decide (I.start x ≤ u ∧ u < I.start x + w x)

theorem exclude (ha : a ∈ xs) (hb : b ∈ xs) (h : r a b) (u : Rat) :
    I.sees a u → I.sees b u → False := by
  have := I.apart a ha b hb h
  simp only [sees,decide_eq_true_eq]
  grind

end Intervals
end EH26.Band
