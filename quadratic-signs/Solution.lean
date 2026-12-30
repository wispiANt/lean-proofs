module
public import SignBounds

public section
namespace QuadraticSigns
variable {n : ℕ}

theorem strictSigns (B : Mat n) (hs : (∀ i j, B i j = B j i)) (hn : ∃ x, centered B x ≠ 0) :
    1/8 ≤ prob (fun x => centered B x > 0) ∧
    1/8 ≤ prob (fun x => centered B x < 0) :=
  strictSignsCore B hs hn

theorem equalitySigns (B : Mat n) (hs : (∀ i j, B i j = B j i)) (hn : ∃ x, centered B x ≠ 0) :
    (prob (fun x => centered B x > 0) = 1/8 ↔ extremal (centered B)) ∧
    (prob (fun x => centered B x < 0) = 1/8 ↔ extremal (fun x => -centered B x)) :=
  equalitySignsCore B hs hn

theorem sharp :
    ∃ B : Mat 4, (∀ i j, B i j = B j i) ∧ (∃ x, centered B x ≠ 0) ∧
      prob (fun x => centered B x > 0) = 1/8 ∧
      prob (fun x => centered (-B) x < 0) = 1/8 :=
  sharpCore

theorem closedSigns (B : Mat n) (hs : (∀ i j, B i j = B j i)) :
    2/15 < prob (fun x => form B x ≤ B.trace) ∧
    2/15 < prob (fun x => form B x ≥ B.trace) :=
  closedSignsCore B hs
end QuadraticSigns
