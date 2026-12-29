module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 291
theorem pay7_0132 : Group ([[5,4,2,1,0,10,9,8,7,3,6],
    [5,3,2,1,0,10,9,8,7,6,4]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 169
theorem pay7_0133 : Group ([[4,3,2,1,0,10,9,8,7,6,5]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 54
theorem pay7_0134 : Group ([[4,3,2,1,8,0,7,6,5]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 42
theorem pay7_0135 : Group ([[5,3,2,1,9,0,8,7,6,4]] : List (List ℕ)) (Word.level 7 4 (Word.maxSize 7 5) 3 (Word.listed [[5,3,2,1,9,0,8,7,6,4],
    [6,4,2,1,10,0,9,8,7,3,5],
    [6,3,2,1,10,0,9,8,7,4,5],
    [5,3,2,1,10,0,9,8,7,4,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 310
theorem pay7_0136 : Group ([[5,3,2,1,9,0,8,7,6,4]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 128
theorem pay7_0137 : Group ([[6,4,2,1,10,0,9,8,7,3,5]] : List (List ℕ)) (run 7 3 5 4) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
