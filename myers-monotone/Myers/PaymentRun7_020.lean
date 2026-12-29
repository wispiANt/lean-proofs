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

-- Estimated work 56
theorem pay7_0120 : Group ([[6,4,3,2,1,11,0,10,9,8,7,5]] : List (List ℕ)) (Word.level 7 5 (Word.maxSize 7 6) 3 (Word.listed [[6,4,3,2,1,11,0,10,9,8,7,5],
    [7,5,3,2,1,12,0,11,10,9,8,4,6],
    [7,4,3,2,1,12,0,11,10,9,8,5,6],
    [6,4,3,2,1,12,0,11,10,9,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 375
theorem pay7_0121 : Group ([[6,4,3,2,1,11,0,10,9,8,7,5]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 147
theorem pay7_0122 : Group ([[7,5,3,2,1,12,0,11,10,9,8,4,6]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 207
theorem pay7_0123 : Group ([[7,4,3,2,1,12,0,11,10,9,8,5,6]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 244
theorem pay7_0124 : Group ([[6,4,3,2,1,12,0,11,10,9,8,5,7]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 56
theorem pay7_0125 : Group ([[5,4,3,2,1,11,0,10,9,8,7,6]] : List (List ℕ)) (Word.level 7 5 (Word.maxSize 7 6) 3 (Word.listed [[5,4,3,2,1,11,0,10,9,8,7,6],
    [6,5,3,2,1,12,0,11,10,9,8,4,7],
    [6,4,3,2,1,12,0,11,10,9,8,7,5],
    [5,4,3,2,1,12,0,11,10,9,8,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
