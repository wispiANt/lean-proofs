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

-- Estimated work 160
theorem pay4_0270 : Group ([[6,4,3,2,11,10,1,0,9,8,7,5],
    [7,5,3,2,12,11,1,0,10,9,8,4,6],
    [7,4,3,2,12,11,1,0,10,9,8,5,6],
    [6,4,3,2,12,11,1,0,10,9,8,5,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 350
theorem pay4_0271 : Group ([[4,3,2,1,10,9,0,8,7,6,5]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[5,4,3,2,11,10,1,0,9,8,7,6],
    [6,5,3,2,12,11,1,0,10,9,8,4,7],
    [6,4,3,2,12,11,1,0,10,9,8,7,5],
    [5,4,3,2,12,11,1,0,10,9,8,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 160
theorem pay4_0272 : Group ([[5,4,3,2,11,10,1,0,9,8,7,6],
    [6,5,3,2,12,11,1,0,10,9,8,4,7],
    [6,4,3,2,12,11,1,0,10,9,8,7,5],
    [5,4,3,2,12,11,1,0,10,9,8,7,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 148
theorem pay4_0273 : Group ([[4,3,2,1,10,9,0,8,6,7,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 73
theorem pay4_0274 : Group ([[3,2,1,0,8,7,5,6,4]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 254
theorem pay4_0275 : Group ([[3,2,1,6,0,5,4]] : List (List ℕ)) (run 4 8 3 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
