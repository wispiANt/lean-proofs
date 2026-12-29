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

-- Estimated work 231
theorem pay4_0072 : Group ([[6,5,2,1,10,9,0,8,7,3,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 110
theorem pay4_0073 : Group ([[4,3,2,1,0,8,7,6,5]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,5,3,2,1,0,10,9,8,7,4],
    [6,5,3,2,1,10,0,9,8,7,4],
    [6,5,3,1,0,10,9,8,7,2,4],
    [5,4,2,1,0,9,8,7,6,3],
    [6,5,2,1,0,10,9,8,7,3,4],
    [4,3,2,1,0,9,8,7,5,6],
    [5,4,2,1,0,10,9,8,6,7,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 163
theorem pay4_0074 : Group ([[6,5,3,2,1,0,10,9,8,7,4]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[8,7,4,3,2,1,0,12,11,10,9,6,5],
    [8,7,4,3,2,1,0,12,11,10,9,5,6],
    [8,7,4,3,2,1,12,0,11,10,9,6,5],
    [8,7,4,3,2,1,12,0,11,10,9,5,6],
    [7,6,3,2,1,0,11,10,9,8,5,4],
    [8,7,3,2,1,0,12,11,10,9,5,4,6],
    [7,6,3,2,1,0,11,10,9,8,4,5],
    [6,5,3,2,1,0,11,10,9,7,4,8],
    [7,6,3,2,1,0,12,11,10,8,4,9,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 360
theorem pay4_0075 : Group ([[8,7,4,3,2,1,0,12,11,10,9,6,5],
    [8,7,4,3,2,1,0,12,11,10,9,5,6],
    [8,7,4,3,2,1,12,0,11,10,9,6,5],
    [8,7,4,3,2,1,12,0,11,10,9,5,6],
    [7,6,3,2,1,0,11,10,9,8,5,4],
    [8,7,3,2,1,0,12,11,10,9,5,4,6],
    [7,6,3,2,1,0,11,10,9,8,4,5],
    [6,5,3,2,1,0,11,10,9,7,4,8],
    [7,6,3,2,1,0,12,11,10,8,4,9,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 283
theorem pay4_0076 : Group ([[6,5,3,2,1,10,0,9,8,7,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 181
theorem pay4_0077 : Group ([[6,5,3,1,0,10,9,8,7,2,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
