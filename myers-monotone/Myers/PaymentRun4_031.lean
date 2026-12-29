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

-- Estimated work 360
theorem pay4_0186 : Group ([[7,6,3,2,11,1,0,10,9,8,4,5],
    [8,6,3,2,12,1,0,11,10,9,4,5,7],
    [7,6,3,2,12,1,0,11,10,9,4,5,8],
    [7,6,3,2,12,1,0,11,10,8,4,9,5],
    [7,6,3,2,11,1,10,0,9,8,4,5],
    [8,6,3,2,12,1,11,0,10,9,4,5,7],
    [7,6,3,2,12,1,11,0,10,9,4,5,8],
    [7,5,2,1,11,0,10,9,8,3,4,6],
    [6,5,2,1,11,0,10,9,8,3,4,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 256
theorem pay4_0187 : Group ([[4,3,2,1,9,0,8,7,5,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 362
theorem pay4_0188 : Group ([[5,4,2,1,10,0,9,8,6,7,3]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 45
theorem pay4_0189 : Group ([[5,4,2,1,9,0,8,7,3,6]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,4,2,1,10,0,9,8,3,7,5],
    [5,4,2,1,10,0,9,8,3,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 394
theorem pay4_0190 : Group ([[6,4,2,1,10,0,9,8,3,7,5],
    [5,4,2,1,10,0,9,8,3,7,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 60
theorem pay4_0191 : Group ([[5,3,2,1,9,0,8,7,6,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[5,3,2,1,9,0,8,7,6,4],
    [6,4,3,1,10,0,9,8,7,2,5],
    [6,4,2,1,10,0,9,8,7,3,5],
    [6,3,2,1,10,0,9,8,7,4,5],
    [5,3,2,1,10,0,9,8,7,4,6],
    [5,3,2,1,10,0,9,8,6,7,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
