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

-- Estimated work 277
theorem pay4_0078 : Group ([[5,4,2,1,0,9,8,7,6,3]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 403
theorem pay4_0079 : Group ([[6,5,2,1,0,10,9,8,7,3,4]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[7,6,3,2,1,11,10,0,9,8,4,5],
    [8,6,3,2,1,12,11,0,10,9,4,5,7],
    [7,6,3,2,1,12,11,0,10,9,4,5,8],
    [7,6,3,2,1,12,11,0,10,8,4,9,5],
    [7,5,2,1,0,11,10,9,8,3,4,6],
    [6,5,2,1,0,11,10,9,8,3,4,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0080 : Group ([[7,6,3,2,1,11,10,0,9,8,4,5],
    [8,6,3,2,1,12,11,0,10,9,4,5,7],
    [7,6,3,2,1,12,11,0,10,9,4,5,8],
    [7,6,3,2,1,12,11,0,10,8,4,9,5],
    [7,5,2,1,0,11,10,9,8,3,4,6],
    [6,5,2,1,0,11,10,9,8,3,4,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 200
theorem pay4_0081 : Group ([[4,3,2,1,0,9,8,7,5,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 309
theorem pay4_0082 : Group ([[5,4,2,1,0,10,9,8,6,7,3]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 401
theorem pay4_0083 : Group ([[5,4,2,1,0,9,8,7,3,6]] : List (List ℕ)) (run 4 8 4 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
