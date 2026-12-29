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

-- Estimated work 240
theorem pay4_0138 : Group ([[7,6,3,2,1,0,12,11,10,9,8,4,5],
    [5,4,3,2,1,0,11,10,9,8,6,7],
    [6,5,3,2,1,0,12,11,10,9,7,8,4],
    [5,4,3,2,1,0,11,10,9,7,6,8],
    [6,5,3,2,1,0,12,11,10,8,7,9,4],
    [5,4,3,2,1,0,12,11,10,8,6,9,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 202
theorem pay4_0139 : Group ([[6,5,4,2,1,0,11,10,9,8,3,7]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 161
theorem pay4_0140 : Group ([[6,5,3,2,1,0,11,10,9,8,4,7]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[6,5,3,2,1,0,11,10,9,8,4,7],
    [7,6,4,3,2,1,0,12,11,10,9,5,8],
    [8,6,4,3,2,1,0,13,12,11,10,5,9,7],
    [7,6,4,3,2,1,0,13,12,11,10,5,9,8],
    [7,6,4,3,2,1,12,0,11,10,9,5,8],
    [8,6,4,3,2,1,13,0,12,11,10,5,9,7],
    [7,6,4,3,2,1,13,0,12,11,10,5,9,8],
    [7,6,4,2,1,0,12,11,10,9,5,3,8],
    [7,6,3,2,1,0,12,11,10,9,5,4,8],
    [7,6,3,2,1,0,12,11,10,9,4,5,8],
    [7,6,3,2,1,0,12,11,10,9,4,8,5],
    [7,5,3,2,1,0,12,11,10,9,4,8,6],
    [6,5,3,2,1,0,12,11,10,9,4,8,7],
    [6,5,3,2,1,0,12,11,10,8,4,9,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 280
theorem pay4_0141 : Group ([[6,5,3,2,1,0,11,10,9,8,4,7],
    [7,6,4,3,2,1,0,12,11,10,9,5,8],
    [8,6,4,3,2,1,0,13,12,11,10,5,9,7],
    [7,6,4,3,2,1,0,13,12,11,10,5,9,8],
    [7,6,4,3,2,1,12,0,11,10,9,5,8],
    [8,6,4,3,2,1,13,0,12,11,10,5,9,7],
    [7,6,4,3,2,1,13,0,12,11,10,5,9,8]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 280
theorem pay4_0142 : Group ([[7,6,4,2,1,0,12,11,10,9,5,3,8],
    [7,6,3,2,1,0,12,11,10,9,5,4,8],
    [7,6,3,2,1,0,12,11,10,9,4,5,8],
    [7,6,3,2,1,0,12,11,10,9,4,8,5],
    [7,5,3,2,1,0,12,11,10,9,4,8,6],
    [6,5,3,2,1,0,12,11,10,9,4,8,7],
    [6,5,3,2,1,0,12,11,10,8,4,9,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 168
theorem pay4_0143 : Group ([[6,4,3,2,1,0,11,10,9,8,7,5]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[6,4,3,2,1,0,11,10,9,8,7,5],
    [7,5,4,3,2,1,0,12,11,10,9,8,6],
    [8,6,5,3,2,1,0,13,12,11,10,9,4,7],
    [8,6,4,3,2,1,0,13,12,11,10,9,5,7],
    [7,5,4,3,2,1,0,13,12,11,10,8,9,6],
    [7,5,4,3,2,1,12,0,11,10,9,8,6],
    [8,6,5,3,2,1,13,0,12,11,10,9,4,7],
    [8,6,4,3,2,1,13,0,12,11,10,9,5,7],
    [7,5,4,3,2,1,13,0,12,11,10,8,9,6],
    [7,5,4,3,1,0,12,11,10,9,2,8,6],
    [7,5,4,2,1,0,12,11,10,9,8,3,6],
    [7,5,3,2,1,0,12,11,10,9,8,4,6],
    [7,4,3,2,1,0,12,11,10,9,8,5,6],
    [6,4,3,2,1,0,12,11,10,9,8,5,7],
    [6,4,3,2,1,0,12,11,10,9,7,8,5],
    [6,4,3,2,1,0,12,11,10,8,7,9,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
