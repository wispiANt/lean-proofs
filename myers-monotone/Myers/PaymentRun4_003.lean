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

-- Estimated work 348
theorem pay4_0018 : Group ([[5,3,2,1,0,8,7,6,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[7,5,3,2,1,0,10,9,8,6,4],
    [7,4,3,2,1,0,10,9,8,6,5],
    [7,4,3,2,1,0,10,9,8,5,6],
    [6,4,3,2,1,0,10,9,8,5,7],
    [7,4,3,2,1,0,11,10,9,6,8,5],
    [7,5,3,2,1,10,0,9,8,6,4],
    [7,4,3,2,1,10,0,9,8,6,5],
    [7,4,3,2,1,10,0,9,8,5,6],
    [6,4,3,2,1,10,0,9,8,5,7],
    [7,4,3,2,1,11,0,10,9,6,8,5],
    [6,4,2,1,0,9,8,7,5,3],
    [7,4,2,1,0,10,9,8,6,3,5],
    [7,4,2,1,0,10,9,8,5,3,6],
    [6,4,2,1,0,10,9,8,5,3,7],
    [6,3,2,1,0,9,8,7,5,4],
    [6,3,2,1,0,9,8,7,4,5],
    [5,3,2,1,0,9,8,7,4,6],
    [6,3,2,1,0,10,9,8,5,7,4],
    [6,3,2,1,0,10,9,8,4,7,5],
    [5,3,2,1,0,10,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 190
theorem pay4_0019 : Group ([[7,5,3,2,1,0,10,9,8,6,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 286
theorem pay4_0020 : Group ([[7,4,3,2,1,0,10,9,8,6,5]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[9,6,4,3,2,1,0,12,11,10,8,7,5],
    [9,5,4,3,2,1,0,12,11,10,8,7,6],
    [9,5,4,3,2,1,0,12,11,10,8,6,7],
    [9,6,4,3,2,1,12,0,11,10,8,7,5],
    [9,5,4,3,2,1,12,0,11,10,8,7,6],
    [9,5,4,3,2,1,12,0,11,10,8,6,7],
    [8,5,3,2,1,0,11,10,9,7,6,4],
    [8,4,3,2,1,0,11,10,9,7,6,5],
    [8,4,3,2,1,0,11,10,9,7,5,6],
    [8,4,3,2,1,0,11,10,9,6,5,7],
    [7,4,3,2,1,0,11,10,9,6,5,8],
    [8,4,3,2,1,0,12,11,10,7,6,9,5],
    [8,4,3,2,1,0,12,11,10,7,5,9,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0021 : Group ([[9,6,4,3,2,1,0,12,11,10,8,7,5],
    [9,5,4,3,2,1,0,12,11,10,8,7,6],
    [9,5,4,3,2,1,0,12,11,10,8,6,7],
    [9,6,4,3,2,1,12,0,11,10,8,7,5],
    [9,5,4,3,2,1,12,0,11,10,8,7,6],
    [9,5,4,3,2,1,12,0,11,10,8,6,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 280
theorem pay4_0022 : Group ([[8,5,3,2,1,0,11,10,9,7,6,4],
    [8,4,3,2,1,0,11,10,9,7,6,5],
    [8,4,3,2,1,0,11,10,9,7,5,6],
    [8,4,3,2,1,0,11,10,9,6,5,7],
    [7,4,3,2,1,0,11,10,9,6,5,8],
    [8,4,3,2,1,0,12,11,10,7,6,9,5],
    [8,4,3,2,1,0,12,11,10,7,5,9,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 211
theorem pay4_0023 : Group ([[7,4,3,2,1,0,10,9,8,5,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
