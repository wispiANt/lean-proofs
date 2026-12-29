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

-- Estimated work 131
theorem pay4_0150 : Group ([[5,4,3,2,1,10,0,9,8,7,6]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[5,4,3,2,1,10,0,9,8,7,6],
    [6,5,4,2,1,11,0,10,9,8,7,3],
    [7,6,4,2,1,12,0,11,10,9,8,3,5],
    [6,5,4,2,1,12,0,11,10,9,7,3,8],
    [6,5,3,2,1,11,0,10,9,8,7,4],
    [7,6,3,2,1,12,0,11,10,9,8,4,5],
    [5,4,3,2,1,11,0,10,9,8,6,7],
    [6,5,3,2,1,12,0,11,10,9,7,8,4],
    [5,4,3,2,1,11,0,10,9,7,6,8],
    [6,5,3,2,1,12,0,11,10,8,7,9,4],
    [5,4,3,2,1,12,0,11,10,8,6,9,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay4_0151 : Group ([[5,4,3,2,1,10,0,9,8,7,6],
    [6,5,4,2,1,11,0,10,9,8,7,3],
    [7,6,4,2,1,12,0,11,10,9,8,3,5],
    [6,5,4,2,1,12,0,11,10,9,7,3,8],
    [6,5,3,2,1,11,0,10,9,8,7,4]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0152 : Group ([[7,6,3,2,1,12,0,11,10,9,8,4,5],
    [5,4,3,2,1,11,0,10,9,8,6,7],
    [6,5,3,2,1,12,0,11,10,9,7,8,4],
    [5,4,3,2,1,11,0,10,9,7,6,8],
    [6,5,3,2,1,12,0,11,10,8,7,9,4],
    [5,4,3,2,1,12,0,11,10,8,6,9,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 156
theorem pay4_0153 : Group ([[6,5,4,2,1,11,0,10,9,8,3,7]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 399
theorem pay4_0154 : Group ([[6,5,3,2,1,11,0,10,9,8,4,7]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 396
theorem pay4_0155 : Group ([[6,4,3,2,1,11,0,10,9,8,7,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
