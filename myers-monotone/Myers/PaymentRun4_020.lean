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

-- Estimated work 79
theorem pay4_0120 : ((Word.positions 5 [5,3,2,1,0,10,9,8,7,4,6]).drop 13).all (Word.firstInsertion 4 8 5 (Word.listed [[5,3,2,1,0,10,9,8,7,4,6],
    [6,4,3,2,1,11,10,0,9,8,5,7],
    [7,5,4,2,1,12,11,0,10,9,6,3,8],
    [7,5,3,2,1,12,11,0,10,9,6,4,8],
    [7,4,3,2,1,12,11,0,10,9,6,8,5],
    [7,4,3,2,1,12,11,0,10,9,5,8,6],
    [6,4,3,2,1,12,11,0,10,9,5,8,7],
    [6,4,3,2,1,12,11,0,10,8,5,9,7],
    [6,4,3,2,1,11,10,9,0,8,5,7],
    [7,5,4,2,1,12,11,10,0,9,6,3,8],
    [7,5,3,2,1,12,11,10,0,9,6,4,8],
    [7,4,3,2,1,12,11,10,0,9,6,8,5],
    [7,4,3,2,1,12,11,10,0,9,5,8,6],
    [6,4,3,2,1,12,11,10,0,9,5,8,7],
    [6,4,3,2,1,12,11,10,0,8,5,9,7],
    [6,4,3,1,0,11,10,9,8,5,2,7],
    [6,4,2,1,0,11,10,9,8,5,3,7],
    [6,3,2,1,0,11,10,9,8,5,4,7],
    [6,3,2,1,0,11,10,9,8,5,7,4],
    [6,3,2,1,0,11,10,9,8,4,7,5],
    [5,3,2,1,0,11,10,9,8,4,7,6],
    [5,3,2,1,0,11,10,9,7,4,8,6],
    [5,3,2,1,0,11,10,8,7,4,9,6]]) [5,3,2,1,0,10,9,8,7,4,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay4_0121 : Group ([[5,3,2,1,0,10,9,8,7,4,6],
    [6,4,3,2,1,11,10,0,9,8,5,7],
    [7,5,4,2,1,12,11,0,10,9,6,3,8],
    [7,5,3,2,1,12,11,0,10,9,6,4,8],
    [7,4,3,2,1,12,11,0,10,9,6,8,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0122 : Group ([[7,4,3,2,1,12,11,0,10,9,5,8,6],
    [6,4,3,2,1,12,11,0,10,9,5,8,7],
    [6,4,3,2,1,12,11,0,10,8,5,9,7],
    [6,4,3,2,1,11,10,9,0,8,5,7],
    [7,5,4,2,1,12,11,10,0,9,6,3,8],
    [7,5,3,2,1,12,11,10,0,9,6,4,8]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0123 : Group ([[7,4,3,2,1,12,11,10,0,9,6,8,5],
    [7,4,3,2,1,12,11,10,0,9,5,8,6],
    [6,4,3,2,1,12,11,10,0,9,5,8,7],
    [6,4,3,2,1,12,11,10,0,8,5,9,7],
    [6,4,3,1,0,11,10,9,8,5,2,7],
    [6,4,2,1,0,11,10,9,8,5,3,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0124 : Group ([[6,3,2,1,0,11,10,9,8,5,4,7],
    [6,3,2,1,0,11,10,9,8,5,7,4],
    [6,3,2,1,0,11,10,9,8,4,7,5],
    [5,3,2,1,0,11,10,9,8,4,7,6],
    [5,3,2,1,0,11,10,9,7,4,8,6],
    [5,3,2,1,0,11,10,8,7,4,9,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 412
theorem pay4_0125 : Group ([[5,3,2,1,0,10,9,8,6,7,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
