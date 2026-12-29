module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentThin

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 161
theorem pay5_0546 : ((Word.positions 6 [5,4,3,2,1,0,12,11,10,9,7,8,6]).drop 6).all (Word.firstInsertion 5 14 6 (Word.listed [[5,4,3,2,1,0,12,11,10,9,7,8,6],
    [6,5,4,3,2,1,13,12,0,11,10,8,9,7],
    [7,6,5,3,2,1,14,13,0,12,11,9,10,4,8],
    [7,6,4,3,2,1,14,13,0,12,11,9,10,8,5],
    [7,5,4,3,2,1,14,13,0,12,11,9,10,8,6],
    [6,5,4,3,2,1,14,13,0,12,11,9,10,8,7],
    [6,5,4,3,2,1,14,13,0,12,11,9,10,7,8],
    [6,5,4,3,2,1,14,13,0,12,11,8,10,9,7],
    [6,5,4,3,2,1,13,12,11,0,10,8,9,7],
    [7,6,4,3,2,1,14,13,12,0,11,9,10,8,5],
    [7,5,4,3,2,1,14,13,12,0,11,9,10,8,6],
    [6,5,4,3,2,1,14,13,12,0,11,9,10,8,7],
    [6,5,4,3,2,1,14,13,12,0,11,9,10,7,8],
    [7,5,4,3,2,1,14,13,12,11,0,9,10,8,6],
    [6,5,4,3,2,1,14,13,12,11,0,9,10,8,7],
    [6,5,4,2,1,0,13,12,11,10,8,9,3,7],
    [6,5,3,2,1,0,13,12,11,10,8,9,7,4],
    [6,4,3,2,1,0,13,12,11,10,8,9,7,5],
    [5,4,3,2,1,0,13,12,11,10,8,9,7,6],
    [5,4,3,2,1,0,13,12,11,10,8,9,6,7],
    [5,4,3,2,1,0,13,12,11,10,7,9,8,6]]) [5,4,3,2,1,0,12,11,10,9,7,8,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 400
theorem pay5_0547 : Group ([[5,4,3,2,1,0,12,11,10,9,7,8,6],
    [6,5,4,3,2,1,13,12,0,11,10,8,9,7],
    [7,6,5,3,2,1,14,13,0,12,11,9,10,4,8],
    [7,6,4,3,2,1,14,13,0,12,11,9,10,8,5],
    [7,5,4,3,2,1,14,13,0,12,11,9,10,8,6],
    [6,5,4,3,2,1,14,13,0,12,11,9,10,8,7],
    [6,5,4,3,2,1,14,13,0,12,11,9,10,7,8],
    [6,5,4,3,2,1,14,13,0,12,11,8,10,9,7],
    [6,5,4,3,2,1,13,12,11,0,10,8,9,7],
    [7,6,4,3,2,1,14,13,12,0,11,9,10,8,5]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 200
theorem pay5_0548 : Group ([[7,5,4,3,2,1,14,13,12,0,11,9,10,8,6],
    [6,5,4,3,2,1,14,13,12,0,11,9,10,8,7],
    [6,5,4,3,2,1,14,13,12,0,11,9,10,7,8],
    [7,5,4,3,2,1,14,13,12,11,0,9,10,8,6],
    [6,5,4,3,2,1,14,13,12,11,0,9,10,8,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0549 : Group ([[6,5,4,2,1,0,13,12,11,10,8,9,3,7],
    [6,5,3,2,1,0,13,12,11,10,8,9,7,4],
    [6,4,3,2,1,0,13,12,11,10,8,9,7,5],
    [5,4,3,2,1,0,13,12,11,10,8,9,7,6],
    [5,4,3,2,1,0,13,12,11,10,8,9,6,7],
    [5,4,3,2,1,0,13,12,11,10,7,9,8,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 393
theorem pay5_0550 : Group ([[5,4,3,2,1,0,12,11,10,8,7,9,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 44
theorem pay5_0551 : Group ([[5,4,3,2,1,0,11,10,9,7,8,6]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
