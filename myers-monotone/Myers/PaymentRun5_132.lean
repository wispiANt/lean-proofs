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

-- Estimated work 250
theorem pay5_0792 : ((Word.positions 6 [7,4,3,2,11,1,10,0,9,8,6,5]).drop 8).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,11,1,10,0,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 154
theorem pay5_0793 : Group ([[6,4,3,1,10,0,9,8,7,2,5]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 249
theorem pay5_0794 : Group ([[6,4,2,1,10,0,9,8,7,3,5]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[7,5,3,2,11,1,0,10,9,8,4,6],
    [8,5,3,2,12,1,0,11,10,9,4,7,6],
    [7,4,2,1,11,0,10,9,8,3,6,5],
    [7,4,2,1,11,0,10,9,8,3,5,6],
    [6,4,2,1,11,0,10,9,8,3,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 413
theorem pay5_0795 : Group ([[7,5,3,2,11,1,0,10,9,8,4,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 317
theorem pay5_0796 : Group ([[8,5,3,2,12,1,0,11,10,9,4,7,6],
    [7,4,2,1,11,0,10,9,8,3,6,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 270
theorem pay5_0797 : Group ([[7,4,2,1,11,0,10,9,8,3,5,6],
    [6,4,2,1,11,0,10,9,8,3,5,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
