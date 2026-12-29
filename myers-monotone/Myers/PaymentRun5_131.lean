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

-- Estimated work 75
theorem pay5_0786 : (((Word.positions 6 [7,4,3,2,11,1,0,10,9,8,6,5]).drop 3).drop 9).all (Word.firstInsertion 5 14 6 (Word.listed [[9,6,4,3,13,2,1,0,12,11,10,8,7,5],
    [9,5,4,3,13,2,1,0,12,11,10,8,7,6],
    [9,5,4,3,13,2,1,0,12,11,10,8,6,7],
    [9,5,4,3,13,2,1,0,12,11,10,7,6,8],
    [8,5,4,3,13,2,1,0,12,11,10,7,6,9],
    [9,5,4,3,14,2,1,0,13,12,11,8,7,10,6],
    [9,5,4,3,14,2,1,0,13,12,11,8,6,10,7],
    [9,5,4,3,13,2,1,12,0,11,10,8,7,6],
    [9,5,4,3,13,2,1,12,0,11,10,8,6,7]]) [7,4,3,2,11,1,0,10,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 360
theorem pay5_0787 : Group ([[9,6,4,3,13,2,1,0,12,11,10,8,7,5],
    [9,5,4,3,13,2,1,0,12,11,10,8,7,6],
    [9,5,4,3,13,2,1,0,12,11,10,8,6,7],
    [9,5,4,3,13,2,1,0,12,11,10,7,6,8],
    [8,5,4,3,13,2,1,0,12,11,10,7,6,9],
    [9,5,4,3,14,2,1,0,13,12,11,8,7,10,6],
    [9,5,4,3,14,2,1,0,13,12,11,8,6,10,7],
    [9,5,4,3,13,2,1,12,0,11,10,8,7,6],
    [9,5,4,3,13,2,1,12,0,11,10,8,6,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 144
theorem pay5_0788 : Group ([[7,4,3,2,12,1,0,11,10,8,6,9,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 279
theorem pay5_0789 : Group ([[7,5,3,2,11,1,10,0,9,8,6,4],
    [8,5,3,2,12,1,11,0,10,9,7,4,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0790 : Word.endCheck 5 14 6 (terminal 5) [7,4,3,2,11,1,10,0,9,8,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 396
theorem pay5_0791 : ((Word.positions 6 [7,4,3,2,11,1,10,0,9,8,6,5]).take 8).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,11,1,10,0,9,8,6,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

end Myers.Payment
