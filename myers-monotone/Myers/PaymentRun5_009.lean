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

-- Estimated work 86
theorem pay5_0054 : Group ([[5,3,2,1,0,9,8,7,6,4]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[5,3,2,1,0,9,8,7,6,4],
    [6,4,3,2,1,0,10,9,8,7,5],
    [7,5,4,2,1,0,11,10,9,8,3,6],
    [7,5,3,2,1,0,11,10,9,8,4,6],
    [6,4,3,2,1,0,11,10,9,7,8,5],
    [6,4,3,2,1,10,0,9,8,7,5],
    [7,5,4,2,1,11,0,10,9,8,3,6],
    [7,5,3,2,1,11,0,10,9,8,4,6],
    [6,4,3,2,1,11,0,10,9,7,8,5],
    [6,4,3,1,0,10,9,8,7,2,5],
    [6,4,2,1,0,10,9,8,7,3,5],
    [6,3,2,1,0,10,9,8,7,4,5],
    [5,3,2,1,0,10,9,8,7,4,6],
    [5,3,2,1,0,10,9,8,6,7,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay5_0055 : Word.endCheck 5 14 5 (Word.listed [[8,5,4,2,1,12,11,0,10,9,7,3,6],
    [7,5,3,2,1,11,10,0,9,8,6,4],
    [8,5,3,2,1,12,11,0,10,9,7,4,6],
    [7,4,3,2,1,11,10,0,9,8,6,5],
    [7,4,3,2,1,12,11,0,10,8,6,9,5],
    [7,4,3,2,1,11,10,9,0,8,6,5]]) [5,3,2,1,0,9,8,7,6,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 398
theorem pay5_0056 : ((Word.positions 5 [5,3,2,1,0,9,8,7,6,4]).take 9).all (Word.firstInsertion 5 14 5 (Word.listed [[8,5,4,2,1,12,11,0,10,9,7,3,6],
    [7,5,3,2,1,11,10,0,9,8,6,4],
    [8,5,3,2,1,12,11,0,10,9,7,4,6],
    [7,4,3,2,1,11,10,0,9,8,6,5],
    [7,4,3,2,1,12,11,0,10,8,6,9,5],
    [7,4,3,2,1,11,10,9,0,8,6,5]]) [5,3,2,1,0,9,8,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 70
theorem pay5_0057 : ((Word.positions 5 [5,3,2,1,0,9,8,7,6,4]).drop 9).all (Word.firstInsertion 5 14 5 (Word.listed [[8,5,4,2,1,12,11,0,10,9,7,3,6],
    [7,5,3,2,1,11,10,0,9,8,6,4],
    [8,5,3,2,1,12,11,0,10,9,7,4,6],
    [7,4,3,2,1,11,10,0,9,8,6,5],
    [7,4,3,2,1,12,11,0,10,8,6,9,5],
    [7,4,3,2,1,11,10,9,0,8,6,5]]) [5,3,2,1,0,9,8,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 348
theorem pay5_0058 : Group ([[8,5,4,2,1,12,11,0,10,9,7,3,6],
    [7,5,3,2,1,11,10,0,9,8,6,4]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 197
theorem pay5_0059 : Group ([[8,5,3,2,1,12,11,0,10,9,7,4,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
