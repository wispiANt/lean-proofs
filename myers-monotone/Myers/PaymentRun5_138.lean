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

-- Estimated work 332
theorem pay5_0828 : Group ([[6,3,2,1,11,0,10,9,8,4,7,5],
    [5,3,2,1,11,0,10,9,8,4,7,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 178
theorem pay5_0829 : Group ([[5,3,2,1,10,0,9,8,6,7,4]] : List (List ℕ)) (run 5 14 5 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 60
theorem pay5_0830 : Group ([[4,3,2,1,9,0,8,7,6,5]] : List (List ℕ)) (Word.level 5 4 (Word.maxSize 5 5) 14 (Word.listed [[4,3,2,1,9,0,8,7,6,5],
    [5,4,3,1,10,0,9,8,7,2,6],
    [5,4,2,1,10,0,9,8,7,3,6],
    [5,3,2,1,10,0,9,8,7,6,4],
    [4,3,2,1,10,0,9,8,7,6,5],
    [4,3,2,1,10,0,9,8,6,7,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay5_0831 : Word.endCheck 5 14 5 (Word.listed [[6,5,4,2,11,1,0,10,9,8,7,3],
    [7,6,4,2,12,1,0,11,10,9,8,3,5],
    [6,5,4,2,12,1,0,11,10,9,7,3,8],
    [6,5,3,2,11,1,0,10,9,8,7,4],
    [7,6,3,2,12,1,0,11,10,9,8,4,5],
    [5,4,3,2,11,1,0,10,9,8,6,7],
    [6,5,3,2,12,1,0,11,10,9,7,8,4],
    [7,6,4,2,12,1,11,0,10,9,8,3,5],
    [6,5,3,2,11,1,10,0,9,8,7,4],
    [7,6,3,2,12,1,11,0,10,9,8,4,5],
    [5,4,3,2,11,1,10,0,9,8,6,7],
    [6,5,3,2,12,1,11,0,10,9,7,8,4]]) [4,3,2,1,9,0,8,7,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 404
theorem pay5_0832 : ((Word.positions 5 [4,3,2,1,9,0,8,7,6,5]).take 8).all (Word.firstInsertion 5 14 5 (Word.listed [[6,5,4,2,11,1,0,10,9,8,7,3],
    [7,6,4,2,12,1,0,11,10,9,8,3,5],
    [6,5,4,2,12,1,0,11,10,9,7,3,8],
    [6,5,3,2,11,1,0,10,9,8,7,4],
    [7,6,3,2,12,1,0,11,10,9,8,4,5],
    [5,4,3,2,11,1,0,10,9,8,6,7],
    [6,5,3,2,12,1,0,11,10,9,7,8,4],
    [7,6,4,2,12,1,11,0,10,9,8,3,5],
    [6,5,3,2,11,1,10,0,9,8,7,4],
    [7,6,3,2,12,1,11,0,10,9,8,4,5],
    [5,4,3,2,11,1,10,0,9,8,6,7],
    [6,5,3,2,12,1,11,0,10,9,7,8,4]]) [4,3,2,1,9,0,8,7,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 90
theorem pay5_0833 : ((Word.positions 5 [4,3,2,1,9,0,8,7,6,5]).drop 8).all (Word.firstInsertion 5 14 5 (Word.listed [[6,5,4,2,11,1,0,10,9,8,7,3],
    [7,6,4,2,12,1,0,11,10,9,8,3,5],
    [6,5,4,2,12,1,0,11,10,9,7,3,8],
    [6,5,3,2,11,1,0,10,9,8,7,4],
    [7,6,3,2,12,1,0,11,10,9,8,4,5],
    [5,4,3,2,11,1,0,10,9,8,6,7],
    [6,5,3,2,12,1,0,11,10,9,7,8,4],
    [7,6,4,2,12,1,11,0,10,9,8,3,5],
    [6,5,3,2,11,1,10,0,9,8,7,4],
    [7,6,3,2,12,1,11,0,10,9,8,4,5],
    [5,4,3,2,11,1,10,0,9,8,6,7],
    [6,5,3,2,12,1,11,0,10,9,7,8,4]]) [4,3,2,1,9,0,8,7,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
