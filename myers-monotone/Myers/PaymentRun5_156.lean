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

-- Estimated work 360
theorem pay5_0936 : Group ([[6,5,4,3,13,1,0,12,11,10,9,8,2,7],
    [6,5,4,2,13,1,0,12,11,10,9,8,3,7],
    [6,5,3,2,13,1,0,12,11,10,9,8,4,7],
    [6,4,3,2,13,1,0,12,11,10,9,8,7,5],
    [5,4,3,2,13,1,0,12,11,10,9,8,7,6],
    [5,4,3,2,13,1,0,12,11,10,9,8,6,7],
    [5,4,3,2,13,1,0,12,11,10,9,7,8,6],
    [5,4,3,2,13,1,0,12,11,10,8,7,9,6],
    [5,4,3,2,13,1,0,12,11,9,8,7,10,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 402
theorem pay5_0937 : Group ([[5,4,3,2,12,1,0,11,10,9,7,8,6]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[7,5,4,3,14,2,1,0,13,12,11,9,10,8,6],
    [6,5,4,3,14,2,1,0,13,12,11,9,10,8,7],
    [6,4,3,2,13,1,0,12,11,10,8,9,7,5],
    [5,4,3,2,13,1,0,12,11,10,8,9,7,6],
    [5,4,3,2,13,1,0,12,11,10,8,9,6,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay5_0938 : Group ([[7,5,4,3,14,2,1,0,13,12,11,9,10,8,6],
    [6,5,4,3,14,2,1,0,13,12,11,9,10,8,7],
    [6,4,3,2,13,1,0,12,11,10,8,9,7,5],
    [5,4,3,2,13,1,0,12,11,10,8,9,7,6],
    [5,4,3,2,13,1,0,12,11,10,8,9,6,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 217
theorem pay5_0939 : Group ([[5,4,3,2,12,1,0,11,10,8,7,9,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0940 : Word.endCheck 5 14 6 (Word.listed [[7,6,4,3,13,2,12,1,0,11,10,9,8,5],
    [8,7,4,3,14,2,13,1,0,12,11,10,9,5,6]]) [5,4,3,2,11,1,10,0,9,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 404
theorem pay5_0941 : ((Word.positions 6 [5,4,3,2,11,1,10,0,9,8,7,6]).take 4).all (Word.firstInsertion 5 14 6 (Word.listed [[7,6,4,3,13,2,12,1,0,11,10,9,8,5],
    [8,7,4,3,14,2,13,1,0,12,11,10,9,5,6]]) [5,4,3,2,11,1,10,0,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
