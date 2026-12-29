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

-- Estimated work 72
theorem pay4_0180 : Group ([[4,3,2,1,8,0,7,6,5]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[6,5,3,1,10,0,9,8,7,2,4],
    [5,4,2,1,9,0,8,7,6,3],
    [6,5,2,1,10,0,9,8,7,3,4],
    [4,3,2,1,9,0,8,7,5,6],
    [5,4,2,1,10,0,9,8,6,7,3]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 219
theorem pay4_0181 : Group ([[6,5,3,1,10,0,9,8,7,2,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 359
theorem pay4_0182 : Group ([[5,4,2,1,9,0,8,7,6,3]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0183 : Word.endCheck 4 8 5 (Word.listed [[7,6,3,2,11,1,0,10,9,8,4,5],
    [8,6,3,2,12,1,0,11,10,9,4,5,7],
    [7,6,3,2,12,1,0,11,10,9,4,5,8],
    [7,6,3,2,12,1,0,11,10,8,4,9,5],
    [7,6,3,2,11,1,10,0,9,8,4,5],
    [8,6,3,2,12,1,11,0,10,9,4,5,7],
    [7,6,3,2,12,1,11,0,10,9,4,5,8],
    [7,5,2,1,11,0,10,9,8,3,4,6],
    [6,5,2,1,11,0,10,9,8,3,4,7]]) [6,5,2,1,10,0,9,8,7,3,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 388
theorem pay4_0184 : ((Word.positions 5 [6,5,2,1,10,0,9,8,7,3,4]).take 13).all (Word.firstInsertion 4 8 5 (Word.listed [[7,6,3,2,11,1,0,10,9,8,4,5],
    [8,6,3,2,12,1,0,11,10,9,4,5,7],
    [7,6,3,2,12,1,0,11,10,9,4,5,8],
    [7,6,3,2,12,1,0,11,10,8,4,9,5],
    [7,6,3,2,11,1,10,0,9,8,4,5],
    [8,6,3,2,12,1,11,0,10,9,4,5,7],
    [7,6,3,2,12,1,11,0,10,9,4,5,8],
    [7,5,2,1,11,0,10,9,8,3,4,6],
    [6,5,2,1,11,0,10,9,8,3,4,7]]) [6,5,2,1,10,0,9,8,7,3,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 107
theorem pay4_0185 : ((Word.positions 5 [6,5,2,1,10,0,9,8,7,3,4]).drop 13).all (Word.firstInsertion 4 8 5 (Word.listed [[7,6,3,2,11,1,0,10,9,8,4,5],
    [8,6,3,2,12,1,0,11,10,9,4,5,7],
    [7,6,3,2,12,1,0,11,10,9,4,5,8],
    [7,6,3,2,12,1,0,11,10,8,4,9,5],
    [7,6,3,2,11,1,10,0,9,8,4,5],
    [8,6,3,2,12,1,11,0,10,9,4,5,7],
    [7,6,3,2,12,1,11,0,10,9,4,5,8],
    [7,5,2,1,11,0,10,9,8,3,4,6],
    [6,5,2,1,11,0,10,9,8,3,4,7]]) [6,5,2,1,10,0,9,8,7,3,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
