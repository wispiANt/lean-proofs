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

-- Estimated work 387
theorem pay4_0312 : Group ([[5,3,2,9,1,8,0,7,6,4],
    [6,4,2,10,1,9,0,8,7,3,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 337
theorem pay4_0313 : Group ([[6,3,2,10,1,9,0,8,7,4,5],
    [5,3,2,10,1,9,0,8,7,4,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 284
theorem pay4_0314 : Group ([[3,2,1,8,0,7,6,5,4]] : List (List ℕ)) (Word.level 4 4 (Word.maxSize 4 5) 8 (Word.listed [[4,3,2,9,1,0,8,7,6,5],
    [5,4,3,10,1,0,9,8,7,2,6],
    [5,4,2,10,1,0,9,8,7,3,6],
    [5,3,2,10,1,0,9,8,7,6,4],
    [4,3,2,10,1,0,9,8,7,6,5],
    [4,3,2,10,1,0,9,8,6,7,5],
    [4,3,2,9,1,8,0,7,6,5],
    [5,4,2,10,1,9,0,8,7,3,6],
    [5,3,2,10,1,9,0,8,7,6,4],
    [4,3,2,10,1,9,0,8,7,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0315 : Word.endCheck 4 8 5 (Word.listed [[6,5,3,11,2,1,0,10,9,8,7,4],
    [7,6,3,12,2,1,0,11,10,9,8,4,5]]) [4,3,2,9,1,0,8,7,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 418
theorem pay4_0316 : ((Word.positions 5 [4,3,2,9,1,0,8,7,6,5]).take 6).all (Word.firstInsertion 4 8 5 (Word.listed [[6,5,3,11,2,1,0,10,9,8,7,4],
    [7,6,3,12,2,1,0,11,10,9,8,4,5]]) [4,3,2,9,1,0,8,7,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 161
theorem pay4_0317 : ((Word.positions 5 [4,3,2,9,1,0,8,7,6,5]).drop 6).all (Word.firstInsertion 4 8 5 (Word.listed [[6,5,3,11,2,1,0,10,9,8,7,4],
    [7,6,3,12,2,1,0,11,10,9,8,4,5]]) [4,3,2,9,1,0,8,7,6,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
