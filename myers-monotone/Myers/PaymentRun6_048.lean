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

-- Estimated work 1
theorem pay6_0288 : Word.endCheck 6 8 6 (Word.listed [[7,6,4,3,2,13,1,0,12,11,10,9,8,5],
    [8,7,4,3,2,14,1,0,13,12,11,10,9,5,6]]) [5,4,3,2,1,11,0,10,9,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 409
theorem pay6_0289 : ((Word.positions 6 [5,4,3,2,1,11,0,10,9,8,7,6]).take 5).all (Word.firstInsertion 6 8 6 (Word.listed [[7,6,4,3,2,13,1,0,12,11,10,9,8,5],
    [8,7,4,3,2,14,1,0,13,12,11,10,9,5,6]]) [5,4,3,2,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 241
theorem pay6_0290 : ((Word.positions 6 [5,4,3,2,1,11,0,10,9,8,7,6]).drop 5).all (Word.firstInsertion 6 8 6 (Word.listed [[7,6,4,3,2,13,1,0,12,11,10,9,8,5],
    [8,7,4,3,2,14,1,0,13,12,11,10,9,5,6]]) [5,4,3,2,1,11,0,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 347
theorem pay6_0291 : Group ([[7,6,4,3,2,13,1,0,12,11,10,9,8,5],
    [8,7,4,3,2,14,1,0,13,12,11,10,9,5,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 390
theorem pay6_0292 : Group ([[6,5,4,2,1,12,0,11,10,9,8,3,7],
    [6,5,3,2,1,12,0,11,10,9,8,4,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 369
theorem pay6_0293 : Group ([[6,4,3,2,1,12,0,11,10,9,8,7,5]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[7,5,4,3,2,13,1,0,12,11,10,9,8,6],
    [8,6,5,3,2,14,1,0,13,12,11,10,9,4,7],
    [8,6,4,3,2,14,1,0,13,12,11,10,9,5,7],
    [8,5,4,3,2,14,1,0,13,12,11,10,9,6,7],
    [7,5,4,3,2,14,1,0,13,12,11,10,9,6,8],
    [7,5,4,3,2,14,1,0,13,12,11,10,8,9,6],
    [7,5,4,3,2,13,1,12,0,11,10,9,8,6],
    [8,6,4,3,2,14,1,13,0,12,11,10,9,5,7],
    [8,5,4,3,2,14,1,13,0,12,11,10,9,6,7],
    [7,5,4,3,2,14,1,13,0,12,11,10,9,6,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
