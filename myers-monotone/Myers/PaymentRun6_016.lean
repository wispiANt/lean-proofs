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

-- Estimated work 88
theorem pay6_0096 : Group ([[5,4,3,2,1,0,11,10,9,8,7,6]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[5,4,3,2,1,0,11,10,9,8,7,6],
    [6,5,4,3,2,1,0,12,11,10,9,8,7],
    [7,6,4,3,2,1,0,13,12,11,10,9,5,8],
    [7,5,4,3,2,1,0,13,12,11,10,9,8,6],
    [6,5,4,3,2,1,0,13,12,11,10,9,8,7],
    [6,5,4,3,2,1,12,0,11,10,9,8,7],
    [7,6,4,3,2,1,13,0,12,11,10,9,5,8],
    [7,5,4,3,2,1,13,0,12,11,10,9,8,6],
    [6,5,4,3,2,1,13,0,12,11,10,9,8,7],
    [6,5,4,2,1,0,12,11,10,9,8,3,7],
    [6,5,3,2,1,0,12,11,10,9,8,4,7],
    [6,4,3,2,1,0,12,11,10,9,8,7,5],
    [5,4,3,2,1,0,12,11,10,9,8,7,6],
    [5,4,3,2,1,0,12,11,10,9,7,8,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0097 : Word.endCheck 6 8 6 (Word.listed [[7,6,4,3,2,1,13,12,0,11,10,9,8,5],
    [8,7,4,3,2,1,14,13,0,12,11,10,9,5,6]]) [5,4,3,2,1,0,11,10,9,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 394
theorem pay6_0098 : ((Word.positions 6 [5,4,3,2,1,0,11,10,9,8,7,6]).take 6).all (Word.firstInsertion 6 8 6 (Word.listed [[7,6,4,3,2,1,13,12,0,11,10,9,8,5],
    [8,7,4,3,2,1,14,13,0,12,11,10,9,5,6]]) [5,4,3,2,1,0,11,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 205
theorem pay6_0099 : ((Word.positions 6 [5,4,3,2,1,0,11,10,9,8,7,6]).drop 6).all (Word.firstInsertion 6 8 6 (Word.listed [[7,6,4,3,2,1,13,12,0,11,10,9,8,5],
    [8,7,4,3,2,1,14,13,0,12,11,10,9,5,6]]) [5,4,3,2,1,0,11,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 252
theorem pay6_0100 : Group ([[7,6,4,3,2,1,13,12,0,11,10,9,8,5],
    [8,7,4,3,2,1,14,13,0,12,11,10,9,5,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 220
theorem pay6_0101 : Group ([[6,5,4,3,2,1,0,12,11,10,9,8,7]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[8,7,5,4,3,2,1,0,14,13,12,11,10,9,6],
    [8,7,5,4,3,2,1,14,0,13,12,11,10,9,6],
    [8,7,5,3,2,1,0,14,13,12,11,10,9,4,6],
    [7,6,4,3,2,1,0,13,12,11,10,9,8,5],
    [8,7,4,3,2,1,0,14,13,12,11,10,9,5,6],
    [6,5,4,3,2,1,0,13,12,11,10,9,7,8],
    [7,6,4,3,2,1,0,14,13,12,11,10,8,9,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
