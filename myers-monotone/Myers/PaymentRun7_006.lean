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

-- Estimated work 103
theorem pay7_0036 : Group ([[6,5,4,3,2,1,0,13,12,11,10,9,8,7]] : List (List ℕ)) (Word.level 7 6 (Word.maxSize 7 7) 3 (Word.listed [[6,5,4,3,2,1,0,13,12,11,10,9,8,7],
    [7,6,5,4,3,2,1,0,14,13,12,11,10,9,8],
    [8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7],
    [7,6,5,4,3,2,1,0,15,14,13,12,11,10,9,8],
    [7,6,5,4,3,2,1,14,0,13,12,11,10,9,8],
    [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7],
    [7,6,5,4,3,2,1,15,0,14,13,12,11,10,9,8],
    [7,6,4,3,2,1,0,14,13,12,11,10,9,5,8],
    [7,5,4,3,2,1,0,14,13,12,11,10,9,8,6],
    [6,5,4,3,2,1,0,14,13,12,11,10,9,8,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay7_0037 : Word.endCheck 7 3 7 (Word.listed []) [6,5,4,3,2,1,0,13,12,11,10,9,8,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 415
theorem pay7_0038 : ((Word.positions 7 [6,5,4,3,2,1,0,13,12,11,10,9,8,7]).take 10).all (Word.firstInsertion 7 3 7 (Word.listed []) [6,5,4,3,2,1,0,13,12,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 28
theorem pay7_0039 : ((Word.positions 7 [6,5,4,3,2,1,0,13,12,11,10,9,8,7]).drop 10).all (Word.firstInsertion 7 3 7 (Word.listed []) [6,5,4,3,2,1,0,13,12,11,10,9,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 195
theorem pay7_0040 : Group ([[7,6,5,4,3,2,1,0,14,13,12,11,10,9,8]] : List (List ℕ)) (run 7 3 7 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 106
theorem pay7_0041 : Group ([[8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 7 7 (Word.maxSize 7 8) 3 (Word.listed [[8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7],
    [9,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,8],
    [9,7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,8],
    [9,7,5,4,3,2,1,0,16,15,14,13,12,11,10,6,8],
    [9,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,0,16,15,14,13,12,11,10,7,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
