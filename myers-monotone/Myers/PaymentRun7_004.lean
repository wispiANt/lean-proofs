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

-- Estimated work 401
theorem pay7_0024 : Group ([[7,4,3,2,1,0,12,11,10,9,8,5,6],
    [6,4,3,2,1,0,12,11,10,9,8,5,7]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 88
theorem pay7_0025 : Group ([[5,4,3,2,1,0,11,10,9,8,7,6]] : List (List ℕ)) (Word.level 7 5 (Word.maxSize 7 6) 3 (Word.listed [[5,4,3,2,1,0,11,10,9,8,7,6],
    [6,5,4,3,2,1,0,12,11,10,9,8,7],
    [7,5,4,3,2,1,0,13,12,11,10,9,8,6],
    [6,5,4,3,2,1,0,13,12,11,10,9,8,7],
    [6,5,4,3,2,1,12,0,11,10,9,8,7],
    [7,5,4,3,2,1,13,0,12,11,10,9,8,6],
    [6,5,4,3,2,1,13,0,12,11,10,9,8,7],
    [6,5,3,2,1,0,12,11,10,9,8,4,7],
    [6,4,3,2,1,0,12,11,10,9,8,7,5],
    [5,4,3,2,1,0,12,11,10,9,8,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay7_0026 : Word.endCheck 7 3 6 (Word.listed []) [5,4,3,2,1,0,11,10,9,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 397
theorem pay7_0027 : ((Word.positions 6 [5,4,3,2,1,0,11,10,9,8,7,6]).take 10).all (Word.firstInsertion 7 3 6 (Word.listed []) [5,4,3,2,1,0,11,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 61
theorem pay7_0028 : ((Word.positions 6 [5,4,3,2,1,0,11,10,9,8,7,6]).drop 10).all (Word.firstInsertion 7 3 6 (Word.listed []) [5,4,3,2,1,0,11,10,9,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 201
theorem pay7_0029 : Group ([[6,5,4,3,2,1,0,12,11,10,9,8,7]] : List (List ℕ)) (run 7 3 6 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
