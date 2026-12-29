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

-- Estimated work 40
theorem pay4_0306 : Group ([[7,4,3,11,2,1,0,10,9,8,5,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0307 : Word.endCheck 4 8 5 (Word.listed [[6,4,3,11,2,1,0,10,9,8,5,7],
    [7,4,3,12,2,1,0,11,10,9,6,8,5],
    [7,4,3,12,2,1,0,11,10,9,5,8,6],
    [6,4,3,12,2,1,0,11,10,9,5,8,7]]) [5,3,2,10,1,0,9,8,7,4,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 361
theorem pay4_0308 : ((Word.positions 5 [5,3,2,10,1,0,9,8,7,4,6]).take 14).all (Word.firstInsertion 4 8 5 (Word.listed [[6,4,3,11,2,1,0,10,9,8,5,7],
    [7,4,3,12,2,1,0,11,10,9,6,8,5],
    [7,4,3,12,2,1,0,11,10,9,5,8,6],
    [6,4,3,12,2,1,0,11,10,9,5,8,7]]) [5,3,2,10,1,0,9,8,7,4,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 67
theorem pay4_0309 : ((Word.positions 5 [5,3,2,10,1,0,9,8,7,4,6]).drop 14).all (Word.firstInsertion 4 8 5 (Word.listed [[6,4,3,11,2,1,0,10,9,8,5,7],
    [7,4,3,12,2,1,0,11,10,9,6,8,5],
    [7,4,3,12,2,1,0,11,10,9,5,8,6],
    [6,4,3,12,2,1,0,11,10,9,5,8,7]]) [5,3,2,10,1,0,9,8,7,4,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 160
theorem pay4_0310 : Group ([[6,4,3,11,2,1,0,10,9,8,5,7],
    [7,4,3,12,2,1,0,11,10,9,6,8,5],
    [7,4,3,12,2,1,0,11,10,9,5,8,6],
    [6,4,3,12,2,1,0,11,10,9,5,8,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 159
theorem pay4_0311 : Group ([[5,3,2,10,1,0,9,8,6,7,4]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
