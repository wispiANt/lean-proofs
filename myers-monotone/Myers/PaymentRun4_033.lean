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

-- Estimated work 360
theorem pay4_0198 : Group ([[7,5,3,2,12,1,11,0,10,8,6,9,4],
    [7,4,3,2,12,1,11,0,10,8,6,9,5],
    [8,5,4,2,12,1,11,10,0,9,7,3,6],
    [7,5,3,2,11,1,10,9,0,8,6,4],
    [8,5,3,2,12,1,11,10,0,9,7,4,6],
    [7,4,3,2,11,1,10,9,0,8,6,5],
    [7,4,3,2,12,1,11,10,0,8,6,9,5],
    [7,4,3,1,11,0,10,9,8,6,2,5],
    [6,4,2,1,10,0,9,8,7,5,3]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 360
theorem pay4_0199 : Group ([[7,5,2,1,11,0,10,9,8,6,3,4],
    [7,4,2,1,11,0,10,9,8,6,3,5],
    [6,4,2,1,11,0,10,9,7,5,3,8],
    [6,3,2,1,10,0,9,8,7,5,4],
    [7,3,2,1,11,0,10,9,8,6,4,5],
    [5,3,2,1,10,0,9,8,6,4,7],
    [6,4,2,1,11,0,10,9,7,5,8,3],
    [6,3,2,1,11,0,10,9,7,5,8,4],
    [5,3,2,1,11,0,10,9,6,4,8,7]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 385
theorem pay4_0200 : Group ([[6,4,3,1,10,0,9,8,7,2,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0201 : Word.endCheck 4 8 5 (Word.listed [[6,4,2,1,10,0,9,8,7,3,5],
    [7,5,3,2,11,1,0,10,9,8,4,6],
    [8,6,3,2,12,1,0,11,10,9,5,4,7],
    [8,5,3,2,12,1,0,11,10,9,4,7,6],
    [7,5,3,2,12,1,0,11,10,8,4,9,6],
    [7,5,3,2,11,1,10,0,9,8,4,6],
    [8,5,3,2,12,1,11,0,10,9,4,7,6],
    [7,5,3,2,12,1,11,0,10,8,4,9,6],
    [7,5,2,1,11,0,10,9,8,3,6,4],
    [7,4,2,1,11,0,10,9,8,3,6,5],
    [7,4,2,1,11,0,10,9,8,3,5,6],
    [6,4,2,1,11,0,10,9,8,3,5,7],
    [6,4,2,1,11,0,10,9,7,3,8,5]]) [6,4,2,1,10,0,9,8,7,3,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 399
theorem pay4_0202 : ((Word.positions 5 [6,4,2,1,10,0,9,8,7,3,5]).take 13).all (Word.firstInsertion 4 8 5 (Word.listed [[6,4,2,1,10,0,9,8,7,3,5],
    [7,5,3,2,11,1,0,10,9,8,4,6],
    [8,6,3,2,12,1,0,11,10,9,5,4,7],
    [8,5,3,2,12,1,0,11,10,9,4,7,6],
    [7,5,3,2,12,1,0,11,10,8,4,9,6],
    [7,5,3,2,11,1,10,0,9,8,4,6],
    [8,5,3,2,12,1,11,0,10,9,4,7,6],
    [7,5,3,2,12,1,11,0,10,8,4,9,6],
    [7,5,2,1,11,0,10,9,8,3,6,4],
    [7,4,2,1,11,0,10,9,8,3,6,5],
    [7,4,2,1,11,0,10,9,8,3,5,6],
    [6,4,2,1,11,0,10,9,8,3,5,7],
    [6,4,2,1,11,0,10,9,7,3,8,5]]) [6,4,2,1,10,0,9,8,7,3,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 99
theorem pay4_0203 : ((Word.positions 5 [6,4,2,1,10,0,9,8,7,3,5]).drop 13).all (Word.firstInsertion 4 8 5 (Word.listed [[6,4,2,1,10,0,9,8,7,3,5],
    [7,5,3,2,11,1,0,10,9,8,4,6],
    [8,6,3,2,12,1,0,11,10,9,5,4,7],
    [8,5,3,2,12,1,0,11,10,9,4,7,6],
    [7,5,3,2,12,1,0,11,10,8,4,9,6],
    [7,5,3,2,11,1,10,0,9,8,4,6],
    [8,5,3,2,12,1,11,0,10,9,4,7,6],
    [7,5,3,2,12,1,11,0,10,8,4,9,6],
    [7,5,2,1,11,0,10,9,8,3,6,4],
    [7,4,2,1,11,0,10,9,8,3,6,5],
    [7,4,2,1,11,0,10,9,8,3,5,6],
    [6,4,2,1,11,0,10,9,8,3,5,7],
    [6,4,2,1,11,0,10,9,7,3,8,5]]) [6,4,2,1,10,0,9,8,7,3,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
