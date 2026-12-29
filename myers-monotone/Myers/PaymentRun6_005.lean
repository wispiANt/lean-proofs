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

-- Estimated work 30
theorem pay6_0030 : ((Word.positions 6 [7,4,3,2,1,11,0,10,9,8,5,6]).drop 12).all (Word.firstInsertion 6 8 6 (Word.listed []) [7,4,3,2,1,11,0,10,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 320
theorem pay6_0031 : Group ([[6,4,3,2,1,11,0,10,9,8,5,7],
    [7,4,3,2,1,12,0,11,10,9,6,8,5]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 298
theorem pay6_0032 : Group ([[7,4,3,2,1,12,0,11,10,9,5,8,6],
    [6,4,3,2,1,12,0,11,10,9,5,8,7]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 316
theorem pay6_0033 : Group ([[6,4,2,1,0,10,9,8,7,3,5],
    [6,3,2,1,0,10,9,8,7,4,5]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 214
theorem pay6_0034 : Group ([[5,3,2,1,0,10,9,8,7,4,6]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 68
theorem pay6_0035 : Group ([[4,3,2,1,0,9,8,7,6,5]] : List (List ℕ)) (Word.level 6 4 (Word.maxSize 6 5) 8 (Word.listed [[4,3,2,1,0,9,8,7,6,5],
    [5,4,3,2,1,0,10,9,8,7,6],
    [6,4,3,2,1,0,11,10,9,8,7,5],
    [5,4,3,2,1,0,11,10,9,8,7,6],
    [5,4,3,2,1,10,0,9,8,7,6],
    [6,4,3,2,1,11,0,10,9,8,7,5],
    [5,4,3,2,1,11,0,10,9,8,7,6],
    [5,4,2,1,0,10,9,8,7,3,6],
    [5,3,2,1,0,10,9,8,7,6,4],
    [4,3,2,1,0,10,9,8,7,6,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
