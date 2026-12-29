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

-- Estimated work 41
theorem pay7_0144 : Group ([[4,2,1,7,0,6,5,3]] : List (List ℕ)) (Word.level 7 3 (Word.maxSize 7 4) 3 (Word.listed [[4,2,1,7,0,6,5,3],
    [5,3,1,8,0,7,6,2,4],
    [5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 298
theorem pay7_0145 : Group ([[4,2,1,7,0,6,5,3],
    [5,3,1,8,0,7,6,2,4]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 275
theorem pay7_0146 : Group ([[5,2,1,8,0,7,6,3,4],
    [4,2,1,8,0,7,6,3,5]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 41
theorem pay7_0147 : Group ([[3,2,1,7,0,6,5,4]] : List (List ℕ)) (Word.level 7 3 (Word.maxSize 7 4) 3 (Word.listed [[3,2,1,7,0,6,5,4],
    [4,3,1,8,0,7,6,2,5],
    [4,2,1,8,0,7,6,5,3],
    [3,2,1,8,0,7,6,5,4]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 316
theorem pay7_0148 : Group ([[3,2,1,7,0,6,5,4],
    [4,3,1,8,0,7,6,2,5]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 345
theorem pay7_0149 : Group ([[4,2,1,8,0,7,6,5,3],
    [3,2,1,8,0,7,6,5,4]] : List (List ℕ)) (run 7 3 4 5) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
