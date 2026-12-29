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

-- Estimated work 258
theorem pay6_0036 : Group ([[4,3,2,1,0,9,8,7,6,5]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 139
theorem pay6_0037 : Group ([[5,4,3,2,1,0,10,9,8,7,6]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[7,6,4,3,2,1,0,12,11,10,9,8,5],
    [7,6,4,3,2,1,12,0,11,10,9,8,5],
    [6,5,3,2,1,0,11,10,9,8,7,4],
    [7,6,3,2,1,0,12,11,10,9,8,4,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 313
theorem pay6_0038 : Group ([[7,6,4,3,2,1,0,12,11,10,9,8,5],
    [7,6,4,3,2,1,12,0,11,10,9,8,5],
    [6,5,3,2,1,0,11,10,9,8,7,4]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 167
theorem pay6_0039 : Group ([[7,6,3,2,1,0,12,11,10,9,8,4,5]] : List (List ℕ)) (run 6 8 6 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 88
theorem pay6_0040 : Group ([[6,4,3,2,1,0,11,10,9,8,7,5]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[6,4,3,2,1,0,11,10,9,8,7,5],
    [7,5,4,3,2,1,0,12,11,10,9,8,6],
    [8,6,4,3,2,1,0,13,12,11,10,9,5,7],
    [7,5,4,3,2,1,12,0,11,10,9,8,6],
    [8,6,4,3,2,1,13,0,12,11,10,9,5,7],
    [7,5,4,2,1,0,12,11,10,9,8,3,6],
    [7,5,3,2,1,0,12,11,10,9,8,4,6],
    [7,4,3,2,1,0,12,11,10,9,8,5,6],
    [6,4,3,2,1,0,12,11,10,9,8,5,7],
    [6,4,3,2,1,0,12,11,10,9,7,8,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0041 : Word.endCheck 6 8 6 (Word.listed [[8,5,4,3,2,1,13,12,0,11,10,9,7,6]]) [6,4,3,2,1,0,11,10,9,8,7,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
