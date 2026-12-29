module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentThin

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 240
theorem pay5_0864 : Group ([[7,5,4,3,13,2,1,12,11,0,10,8,6,9],
    [8,6,4,3,14,2,1,13,12,0,11,9,7,10,5],
    [8,5,4,3,14,2,1,13,12,0,11,9,7,10,6],
    [8,6,4,2,13,1,0,12,11,10,9,7,3,5],
    [8,5,4,2,13,1,0,12,11,10,9,7,3,6],
    [7,5,4,2,13,1,0,12,11,10,8,6,3,9]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 200
theorem pay5_0865 : Group ([[7,5,3,2,12,1,0,11,10,9,8,6,4],
    [8,6,3,2,13,1,0,12,11,10,9,7,4,5],
    [8,5,3,2,13,1,0,12,11,10,9,7,4,6],
    [7,5,3,2,13,1,0,12,11,10,8,6,4,9],
    [7,4,3,2,12,1,0,11,10,9,8,6,5]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 240
theorem pay5_0866 : Group ([[8,4,3,2,13,1,0,12,11,10,9,7,5,6],
    [6,4,3,2,12,1,0,11,10,9,7,5,8],
    [7,5,3,2,13,1,0,12,11,10,8,6,9,4],
    [7,4,3,2,13,1,0,12,11,10,8,6,9,5],
    [6,4,3,2,13,1,0,12,11,10,7,5,9,8],
    [7,4,3,2,13,1,0,12,11,9,8,6,10,5]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 319
theorem pay5_0867 : Group ([[7,5,4,2,12,1,0,11,10,9,8,3,6]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[9,6,5,3,14,2,1,0,13,12,11,10,4,8,7],
    [8,6,4,2,13,1,0,12,11,10,9,3,7,5],
    [8,5,4,2,13,1,0,12,11,10,9,3,7,6],
    [8,5,4,2,13,1,0,12,11,10,9,3,6,7],
    [7,5,4,2,13,1,0,12,11,10,9,3,6,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 200
theorem pay5_0868 : Group ([[9,6,5,3,14,2,1,0,13,12,11,10,4,8,7],
    [8,6,4,2,13,1,0,12,11,10,9,3,7,5],
    [8,5,4,2,13,1,0,12,11,10,9,3,7,6],
    [8,5,4,2,13,1,0,12,11,10,9,3,6,7],
    [7,5,4,2,13,1,0,12,11,10,9,3,6,8]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0869 : Word.endCheck 5 14 6 (Word.listed [[7,5,3,2,12,1,0,11,10,9,8,4,6],
    [8,6,4,3,13,2,1,0,12,11,10,9,5,7],
    [9,7,5,3,14,2,1,0,13,12,11,10,6,4,8],
    [9,7,4,3,14,2,1,0,13,12,11,10,6,5,8],
    [9,6,4,3,14,2,1,0,13,12,11,10,5,8,7],
    [8,6,4,3,14,2,1,0,13,12,11,9,5,10,7],
    [8,6,4,3,13,2,1,12,0,11,10,9,5,7],
    [9,7,4,3,14,2,1,13,0,12,11,10,6,5,8],
    [9,6,4,3,14,2,1,13,0,12,11,10,5,8,7],
    [8,6,4,3,14,2,1,13,0,12,11,9,5,10,7],
    [8,6,4,3,13,2,1,12,11,0,10,9,5,7],
    [9,6,4,3,14,2,1,13,12,0,11,10,5,8,7],
    [8,6,3,2,13,1,0,12,11,10,9,4,7,5],
    [8,5,3,2,13,1,0,12,11,10,9,4,7,6],
    [8,5,3,2,13,1,0,12,11,10,9,4,6,7],
    [7,5,3,2,13,1,0,12,11,10,9,4,6,8],
    [7,5,3,2,13,1,0,12,11,10,8,4,9,6]]) [7,5,3,2,12,1,0,11,10,9,8,4,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
