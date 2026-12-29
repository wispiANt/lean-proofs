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

-- Estimated work 136
theorem pay4_0108 : Group ([[6,4,3,2,1,11,0,10,9,7,8,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 331
theorem pay4_0109 : Group ([[6,4,3,1,0,10,9,8,7,2,5]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 411
theorem pay4_0110 : Group ([[6,4,2,1,0,10,9,8,7,3,5]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[6,4,2,1,0,10,9,8,7,3,5],
    [7,5,3,2,1,11,10,0,9,8,4,6],
    [8,6,3,2,1,12,11,0,10,9,5,4,7],
    [8,5,3,2,1,12,11,0,10,9,4,7,6],
    [7,5,3,2,1,12,11,0,10,8,4,9,6],
    [7,5,3,2,1,11,10,9,0,8,4,6],
    [8,5,3,2,1,12,11,10,0,9,4,7,6],
    [7,5,2,1,0,11,10,9,8,3,6,4],
    [7,4,2,1,0,11,10,9,8,3,6,5],
    [7,4,2,1,0,11,10,9,8,3,5,6],
    [6,4,2,1,0,11,10,9,8,3,5,7],
    [6,4,2,1,0,11,10,9,7,3,8,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0111 : Group ([[6,4,2,1,0,10,9,8,7,3,5],
    [7,5,3,2,1,11,10,0,9,8,4,6],
    [8,6,3,2,1,12,11,0,10,9,5,4,7],
    [8,5,3,2,1,12,11,0,10,9,4,7,6],
    [7,5,3,2,1,12,11,0,10,8,4,9,6],
    [7,5,3,2,1,11,10,9,0,8,4,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay4_0112 : Group ([[8,5,3,2,1,12,11,10,0,9,4,7,6],
    [7,5,2,1,0,11,10,9,8,3,6,4],
    [7,4,2,1,0,11,10,9,8,3,6,5],
    [7,4,2,1,0,11,10,9,8,3,5,6],
    [6,4,2,1,0,11,10,9,8,3,5,7],
    [6,4,2,1,0,11,10,9,7,3,8,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0113 : Word.endCheck 4 8 5 (Word.listed [[6,3,2,1,0,10,9,8,7,4,5],
    [7,4,3,2,1,11,10,0,9,8,5,6],
    [8,5,4,2,1,12,11,0,10,9,6,3,7],
    [8,5,3,2,1,12,11,0,10,9,6,4,7],
    [7,4,3,2,1,12,11,0,10,8,5,9,6],
    [7,4,3,2,1,11,10,9,0,8,5,6],
    [8,5,4,2,1,12,11,10,0,9,6,3,7],
    [8,5,3,2,1,12,11,10,0,9,6,4,7],
    [7,4,3,2,1,12,11,10,0,8,5,9,6],
    [7,4,3,1,0,11,10,9,8,5,2,6],
    [7,4,2,1,0,11,10,9,8,5,3,6],
    [7,3,2,1,0,11,10,9,8,5,4,6],
    [7,3,2,1,0,11,10,9,8,4,6,5],
    [7,3,2,1,0,11,10,9,8,4,5,6],
    [6,3,2,1,0,11,10,9,8,4,5,7],
    [6,3,2,1,0,11,10,9,7,4,8,5],
    [6,3,2,1,0,11,10,8,7,4,9,5]]) [6,3,2,1,0,10,9,8,7,4,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
