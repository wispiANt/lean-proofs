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

-- Estimated work 80
theorem pay4_0318 : Group ([[6,5,3,11,2,1,0,10,9,8,7,4],
    [7,6,3,12,2,1,0,11,10,9,8,4,5]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 182
theorem pay4_0319 : Group ([[5,4,3,10,1,0,9,8,7,2,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 377
theorem pay4_0320 : Group ([[5,4,2,10,1,0,9,8,7,3,6]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[6,4,2,11,1,0,10,9,8,3,7,5],
    [5,4,2,11,1,0,10,9,8,3,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 80
theorem pay4_0321 : Group ([[6,4,2,11,1,0,10,9,8,3,7,5],
    [5,4,2,11,1,0,10,9,8,3,7,6]] : List (List ℕ)) (run 4 8 6 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay4_0322 : Word.endCheck 4 8 5 (Word.listed [[6,4,3,11,2,1,0,10,9,8,7,5],
    [7,5,4,12,2,1,0,11,10,9,8,3,6],
    [7,5,3,12,2,1,0,11,10,9,8,4,6],
    [7,4,3,12,2,1,0,11,10,9,8,5,6],
    [6,4,3,12,2,1,0,11,10,9,8,5,7],
    [6,4,3,12,2,1,0,11,10,9,7,8,5],
    [6,4,3,11,2,1,10,0,9,8,7,5],
    [7,5,3,12,2,1,11,0,10,9,8,4,6],
    [7,4,3,12,2,1,11,0,10,9,8,5,6],
    [6,4,3,12,2,1,11,0,10,9,8,5,7]]) [5,3,2,10,1,0,9,8,7,6,4] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 385
theorem pay4_0323 : ((Word.positions 5 [5,3,2,10,1,0,9,8,7,6,4]).take 13).all (Word.firstInsertion 4 8 5 (Word.listed [[6,4,3,11,2,1,0,10,9,8,7,5],
    [7,5,4,12,2,1,0,11,10,9,8,3,6],
    [7,5,3,12,2,1,0,11,10,9,8,4,6],
    [7,4,3,12,2,1,0,11,10,9,8,5,6],
    [6,4,3,12,2,1,0,11,10,9,8,5,7],
    [6,4,3,12,2,1,0,11,10,9,7,8,5],
    [6,4,3,11,2,1,10,0,9,8,7,5],
    [7,5,3,12,2,1,11,0,10,9,8,4,6],
    [7,4,3,12,2,1,11,0,10,9,8,5,6],
    [6,4,3,12,2,1,11,0,10,9,8,5,7]]) [5,3,2,10,1,0,9,8,7,6,4]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
