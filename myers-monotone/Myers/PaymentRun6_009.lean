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

-- Estimated work 280
theorem pay6_0054 : Group ([[10,7,5,4,3,2,1,15,0,14,13,12,11,9,8,6],
    [10,6,5,4,3,2,1,15,0,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,1,15,0,14,13,12,11,9,7,8],
    [10,6,5,4,3,2,1,15,0,14,13,12,11,8,7,9],
    [9,6,5,4,3,2,1,15,0,14,13,12,11,8,7,10],
    [10,6,5,4,3,2,1,16,0,15,14,13,12,9,8,11,7],
    [10,6,5,4,3,2,1,16,0,15,14,13,12,9,7,11,8]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 402
theorem pay6_0055 : Group ([[9,6,5,4,3,2,1,14,0,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,14,0,13,12,11,10,7,9],
    [9,6,5,4,3,2,1,15,0,14,13,12,11,8,10,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 374
theorem pay6_0056 : Group ([[8,6,4,3,2,1,0,13,12,11,10,9,7,5],
    [9,6,4,3,2,1,0,14,13,12,11,10,8,5,7]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 341
theorem pay6_0057 : Group ([[9,6,4,3,2,1,0,14,13,12,11,10,7,5,8],
    [8,6,4,3,2,1,0,14,13,12,11,10,7,5,9]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0058 : Word.endCheck 6 8 7 (Word.listed [[10,6,5,4,3,2,1,15,14,0,13,12,11,9,8,7],
    [10,6,5,4,3,2,1,15,14,0,13,12,11,9,7,8]]) [8,5,4,3,2,1,0,13,12,11,10,9,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 408
theorem pay6_0059 : ((Word.positions 7 [8,5,4,3,2,1,0,13,12,11,10,9,7,6]).take 6).all (Word.firstInsertion 6 8 7 (Word.listed [[10,6,5,4,3,2,1,15,14,0,13,12,11,9,8,7],
    [10,6,5,4,3,2,1,15,14,0,13,12,11,9,7,8]]) [8,5,4,3,2,1,0,13,12,11,10,9,7,6]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
