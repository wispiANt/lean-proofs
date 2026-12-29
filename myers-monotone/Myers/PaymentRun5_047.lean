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

-- Estimated work 388
theorem pay5_0282 : Group ([[7,5,3,2,1,11,10,0,9,8,4,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 273
theorem pay5_0283 : Group ([[8,5,3,2,1,12,11,0,10,9,4,7,6],
    [7,4,2,1,0,11,10,9,8,3,6,5]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 250
theorem pay5_0284 : Group ([[7,4,2,1,0,11,10,9,8,3,5,6],
    [6,4,2,1,0,11,10,9,8,3,5,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 272
theorem pay5_0285 : Group ([[6,3,2,1,0,10,9,8,7,4,5]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[7,4,3,2,1,11,10,0,9,8,5,6],
    [8,5,4,2,1,12,11,0,10,9,6,3,7],
    [8,5,3,2,1,12,11,0,10,9,6,4,7],
    [7,4,3,2,1,12,11,0,10,8,5,9,6],
    [7,4,3,2,1,11,10,9,0,8,5,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay5_0286 : Word.endCheck 5 14 6 (terminal 5) [7,4,3,2,1,11,10,0,9,8,5,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 385
theorem pay5_0287 : ((Word.positions 6 [7,4,3,2,1,11,10,0,9,8,5,6]).take 4).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,1,11,10,0,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

end Myers.Payment
