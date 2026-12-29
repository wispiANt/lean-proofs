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

-- Estimated work 311
theorem pay5_0804 : Group ([[8,5,3,2,12,1,0,11,10,9,6,4,7],
    [7,4,3,2,12,1,0,11,10,8,5,9,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0805 : Word.endCheck 5 14 6 (terminal 5) [7,4,3,2,11,1,10,0,9,8,5,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 386
theorem pay5_0806 : ((Word.positions 6 [7,4,3,2,11,1,10,0,9,8,5,6]).take 9).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,11,1,10,0,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 311
theorem pay5_0807 : ((Word.positions 6 [7,4,3,2,11,1,10,0,9,8,5,6]).drop 9).all (Word.firstInsertion 5 14 6 (terminal 5) [7,4,3,2,11,1,10,0,9,8,5,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 107
theorem pay5_0808 : Group ([[8,5,3,2,12,1,11,0,10,9,6,4,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 370
theorem pay5_0809 : Group ([[5,3,2,1,10,0,9,8,7,4,6]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[6,4,3,2,11,1,0,10,9,8,5,7],
    [7,5,4,2,12,1,0,11,10,9,6,3,8],
    [7,5,3,2,12,1,0,11,10,9,6,4,8],
    [7,4,3,2,12,1,0,11,10,9,6,8,5],
    [7,4,3,2,12,1,0,11,10,9,5,8,6],
    [6,4,3,2,12,1,0,11,10,9,5,8,7],
    [6,4,3,2,12,1,0,11,10,8,5,9,7],
    [6,4,3,2,11,1,10,0,9,8,5,7],
    [7,5,3,2,12,1,11,0,10,9,6,4,8],
    [7,4,3,2,12,1,11,0,10,9,6,8,5],
    [7,4,3,2,12,1,11,0,10,9,5,8,6],
    [6,4,3,2,12,1,11,0,10,9,5,8,7],
    [6,3,2,1,11,0,10,9,8,4,7,5],
    [5,3,2,1,11,0,10,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
