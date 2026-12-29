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

-- Estimated work 120
theorem pay5_0762 : Group ([[6,4,3,2,1,13,12,0,11,10,8,9,7,5],
    [5,4,3,2,1,13,12,0,11,10,8,9,7,6],
    [5,4,3,2,1,13,12,0,11,10,8,9,6,7]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 172
theorem pay5_0763 : Group ([[5,4,3,2,1,12,11,0,10,8,7,9,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 1
theorem pay5_0764 : Word.endCheck 5 14 6 (terminal 5) [5,4,3,2,1,11,10,9,0,8,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 404
theorem pay5_0765 : ((Word.positions 6 [5,4,3,2,1,11,10,9,0,8,7,6]).take 10).all (Word.firstInsertion 5 14 6 (terminal 5) [5,4,3,2,1,11,10,9,0,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 82
theorem pay5_0766 : ((Word.positions 6 [5,4,3,2,1,11,10,9,0,8,7,6]).drop 10).all (Word.firstInsertion 5 14 6 (terminal 5) [5,4,3,2,1,11,10,9,0,8,7,6]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 248
theorem pay5_0767 : Group ([[6,5,4,2,1,12,11,10,0,9,8,3,7],
    [6,5,3,2,1,12,11,10,0,9,8,4,7]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
