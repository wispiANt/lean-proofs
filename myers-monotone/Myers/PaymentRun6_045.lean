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

-- Estimated work 420
theorem pay6_0270 : Group ([[5,4,3,2,1,10,0,9,8,7,6]] : List (List ℕ)) (run 6 8 5 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 56
theorem pay6_0271 : Group ([[6,4,3,2,1,11,0,10,9,8,7,5]] : List (List ℕ)) (Word.level 6 5 (Word.maxSize 6 6) 8 (Word.listed [[6,4,3,2,1,11,0,10,9,8,7,5],
    [7,5,4,2,1,12,0,11,10,9,8,3,6],
    [7,5,3,2,1,12,0,11,10,9,8,4,6],
    [7,4,3,2,1,12,0,11,10,9,8,5,6],
    [6,4,3,2,1,12,0,11,10,9,8,5,7],
    [6,4,3,2,1,12,0,11,10,9,7,8,5]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0272 : Word.endCheck 6 8 6 (Word.listed [[8,5,4,3,2,13,1,0,12,11,10,9,7,6]]) [6,4,3,2,1,11,0,10,9,8,7,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 411
theorem pay6_0273 : ((Word.positions 6 [6,4,3,2,1,11,0,10,9,8,7,5]).take 10).all (Word.firstInsertion 6 8 6 (Word.listed [[8,5,4,3,2,13,1,0,12,11,10,9,7,6]]) [6,4,3,2,1,11,0,10,9,8,7,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 40
theorem pay6_0274 : ((Word.positions 6 [6,4,3,2,1,11,0,10,9,8,7,5]).drop 10).all (Word.firstInsertion 6 8 6 (Word.listed [[8,5,4,3,2,13,1,0,12,11,10,9,7,6]]) [6,4,3,2,1,11,0,10,9,8,7,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0275 : Word.endCheck 6 8 7 (terminal 6) [8,5,4,3,2,13,1,0,12,11,10,9,7,6] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

end Myers.Payment
