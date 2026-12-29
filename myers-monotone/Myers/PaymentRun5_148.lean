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

-- Estimated work 1
theorem pay5_0888 : Word.endCheck 5 14 6 (Word.listed [[8,5,4,3,13,2,12,1,0,11,10,9,7,6]]) [6,4,3,2,11,1,10,0,9,8,7,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 411
theorem pay5_0889 : ((Word.positions 6 [6,4,3,2,11,1,10,0,9,8,7,5]).take 9).all (Word.firstInsertion 5 14 6 (Word.listed [[8,5,4,3,13,2,12,1,0,11,10,9,7,6]]) [6,4,3,2,11,1,10,0,9,8,7,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 130
theorem pay5_0890 : ((Word.positions 6 [6,4,3,2,11,1,10,0,9,8,7,5]).drop 9).all (Word.firstInsertion 5 14 6 (Word.listed [[8,5,4,3,13,2,12,1,0,11,10,9,7,6]]) [6,4,3,2,11,1,10,0,9,8,7,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 40
theorem pay5_0891 : Group ([[8,5,4,3,13,2,12,1,0,11,10,9,7,6]] : List (List ℕ)) (run 5 14 7 0) := by
  constructor
  simp only [run, terminal_thin]
  decide +kernel

-- Estimated work 171
theorem pay5_0892 : Group ([[7,5,4,2,12,1,11,0,10,9,8,3,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 381
theorem pay5_0893 : Group ([[7,5,3,2,12,1,11,0,10,9,8,4,6]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

end Myers.Payment
