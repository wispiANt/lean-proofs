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

-- Estimated work 297
theorem pay5_0294 : Group ([[5,3,2,1,0,10,9,8,7,4,6]] : List (List ℕ)) (Word.level 5 5 (Word.maxSize 5 6) 14 (Word.listed [[6,4,3,2,1,11,10,0,9,8,5,7],
    [7,5,4,2,1,12,11,0,10,9,6,3,8],
    [7,5,3,2,1,12,11,0,10,9,6,4,8],
    [7,4,3,2,1,12,11,0,10,9,6,8,5],
    [7,4,3,2,1,12,11,0,10,9,5,8,6],
    [6,4,3,2,1,12,11,0,10,9,5,8,7],
    [6,4,3,2,1,12,11,0,10,8,5,9,7],
    [6,4,3,2,1,11,10,9,0,8,5,7],
    [7,4,3,2,1,12,11,10,0,9,6,8,5],
    [7,4,3,2,1,12,11,10,0,9,5,8,6],
    [6,4,3,2,1,12,11,10,0,9,5,8,7],
    [6,3,2,1,0,11,10,9,8,4,7,5],
    [5,3,2,1,0,11,10,9,8,4,7,6]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay5_0295 : Word.endCheck 5 14 6 (terminal 5) [6,4,3,2,1,11,10,0,9,8,5,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_thin]
  decide +kernel

-- Estimated work 399
theorem pay5_0296 : ((Word.positions 6 [6,4,3,2,1,11,10,0,9,8,5,7]).take 12).all (Word.firstInsertion 5 14 6 (terminal 5) [6,4,3,2,1,11,10,0,9,8,5,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 26
theorem pay5_0297 : ((Word.positions 6 [6,4,3,2,1,11,10,0,9,8,5,7]).drop 12).all (Word.firstInsertion 5 14 6 (terminal 5) [6,4,3,2,1,11,10,0,9,8,5,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_thin]
  decide +kernel

-- Estimated work 353
theorem pay5_0298 : Group ([[7,5,4,2,1,12,11,0,10,9,6,3,8],
    [7,5,3,2,1,12,11,0,10,9,6,4,8]] : List (List ℕ)) (run 5 14 6 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_thin]
  decide +kernel

-- Estimated work 337
theorem pay5_0299 : Group ([[7,4,3,2,1,12,11,0,10,9,6,8,5]] : List (List ℕ)) (Word.level 5 6 (Word.maxSize 5 7) 14 (Word.listed [[8,5,3,2,1,13,12,0,11,10,7,9,4,6],
    [8,4,3,2,1,13,12,0,11,10,7,9,5,6],
    [8,4,3,2,1,13,12,0,11,10,6,9,5,7],
    [7,4,3,2,1,13,12,0,11,10,6,9,5,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
