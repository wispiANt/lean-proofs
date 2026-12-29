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

-- Estimated work 1
theorem pay4_0264 : Word.endCheck 4 8 5 (terminal 4) [4,3,2,1,9,8,0,7,6,5] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 391
theorem pay4_0265 : ((Word.positions 5 [4,3,2,1,9,8,0,7,6,5]).take 8).all (Word.firstInsertion 4 8 5 (terminal 4) [4,3,2,1,9,8,0,7,6,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 116
theorem pay4_0266 : ((Word.positions 5 [4,3,2,1,9,8,0,7,6,5]).drop 8).all (Word.firstInsertion 4 8 5 (terminal 4) [4,3,2,1,9,8,0,7,6,5]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 146
theorem pay4_0267 : Group ([[5,4,3,1,10,9,0,8,7,2,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 391
theorem pay4_0268 : Group ([[5,4,2,1,10,9,0,8,7,3,6]] : List (List ℕ)) (run 4 8 5 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 354
theorem pay4_0269 : Group ([[5,3,2,1,10,9,0,8,7,6,4]] : List (List ℕ)) (Word.level 4 5 (Word.maxSize 4 6) 8 (Word.listed [[6,4,3,2,11,10,1,0,9,8,7,5],
    [7,5,3,2,12,11,1,0,10,9,8,4,6],
    [7,4,3,2,12,11,1,0,10,9,8,5,6],
    [6,4,3,2,12,11,1,0,10,9,8,5,7]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
