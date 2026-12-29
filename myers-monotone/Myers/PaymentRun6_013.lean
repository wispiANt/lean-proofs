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
theorem pay6_0078 : Group ([[10,6,5,4,3,2,15,1,0,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,15,1,0,14,13,12,11,9,7,8]] : List (List ℕ)) (run 6 8 8 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0079 : Word.endCheck 6 8 7 (terminal 6) [8,5,4,3,2,1,13,0,12,11,10,9,6,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq]
  decide +kernel

-- Estimated work 368
theorem pay6_0080 : ((Word.positions 7 [8,5,4,3,2,1,13,0,12,11,10,9,6,7]).take 3).all (Word.firstInsertion 6 8 7 (terminal 6) [8,5,4,3,2,1,13,0,12,11,10,9,6,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 363
theorem pay6_0081 : (((Word.positions 7 [8,5,4,3,2,1,13,0,12,11,10,9,6,7]).drop 3).take 10).all (Word.firstInsertion 6 8 7 (terminal 6) [8,5,4,3,2,1,13,0,12,11,10,9,6,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 138
theorem pay6_0082 : (((Word.positions 7 [8,5,4,3,2,1,13,0,12,11,10,9,6,7]).drop 3).drop 10).all (Word.firstInsertion 6 8 7 (terminal 6) [8,5,4,3,2,1,13,0,12,11,10,9,6,7]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq]
  decide +kernel

-- Estimated work 361
theorem pay6_0083 : Group ([[7,5,4,3,2,1,13,0,12,11,10,9,6,8]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

end Myers.Payment
