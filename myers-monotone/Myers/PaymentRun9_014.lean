module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.WordWalk
public import Myers.WordFront
public import Myers.WordScan
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 1
theorem pay9_0084 : Word.endCheck 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 419
theorem pay9_0085 : ((Word.positions 9 [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9]).take 8).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 418
theorem pay9_0086 : (((Word.positions 9 [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9]).drop 8).take 8).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 71
theorem pay9_0087 : (((Word.positions 9 [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9]).drop 8).drop 8).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 318
theorem pay9_0088 : Group ([[9,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,10]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 207
theorem pay9_0089 : Group ([[10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,9,11,8]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
