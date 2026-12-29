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

-- Estimated work 378
theorem pay9_0096 : (((Word.positions 9 [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8]).drop 2).take 9).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 335
theorem pay9_0097 : (((Word.positions 9 [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8]).drop 2).drop 9).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0098 : Word.endCheck 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 335
theorem pay9_0099 : ((Word.positions 9 [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9]).take 2).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 413
theorem pay9_0100 : (((Word.positions 9 [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9]).drop 2).take 10).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 280
theorem pay9_0101 : (((Word.positions 9 [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9]).drop 2).drop 10).all (Word.firstInsertion 9 11 9 (Word.listed []) [10,7,6,5,4,3,2,1,17,0,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
