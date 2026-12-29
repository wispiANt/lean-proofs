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
theorem pay9_0798 : Word.endCheck 9 11 8 (Word.listed []) [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 393
theorem pay9_0799 : ((Word.positions 8 [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]).take 3).all (Word.firstInsertion 9 11 8 (Word.listed []) [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 295
theorem pay9_0800 : ((Word.positions 8 [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]).drop 3).all (Word.firstInsertion 9 11 8 (Word.listed []) [8,6,5,4,3,2,1,15,0,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 224
theorem pay9_0801 : Group ([[9,7,6,4,3,2,1,16,0,15,14,13,12,11,10,5,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 347
theorem pay9_0802 : Group ([[9,7,5,4,3,2,1,16,0,15,14,13,12,11,10,6,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 336
theorem pay9_0803 : Group ([[9,6,5,4,3,2,1,16,0,15,14,13,12,11,10,7,8]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
