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

-- Estimated work 48
theorem pay9_0042 : (((Word.positions 8 [9,6,5,4,3,2,1,0,15,14,13,12,11,10,8,7]).drop 7).drop 9).all (Word.firstInsertion 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,0,15,14,13,12,11,10,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0043 : Word.endCheck 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,0,15,14,13,12,11,10,7,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 401
theorem pay9_0044 : ((Word.positions 8 [9,6,5,4,3,2,1,0,15,14,13,12,11,10,7,8]).take 9).all (Word.firstInsertion 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,0,15,14,13,12,11,10,7,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 267
theorem pay9_0045 : ((Word.positions 8 [9,6,5,4,3,2,1,0,15,14,13,12,11,10,7,8]).drop 9).all (Word.firstInsertion 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,0,15,14,13,12,11,10,7,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 257
theorem pay9_0046 : Group ([[8,6,5,4,3,2,1,0,15,14,13,12,11,10,7,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 176
theorem pay9_0047 : Group ([[9,6,5,4,3,2,1,0,16,15,14,13,12,11,8,10,7]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
