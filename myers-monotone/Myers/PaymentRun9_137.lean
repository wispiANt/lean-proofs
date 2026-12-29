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

-- Estimated work 415
theorem pay9_0822 : ((Word.positions 8 [7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,8]).take 17).all (Word.firstInsertion 9 11 8 (Word.listed [[8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9],
    [9,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,9]]) [7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 16
theorem pay9_0823 : ((Word.positions 8 [7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,8]).drop 17).all (Word.firstInsertion 9 11 8 (Word.listed [[8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9],
    [9,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,10],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,8],
    [8,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,10,9]]) [7,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0824 : Word.endCheck 9 11 9 (Word.listed []) [8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 366
theorem pay9_0825 : ((Word.positions 9 [8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9]).take 3).all (Word.firstInsertion 9 11 9 (Word.listed []) [8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 269
theorem pay9_0826 : ((Word.positions 9 [8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9]).drop 3).all (Word.firstInsertion 9 11 9 (Word.listed []) [8,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 316
theorem pay9_0827 : Group ([[9,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,10]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
