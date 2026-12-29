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

-- Estimated work 225
theorem pay9_0810 : Group ([[8,7,6,4,3,2,1,16,0,15,14,13,12,11,10,5,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 387
theorem pay9_0811 : Group ([[8,7,5,4,3,2,1,16,0,15,14,13,12,11,10,6,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0812 : Word.endCheck 9 11 8 (Word.listed [[9,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,10]]) [8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 420
theorem pay9_0813 : ((Word.positions 8 [8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,7]).take 17).all (Word.firstInsertion 9 11 8 (Word.listed [[9,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,10]]) [8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 16
theorem pay9_0814 : ((Word.positions 8 [8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,7]).drop 17).all (Word.firstInsertion 9 11 8 (Word.listed [[9,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,8],
    [10,8,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,7,9],
    [10,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,18,1,0,17,16,15,14,13,12,11,8,10]]) [8,6,5,4,3,2,1,16,0,15,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0815 : Word.endCheck 9 11 9 (Word.listed []) [9,7,6,5,4,3,2,17,1,0,16,15,14,13,12,11,10,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

end Myers.Payment
