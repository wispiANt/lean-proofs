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

-- Estimated work 388
theorem pay9_0048 : Group ([[9,6,5,4,3,2,1,0,16,15,14,13,12,11,7,10,8],
    [8,6,5,4,3,2,1,0,16,15,14,13,12,11,7,10,9]] : List (List ℕ)) (run 9 11 8 3) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 258
theorem pay9_0049 : Group ([[8,6,5,4,3,2,1,14,0,13,12,11,10,9,7]] : List (List ℕ)) (Word.level 9 7 (Word.maxSize 9 8) 11 (Word.listed [[9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7],
    [9,6,5,4,3,2,1,15,0,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,15,0,14,13,12,11,10,7,9],
    [9,6,5,4,3,2,1,16,0,15,14,13,12,11,8,10,7],
    [9,6,5,4,3,2,1,16,0,15,14,13,12,11,7,10,8],
    [8,6,5,4,3,2,1,16,0,15,14,13,12,11,7,10,9]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0050 : Word.endCheck 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 381
theorem pay9_0051 : ((Word.positions 8 [9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7]).take 3).all (Word.firstInsertion 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 406
theorem pay9_0052 : (((Word.positions 8 [9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7]).drop 3).take 12).all (Word.firstInsertion 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 129
theorem pay9_0053 : (((Word.positions 8 [9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7]).drop 3).drop 12).all (Word.firstInsertion 9 11 8 (Word.listed []) [9,6,5,4,3,2,1,15,0,14,13,12,11,10,8,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
