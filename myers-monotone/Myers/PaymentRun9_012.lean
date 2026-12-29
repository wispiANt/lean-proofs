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
theorem pay9_0072 : Word.endCheck 9 11 8 (Word.listed []) [8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 402
theorem pay9_0073 : ((Word.positions 8 [8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7]).take 9).all (Word.firstInsertion 9 11 8 (Word.listed []) [8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 160
theorem pay9_0074 : ((Word.positions 8 [8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7]).drop 9).all (Word.firstInsertion 9 11 8 (Word.listed []) [8,6,5,4,3,2,1,0,15,14,13,12,11,10,9,7]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0075 : Word.endCheck 9 11 8 (Word.listed [[11,8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,10,9],
    [11,8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,10,9],
    [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8],
    [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,10],
    [10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,9,11,8],
    [10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,9],
    [9,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,10]]) [9,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 394
theorem pay9_0076 : ((Word.positions 8 [9,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,8]).take 16).all (Word.firstInsertion 9 11 8 (Word.listed [[11,8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,10,9],
    [11,8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,10,9],
    [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8],
    [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,10],
    [10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,9,11,8],
    [10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,9],
    [9,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,10]]) [9,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 116
theorem pay9_0077 : ((Word.positions 8 [9,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,8]).drop 16).all (Word.firstInsertion 9 11 8 (Word.listed [[11,8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,10,9],
    [11,8,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,10,9],
    [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,9,8],
    [10,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,9],
    [9,7,6,5,4,3,2,1,0,17,16,15,14,13,12,11,8,10],
    [10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,9,11,8],
    [10,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,9],
    [9,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,8,11,10]]) [9,7,6,5,4,3,2,1,0,16,15,14,13,12,11,10,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
