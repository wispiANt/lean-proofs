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
theorem pay9_0654 : Word.endCheck 9 11 9 (Word.listed [[11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10],
    [12,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,11],
    [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10]]) [10,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,9] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 414
theorem pay9_0655 : ((Word.positions 9 [10,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,9]).take 19).all (Word.firstInsertion 9 11 9 (Word.listed [[11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10],
    [12,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,11],
    [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10]]) [10,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 17
theorem pay9_0656 : ((Word.positions 9 [10,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,9]).drop 19).all (Word.firstInsertion 9 11 9 (Word.listed [[11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10],
    [12,9,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,10,8,11],
    [11,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,9,10]]) [10,7,6,5,4,3,2,1,18,0,17,16,15,14,13,12,11,8,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0657 : Word.endCheck 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 407
theorem pay9_0658 : ((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10]).take 2).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 372
theorem pay9_0659 : (((Word.positions 10 [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10]).drop 2).take 10).all (Word.firstInsertion 9 11 10 (terminal 9) [11,8,7,6,5,4,3,2,19,1,0,18,17,16,15,14,13,12,9,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
