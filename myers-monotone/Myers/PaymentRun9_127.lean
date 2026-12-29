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

-- Estimated work 200
theorem pay9_0762 : Group ([[11,10,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,13,9,12],
    [11,9,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,13,12,10],
    [10,9,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,13,12,11],
    [10,9,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,14,12,13,11],
    [10,9,8,7,6,5,4,3,22,2,1,21,0,20,19,18,17,16,15,13,12,14,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0763 : Group ([[10,9,8,7,6,5,4,3,21,2,1,20,19,0,18,17,16,15,14,13,12,11],
    [11,10,9,7,6,5,4,3,22,2,1,21,20,0,19,18,17,16,15,14,13,8,12],
    [11,10,8,7,6,5,4,3,22,2,1,21,20,0,19,18,17,16,15,14,13,9,12],
    [11,9,8,7,6,5,4,3,22,2,1,21,20,0,19,18,17,16,15,14,13,12,10],
    [10,9,8,7,6,5,4,3,22,2,1,21,20,0,19,18,17,16,15,14,13,12,11],
    [10,9,8,7,6,5,4,3,22,2,1,21,20,0,19,18,17,16,15,14,12,13,11]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 346
theorem pay9_0764 : Group ([[9,8,7,6,5,4,3,2,20,1,0,19,18,17,16,15,14,13,11,12,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 1
theorem pay9_0765 : Word.endCheck 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,10] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, terminal_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 368
theorem pay9_0766 : ((Word.positions 10 [9,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,10]).take 2).all (Word.firstInsertion 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 412
theorem pay9_0767 : (((Word.positions 10 [9,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,10]).drop 2).take 14).all (Word.firstInsertion 9 11 10 (terminal 9) [9,8,7,6,5,4,3,2,19,1,18,0,17,16,15,14,13,12,11,10]) = true := by
  simp only [Word.Packed.first_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
