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

-- Estimated work 308
theorem pay9_0588 : ((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,9]).take 2).all (Word.firstInsertion 9 11 10 (Word.listed [[13,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,11],
    [12,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,9],
    [13,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,9,11],
    [12,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,11,14,10],
    [12,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,11,10]]) [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 386
theorem pay9_0589 : (((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,9]).drop 2).take 13).all (Word.firstInsertion 9 11 10 (Word.listed [[13,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,11],
    [12,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,9],
    [13,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,9,11],
    [12,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,11,14,10],
    [12,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,11,10]]) [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 51
theorem pay9_0590 : (((Word.positions 10 [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,9]).drop 2).drop 13).all (Word.firstInsertion 9 11 10 (Word.listed [[13,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,11],
    [12,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,9],
    [13,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,9,11],
    [12,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,11,14,10],
    [12,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,11,10]]) [10,8,7,6,5,4,3,2,1,19,18,0,17,16,15,14,13,12,11,9]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 240
theorem pay9_0591 : Group ([[13,10,9,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,8,11],
    [12,10,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,9],
    [13,10,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,14,12,9,11],
    [12,9,8,7,6,5,4,3,2,21,20,1,0,19,18,17,16,15,14,13,11,10],
    [12,9,8,7,6,5,4,3,2,22,21,1,0,20,19,18,17,16,15,13,11,14,10],
    [12,9,8,7,6,5,4,3,2,21,20,1,19,0,18,17,16,15,14,13,11,10]] : List (List ℕ)) (run 9 11 11 0) := by
  constructor
  simp only [run, terminal_eq]
  decide +kernel

-- Estimated work 243
theorem pay9_0592 : Group ([[11,9,8,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,7,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 348
theorem pay9_0593 : Group ([[11,9,7,6,5,4,3,2,1,20,19,0,18,17,16,15,14,13,12,8,10]] : List (List ℕ)) (run 9 11 10 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
