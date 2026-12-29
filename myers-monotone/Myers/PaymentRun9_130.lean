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
theorem pay9_0780 : Word.endCheck 9 11 9 (Word.listed []) [9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8] = true := by
  simp only [Word.endCheck, Word.Packed.finish_eq, Word.Packed.listed_eq, Word.Packed.finish_front]
  decide +kernel

-- Estimated work 392
theorem pay9_0781 : ((Word.positions 9 [9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8]).take 10).all (Word.firstInsertion 9 11 9 (Word.listed []) [9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 168
theorem pay9_0782 : ((Word.positions 9 [9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8]).drop 10).all (Word.firstInsertion 9 11 9 (Word.listed []) [9,7,6,5,4,3,2,1,17,16,0,15,14,13,12,11,10,8]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 218
theorem pay9_0783 : Group ([[10,8,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,7,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 266
theorem pay9_0784 : Group ([[10,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,9]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

-- Estimated work 291
theorem pay9_0785 : Group ([[9,7,6,5,4,3,2,1,18,17,0,16,15,14,13,12,11,8,10]] : List (List ℕ)) (run 9 11 9 2) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq, Word.Packed.live_front, Word.Packed.finish_front, Word.Packed.positions_eq, Word.Packed.visit_eq]
  decide +kernel

end Myers.Payment
