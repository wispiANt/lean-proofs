module

public import Myers.WordJoin
public import Myers.WordPacked
public import Myers.PaymentQuick

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

-- Estimated work 420
theorem pay6_0042 : ((Word.positions 6 [6,4,3,2,1,0,11,10,9,8,7,5]).take 13).all (Word.firstInsertion 6 8 6 (Word.listed [[8,5,4,3,2,1,13,12,0,11,10,9,7,6]]) [6,4,3,2,1,0,11,10,9,8,7,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 1
theorem pay6_0043 : ((Word.positions 6 [6,4,3,2,1,0,11,10,9,8,7,5]).drop 13).all (Word.firstInsertion 6 8 6 (Word.listed [[8,5,4,3,2,1,13,12,0,11,10,9,7,6]]) [6,4,3,2,1,0,11,10,9,8,7,5]) = true := by
  simp only [Word.Packed.first_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 412
theorem pay6_0044 : Group ([[8,5,4,3,2,1,13,12,0,11,10,9,7,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 322
theorem pay6_0045 : Group ([[7,5,4,3,2,1,0,12,11,10,9,8,6]] : List (List ℕ)) (Word.level 6 6 (Word.maxSize 6 7) 8 (Word.listed [[9,7,5,4,3,2,1,0,14,13,12,11,10,8,6],
    [9,6,5,4,3,2,1,0,14,13,12,11,10,8,7],
    [9,6,5,4,3,2,1,0,14,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,0,14,13,12,11,10,7,9],
    [9,6,5,4,3,2,1,0,15,14,13,12,11,8,10,7],
    [9,7,5,4,3,2,1,14,0,13,12,11,10,8,6],
    [9,6,5,4,3,2,1,14,0,13,12,11,10,8,7],
    [9,6,5,4,3,2,1,14,0,13,12,11,10,7,8],
    [8,6,5,4,3,2,1,14,0,13,12,11,10,7,9],
    [9,6,5,4,3,2,1,15,0,14,13,12,11,8,10,7],
    [8,6,4,3,2,1,0,13,12,11,10,9,7,5],
    [9,6,4,3,2,1,0,14,13,12,11,10,8,5,7],
    [9,6,4,3,2,1,0,14,13,12,11,10,7,5,8],
    [8,6,4,3,2,1,0,14,13,12,11,10,7,5,9],
    [8,5,4,3,2,1,0,13,12,11,10,9,7,6],
    [8,5,4,3,2,1,0,13,12,11,10,9,6,7],
    [7,5,4,3,2,1,0,13,12,11,10,9,6,8],
    [8,5,4,3,2,1,0,14,13,12,11,10,7,9,6],
    [8,5,4,3,2,1,0,14,13,12,11,10,6,9,7],
    [7,5,4,3,2,1,0,14,13,12,11,10,6,9,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

-- Estimated work 295
theorem pay6_0046 : Group ([[9,7,5,4,3,2,1,0,14,13,12,11,10,8,6]] : List (List ℕ)) (run 6 8 7 1) := by
  constructor
  simp only [run, Word.Packed.level_eq, terminal_eq]
  decide +kernel

-- Estimated work 293
theorem pay6_0047 : Group ([[9,6,5,4,3,2,1,0,14,13,12,11,10,8,7]] : List (List ℕ)) (Word.level 6 7 (Word.maxSize 6 8) 8 (Word.listed [[11,8,6,5,4,3,2,1,0,16,15,14,13,12,10,9,7],
    [11,7,6,5,4,3,2,1,0,16,15,14,13,12,10,9,8],
    [11,7,6,5,4,3,2,1,0,16,15,14,13,12,10,8,9],
    [11,8,6,5,4,3,2,1,16,0,15,14,13,12,10,9,7],
    [11,7,6,5,4,3,2,1,16,0,15,14,13,12,10,9,8],
    [11,7,6,5,4,3,2,1,16,0,15,14,13,12,10,8,9],
    [10,7,5,4,3,2,1,0,15,14,13,12,11,9,8,6],
    [10,6,5,4,3,2,1,0,15,14,13,12,11,9,8,7],
    [10,6,5,4,3,2,1,0,15,14,13,12,11,9,7,8],
    [10,6,5,4,3,2,1,0,15,14,13,12,11,8,7,9],
    [9,6,5,4,3,2,1,0,15,14,13,12,11,8,7,10],
    [10,6,5,4,3,2,1,0,16,15,14,13,12,9,8,11,7],
    [10,6,5,4,3,2,1,0,16,15,14,13,12,9,7,11,8]])) := by
  constructor
  simp only [Word.Packed.level_eq, Word.Packed.listed_eq]
  decide +kernel

end Myers.Payment
