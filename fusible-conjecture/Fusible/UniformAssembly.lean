module

public import Fusible.FrontierTreeDispatch
public import Fusible.UniformFrontier
public import Fusible.UniformFixed
public import Fusible.UniformWords

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section


private theorem fixed_bounds (u : ℚ) (pos : 0<u) (small : u<256*gapOf R) :
    FrontierTreeDispatch.FixedCells (UniformFrontierCell u) where
  cell_11_4416 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4416 u pos small)
  cell_11_4448 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4448 u pos small)
  cell_11_4464 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4464 u pos small)
  cell_11_4472 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4472 u pos small)
  cell_11_4508 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4508 u pos small)
  cell_11_4512 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4512 u pos small)
  cell_11_4524 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4524 u pos small)
  cell_11_4528 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4528 u pos small)
  cell_11_4536 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4536 u pos small)
  cell_11_4538 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4538 u pos small)
  cell_11_4539 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4539 u pos small)
  cell_11_4556 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4556 u pos small)
  cell_11_4560 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4560 u pos small)
  cell_11_4568 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4568 u pos small)
  cell_11_4570 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4570 u pos small)
  cell_11_4571 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4571 u pos small)
  cell_11_4584 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4584 u pos small)
  cell_11_4586 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4586 u pos small)
  cell_11_4587 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4587 u pos small)
  cell_11_4588 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4588 u pos small)
  cell_11_4590 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4590 u pos small)
  cell_11_4591 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4591 u pos small)
  cell_11_4593 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4593 u pos small)
  cell_11_4808 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4808 u pos small)
  cell_11_4812 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4812 u pos small)
  cell_11_4814 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4814 u pos small)
  cell_11_4815 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4815 u pos small)
  cell_11_4816 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4816 u pos small)
  cell_11_4822 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4822 u pos small)
  cell_11_4823 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4823 u pos small)
  cell_11_4829 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4829 u pos small)
  cell_11_4944 := uniform_cell_of_vacant (uniform_fixed_vacant_11_4944 u pos small)
  cell_11_5045 := uniform_cell_of_vacant (uniform_fixed_vacant_11_5045 u pos small)
  cell_12_8703 := uniform_cell_of_vacant (uniform_fixed_vacant_12_8703 u pos small)
  cell_12_8992 := uniform_cell_of_vacant (uniform_fixed_vacant_12_8992 u pos small)
  cell_12_9008 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9008 u pos small)
  cell_12_9020 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9020 u pos small)
  cell_12_9022 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9022 u pos small)
  cell_12_9040 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9040 u pos small)
  cell_12_9052 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9052 u pos small)
  cell_12_9054 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9054 u pos small)
  cell_12_9068 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9068 u pos small)
  cell_12_9070 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9070 u pos small)
  cell_12_9082 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9082 u pos small)
  cell_12_9104 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9104 u pos small)
  cell_12_9108 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9108 u pos small)
  cell_12_9110 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9110 u pos small)
  cell_12_9116 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9116 u pos small)
  cell_12_9118 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9118 u pos small)
  cell_12_9132 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9132 u pos small)
  cell_12_9134 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9134 u pos small)
  cell_12_9138 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9138 u pos small)
  cell_12_9146 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9146 u pos small)
  cell_12_9164 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9164 u pos small)
  cell_12_9166 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9166 u pos small)
  cell_12_9170 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9170 u pos small)
  cell_12_9178 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9178 u pos small)
  cell_12_9194 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9194 u pos small)
  cell_12_9674 := uniform_cell_of_vacant (uniform_fixed_vacant_12_9674 u pos small)
  cell_13_18200 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18200 u pos small)
  cell_13_18204 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18204 u pos small)
  cell_13_18206 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18206 u pos small)
  cell_13_18228 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18228 u pos small)
  cell_13_18230 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18230 u pos small)
  cell_13_18234 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18234 u pos small)
  cell_13_18260 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18260 u pos small)
  cell_13_18262 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18262 u pos small)
  cell_13_18266 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18266 u pos small)
  cell_13_18290 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18290 u pos small)
  cell_13_18324 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18324 u pos small)
  cell_13_18326 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18326 u pos small)
  cell_13_18330 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18330 u pos small)
  cell_13_18338 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18338 u pos small)
  cell_13_18354 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18354 u pos small)
  cell_13_18386 := uniform_cell_of_vacant (uniform_fixed_vacant_13_18386 u pos small)
  cell_14_36644 := uniform_cell_of_vacant (uniform_fixed_vacant_14_36644 u pos small)
  cell_14_36646 := uniform_cell_of_vacant (uniform_fixed_vacant_14_36646 u pos small)
  cell_14_36650 := uniform_cell_of_vacant (uniform_fixed_vacant_14_36650 u pos small)
  cell_14_36658 := uniform_cell_of_vacant (uniform_fixed_vacant_14_36658 u pos small)
  cell_14_36706 := uniform_cell_of_vacant (uniform_fixed_vacant_14_36706 u pos small)
  cell_14_36770 := uniform_cell_of_vacant (uniform_fixed_vacant_14_36770 u pos small)
  cell_15_73538 := uniform_cell_of_vacant (uniform_fixed_vacant_15_73538 u pos small)

/-- The single cover prices every high split for every displacement in the interval. -/
theorem uniform_frontier_checks {u : ℚ} (pos : 0<u) (small : u<256*gapOf R) (ih : IH (P+u)) :
    UniformFrontierChecks u := by
  apply FrontierTreeDispatch.all_cells (C := UniformFrontierCell u)
  · exact fun m j listed => CellTransport.frontier_word_cell_height m j listed pos small ih
  · exact fixed_bounds u pos small
  · exact uniform_cell_of_vacant (frontier_uniform_key_box_vacant (k := 12)
      (B := 11785/4096) (by decide) (by norm_num [bit]) pos small)
  · intro m A B _ left right amin bmin amax bmax ga gb
    exact uniform_frontier_cell_halves pos small left right amin bmin amax bmax ga gb

/-- Unrestricted argument precision throughout the interval up to 256 reference gaps. -/
theorem good_below_uniform_cutoff : IH UniformFrontierCutoff := by
  apply uniform_frontier_induction
  intro u pos small fp ih
  exact good_of_uniform_frontier_checks pos small fp ih (uniform_frontier_checks pos small ih)
    (fun f => (frontier_reference_occupied_doubling pos small f).2.ge)

/-- Conjecture 7.1, including the endpoint 3073/1024 + 256 gaps at 6145/2048. -/
theorem conj_7_1_uniform_cutoff {x y q : ℚ} {n : ℕ} (iv : InIv x y q n)
    (fq : IsFusible q) (bound : q≤UniformFrontierCutoff) : IsFusible (partner x y q n) :=
  membership fq iv fun t ft lt => good_below_uniform_cutoff t ft (lt.trans_le bound)

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.uniform_frontier_checks
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_below_uniform_cutoff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_uniform_cutoff
