module

public import Fusible.CellTransportRows

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.FrontierTreeDispatch
open Theorem6 (bit)

-- This file is machine-generated; Lean checks every case.
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def roofA (m j : ℕ) : ℚ := (j : ℚ)/2^m

def roofB (m j : ℕ) : ℚ := 2*(3073/1024)-1+bit m-roofA m j

/-- The lookup supplies the cell property at every checked word row. -/
abbrev WordLookup (C : ℕ → ℚ → ℚ → Prop) : Prop :=
  ∀ m j, CellTransport.WordCellListed m j → C m (roofA m j) (roofB m j)

/-- The fixed-window leaf properties at the 82 remaining addresses. -/
structure FixedCells (C : ℕ → ℚ → ℚ → Prop) : Prop where
  cell_11_4416 : C 11 (69/32 : ℚ) (5829/2048 : ℚ)
  cell_11_4448 : C 11 (139/64 : ℚ) (5797/2048 : ℚ)
  cell_11_4464 : C 11 (279/128 : ℚ) (5781/2048 : ℚ)
  cell_11_4472 : C 11 (559/256 : ℚ) (5773/2048 : ℚ)
  cell_11_4508 : C 11 (1127/512 : ℚ) (5737/2048 : ℚ)
  cell_11_4512 : C 11 (141/64 : ℚ) (5733/2048 : ℚ)
  cell_11_4524 : C 11 (1131/512 : ℚ) (5721/2048 : ℚ)
  cell_11_4528 : C 11 (283/128 : ℚ) (5717/2048 : ℚ)
  cell_11_4536 : C 11 (567/256 : ℚ) (5709/2048 : ℚ)
  cell_11_4538 : C 11 (2269/1024 : ℚ) (5707/2048 : ℚ)
  cell_11_4539 : C 11 (4539/2048 : ℚ) (2853/1024 : ℚ)
  cell_11_4556 : C 11 (1139/512 : ℚ) (5689/2048 : ℚ)
  cell_11_4560 : C 11 (285/128 : ℚ) (5685/2048 : ℚ)
  cell_11_4568 : C 11 (571/256 : ℚ) (5677/2048 : ℚ)
  cell_11_4570 : C 11 (2285/1024 : ℚ) (5675/2048 : ℚ)
  cell_11_4571 : C 11 (4571/2048 : ℚ) (2837/1024 : ℚ)
  cell_11_4584 : C 11 (573/256 : ℚ) (5661/2048 : ℚ)
  cell_11_4586 : C 11 (2293/1024 : ℚ) (5659/2048 : ℚ)
  cell_11_4587 : C 11 (4587/2048 : ℚ) (2829/1024 : ℚ)
  cell_11_4588 : C 11 (1147/512 : ℚ) (5657/2048 : ℚ)
  cell_11_4590 : C 11 (2295/1024 : ℚ) (5655/2048 : ℚ)
  cell_11_4591 : C 11 (4591/2048 : ℚ) (2827/1024 : ℚ)
  cell_11_4593 : C 11 (4593/2048 : ℚ) (1413/512 : ℚ)
  cell_11_4808 : C 11 (601/256 : ℚ) (5437/2048 : ℚ)
  cell_11_4812 : C 11 (1203/512 : ℚ) (5433/2048 : ℚ)
  cell_11_4814 : C 11 (2407/1024 : ℚ) (5431/2048 : ℚ)
  cell_11_4815 : C 11 (4815/2048 : ℚ) (2715/1024 : ℚ)
  cell_11_4816 : C 11 (301/128 : ℚ) (5429/2048 : ℚ)
  cell_11_4822 : C 11 (2411/1024 : ℚ) (5423/2048 : ℚ)
  cell_11_4823 : C 11 (4823/2048 : ℚ) (2711/1024 : ℚ)
  cell_11_4829 : C 11 (4829/2048 : ℚ) (677/256 : ℚ)
  cell_11_4944 : C 11 (309/128 : ℚ) (5301/2048 : ℚ)
  cell_11_5045 : C 11 (5045/2048 : ℚ) (325/128 : ℚ)
  cell_12_8703 : C 12 (8703/4096 : ℚ) (5893/2048 : ℚ)
  cell_12_8992 : C 12 (281/128 : ℚ) (11497/4096 : ℚ)
  cell_12_9008 : C 12 (563/256 : ℚ) (11481/4096 : ℚ)
  cell_12_9020 : C 12 (2255/1024 : ℚ) (11469/4096 : ℚ)
  cell_12_9022 : C 12 (4511/2048 : ℚ) (11467/4096 : ℚ)
  cell_12_9040 : C 12 (565/256 : ℚ) (11449/4096 : ℚ)
  cell_12_9052 : C 12 (2263/1024 : ℚ) (11437/4096 : ℚ)
  cell_12_9054 : C 12 (4527/2048 : ℚ) (11435/4096 : ℚ)
  cell_12_9068 : C 12 (2267/1024 : ℚ) (11421/4096 : ℚ)
  cell_12_9070 : C 12 (4535/2048 : ℚ) (11419/4096 : ℚ)
  cell_12_9082 : C 12 (4541/2048 : ℚ) (11407/4096 : ℚ)
  cell_12_9104 : C 12 (569/256 : ℚ) (11385/4096 : ℚ)
  cell_12_9108 : C 12 (2277/1024 : ℚ) (11381/4096 : ℚ)
  cell_12_9110 : C 12 (4555/2048 : ℚ) (11379/4096 : ℚ)
  cell_12_9116 : C 12 (2279/1024 : ℚ) (11373/4096 : ℚ)
  cell_12_9118 : C 12 (4559/2048 : ℚ) (11371/4096 : ℚ)
  cell_12_9132 : C 12 (2283/1024 : ℚ) (11357/4096 : ℚ)
  cell_12_9134 : C 12 (4567/2048 : ℚ) (11355/4096 : ℚ)
  cell_12_9138 : C 12 (4569/2048 : ℚ) (11351/4096 : ℚ)
  cell_12_9146 : C 12 (4573/2048 : ℚ) (11343/4096 : ℚ)
  cell_12_9164 : C 12 (2291/1024 : ℚ) (11325/4096 : ℚ)
  cell_12_9166 : C 12 (4583/2048 : ℚ) (11323/4096 : ℚ)
  cell_12_9170 : C 12 (4585/2048 : ℚ) (11319/4096 : ℚ)
  cell_12_9178 : C 12 (4589/2048 : ℚ) (11311/4096 : ℚ)
  cell_12_9194 : C 12 (4597/2048 : ℚ) (11295/4096 : ℚ)
  cell_12_9674 : C 12 (4837/2048 : ℚ) (10815/4096 : ℚ)
  cell_13_18200 : C 13 (2275/1024 : ℚ) (22777/8192 : ℚ)
  cell_13_18204 : C 13 (4551/2048 : ℚ) (22773/8192 : ℚ)
  cell_13_18206 : C 13 (9103/4096 : ℚ) (22771/8192 : ℚ)
  cell_13_18228 : C 13 (4557/2048 : ℚ) (22749/8192 : ℚ)
  cell_13_18230 : C 13 (9115/4096 : ℚ) (22747/8192 : ℚ)
  cell_13_18234 : C 13 (9117/4096 : ℚ) (22743/8192 : ℚ)
  cell_13_18260 : C 13 (4565/2048 : ℚ) (22717/8192 : ℚ)
  cell_13_18262 : C 13 (9131/4096 : ℚ) (22715/8192 : ℚ)
  cell_13_18266 : C 13 (9133/4096 : ℚ) (22711/8192 : ℚ)
  cell_13_18290 : C 13 (9145/4096 : ℚ) (22687/8192 : ℚ)
  cell_13_18324 : C 13 (4581/2048 : ℚ) (22653/8192 : ℚ)
  cell_13_18326 : C 13 (9163/4096 : ℚ) (22651/8192 : ℚ)
  cell_13_18330 : C 13 (9165/4096 : ℚ) (22647/8192 : ℚ)
  cell_13_18338 : C 13 (9169/4096 : ℚ) (22639/8192 : ℚ)
  cell_13_18354 : C 13 (9177/4096 : ℚ) (22623/8192 : ℚ)
  cell_13_18386 : C 13 (9193/4096 : ℚ) (22591/8192 : ℚ)
  cell_14_36644 : C 14 (9161/4096 : ℚ) (45309/16384 : ℚ)
  cell_14_36646 : C 14 (18323/8192 : ℚ) (45307/16384 : ℚ)
  cell_14_36650 : C 14 (18325/8192 : ℚ) (45303/16384 : ℚ)
  cell_14_36658 : C 14 (18329/8192 : ℚ) (45295/16384 : ℚ)
  cell_14_36706 : C 14 (18353/8192 : ℚ) (45247/16384 : ℚ)
  cell_14_36770 : C 14 (18385/8192 : ℚ) (45183/16384 : ℚ)
  cell_15_73538 : C 15 (36769/16384 : ℚ) (90367/32768 : ℚ)

/-- The reflection at the sole key leaf. -/
abbrev KeyCell (C : ℕ → ℚ → ℚ → Prop) : Prop :=
  C 12 (17/8) (11785/4096)

/-- Combine two children when the midpoint coordinates lie on the 15-grid
and both are between two and the last permitted coarse endpoint. -/
abbrev Bisection (C : ℕ → ℚ → ℚ → Prop) : Prop :=
  ∀ {m : ℕ} {A B : ℚ}, A+B = 2*(3073/1024)-1+bit m →
    C (m+1) (A-bit (m+1)) B → C (m+1) A (B-bit (m+1)) →
    2 ≤ A-bit (m+1) → 2 ≤ B-bit (m+1) →
    A-bit (m+1) ≤ 3071/1024 → B-bit (m+1) ≤ 3071/1024 →
    EnxLimit.Grid (A-bit (m+1)) 15 → EnxLimit.Grid (B-bit (m+1)) 15 → C m A B

/-- The sorted 11-grid root cells with the four successor roofs omitted. -/
abbrev IndexedChecks (C : ℕ → ℚ → ℚ → Prop) : Prop :=
  ∀ j : ℕ, 4101 ≤ j → j ≤ 5122 →
    j ≠ 4101 → j ≠ 4105 → j ≠ 4113 → j ≠ 4129 →
    C 11 ((j : ℚ)/2048) ((10245-(j : ℚ))/2048)

private structure Premises (C : ℕ → ℚ → ℚ → Prop) : Prop where
  word : WordLookup C
  fixed : FixedCells C
  key : KeyCell C
  bisect : Bisection C

variable {C : ℕ → ℚ → ℚ → Prop}

private theorem word_block (start count j : ℕ) (lo : start ≤ j) (hi : j < start+count)
    (checked : (List.range count).all
      (fun offset => decide (CellTransport.WordCellListed 11 (start+offset))) = true) :
    CellTransport.WordCellListed 11 j := by
  have member : j-start ∈ List.range count := List.mem_range.mpr (by omega)
  have hit := of_decide_eq_true (List.all_eq_true.mp checked (j-start) member)
  rwa [Nat.add_sub_of_le lo] at hit

private theorem root_coordinates (j : ℕ) :
    C 11 (roofA 11 j) (roofB 11 j) ↔ C 11 ((j : ℚ)/2048) ((10245-(j : ℚ))/2048) := by
  have a : roofA 11 j = (j : ℚ)/2048 := by norm_num [roofA]
  have b : roofB 11 j = (10245-(j : ℚ))/2048 := by rw [roofB, a]; norm_num [bit]; ring
  rw [a, b]

private theorem branch_14_36769 (proofs : Premises C) : C 14 (36769/16384 : ℚ) (353/128 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 15 73537 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_15_73538 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73537, by norm_num [bit]⟩
  · exact ⟨90367, by norm_num [bit]⟩

private theorem branch_13_18322 (proofs : Premises C) : C 13 (9161/4096 : ℚ) (22655/8192 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 14 36643 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_14_36644 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73286, by norm_num [bit]⟩
  · exact ⟨90618, by norm_num [bit]⟩

private theorem branch_13_18323 (proofs : Premises C) : C 13 (18323/8192 : ℚ) (11327/4096 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 14 36645 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_14_36646 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73290, by norm_num [bit]⟩
  · exact ⟨90614, by norm_num [bit]⟩

private theorem branch_13_18325 (proofs : Premises C) : C 13 (18325/8192 : ℚ) (5663/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 14 36649 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_14_36650 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73298, by norm_num [bit]⟩
  · exact ⟨90606, by norm_num [bit]⟩

private theorem branch_13_18329 (proofs : Premises C) : C 13 (18329/8192 : ℚ) (2831/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 14 36657 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_14_36658 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73314, by norm_num [bit]⟩
  · exact ⟨90590, by norm_num [bit]⟩

private theorem branch_13_18353 (proofs : Premises C) : C 13 (18353/8192 : ℚ) (707/256 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 14 36705 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_14_36706 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73410, by norm_num [bit]⟩
  · exact ⟨90494, by norm_num [bit]⟩

private theorem branch_13_18385 (proofs : Premises C) : C 13 (18385/8192 : ℚ) (353/128 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_14_36769 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_14_36770 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73538, by norm_num [bit]⟩
  · exact ⟨90366, by norm_num [bit]⟩

private theorem branch_12_9100 (proofs : Premises C) : C 12 (2275/1024 : ℚ) (11389/4096 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18199 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18200 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72796, by norm_num [bit]⟩
  · exact ⟨91108, by norm_num [bit]⟩

private theorem branch_12_9102 (proofs : Premises C) : C 12 (4551/2048 : ℚ) (11387/4096 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18203 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18204 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72812, by norm_num [bit]⟩
  · exact ⟨91092, by norm_num [bit]⟩

private theorem branch_12_9103 (proofs : Premises C) : C 12 (9103/4096 : ℚ) (5693/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18205 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18206 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72820, by norm_num [bit]⟩
  · exact ⟨91084, by norm_num [bit]⟩

private theorem branch_12_9114 (proofs : Premises C) : C 12 (4557/2048 : ℚ) (11375/4096 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18227 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18228 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72908, by norm_num [bit]⟩
  · exact ⟨90996, by norm_num [bit]⟩

private theorem branch_12_9115 (proofs : Premises C) : C 12 (9115/4096 : ℚ) (5687/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18229 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18230 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72916, by norm_num [bit]⟩
  · exact ⟨90988, by norm_num [bit]⟩

private theorem branch_12_9117 (proofs : Premises C) : C 12 (9117/4096 : ℚ) (2843/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18233 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18234 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72932, by norm_num [bit]⟩
  · exact ⟨90972, by norm_num [bit]⟩

private theorem branch_12_9130 (proofs : Premises C) : C 12 (4565/2048 : ℚ) (11359/4096 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18259 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18260 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73036, by norm_num [bit]⟩
  · exact ⟨90868, by norm_num [bit]⟩

private theorem branch_12_9131 (proofs : Premises C) : C 12 (9131/4096 : ℚ) (5679/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18261 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18262 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73044, by norm_num [bit]⟩
  · exact ⟨90860, by norm_num [bit]⟩

private theorem branch_12_9133 (proofs : Premises C) : C 12 (9133/4096 : ℚ) (2839/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18265 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18266 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73060, by norm_num [bit]⟩
  · exact ⟨90844, by norm_num [bit]⟩

private theorem branch_12_9145 (proofs : Premises C) : C 12 (9145/4096 : ℚ) (709/256 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18289 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18290 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73156, by norm_num [bit]⟩
  · exact ⟨90748, by norm_num [bit]⟩

private theorem branch_12_9161 (proofs : Premises C) : C 12 (9161/4096 : ℚ) (177/64 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18321 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert branch_13_18322 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73284, by norm_num [bit]⟩
  · exact ⟨90620, by norm_num [bit]⟩

private theorem branch_12_9162 (proofs : Premises C) : C 12 (4581/2048 : ℚ) (11327/4096 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_13_18323 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18324 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73292, by norm_num [bit]⟩
  · exact ⟨90612, by norm_num [bit]⟩

private theorem branch_12_9163 (proofs : Premises C) : C 12 (9163/4096 : ℚ) (5663/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_13_18325 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18326 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73300, by norm_num [bit]⟩
  · exact ⟨90604, by norm_num [bit]⟩

private theorem branch_12_9165 (proofs : Premises C) : C 12 (9165/4096 : ℚ) (2831/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_13_18329 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18330 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73316, by norm_num [bit]⟩
  · exact ⟨90588, by norm_num [bit]⟩

private theorem branch_12_9169 (proofs : Premises C) : C 12 (9169/4096 : ℚ) (1415/512 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 13 18337 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18338 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73348, by norm_num [bit]⟩
  · exact ⟨90556, by norm_num [bit]⟩

private theorem branch_12_9177 (proofs : Premises C) : C 12 (9177/4096 : ℚ) (707/256 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_13_18353 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18354 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73412, by norm_num [bit]⟩
  · exact ⟨90492, by norm_num [bit]⟩

private theorem branch_12_9193 (proofs : Premises C) : C 12 (9193/4096 : ℚ) (353/128 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_13_18385 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_13_18386 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73540, by norm_num [bit]⟩
  · exact ⟨90364, by norm_num [bit]⟩

private theorem branch_11_4352 (proofs : Premises C) : C 11 (17/8 : ℚ) (5893/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.fixed.cell_12_8703 using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.key using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨69624, by norm_num [bit]⟩
  · exact ⟨94280, by norm_num [bit]⟩

private theorem branch_11_4496 (proofs : Premises C) : C 11 (281/128 : ℚ) (5749/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 8991 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_8992 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨71928, by norm_num [bit]⟩
  · exact ⟨91976, by norm_num [bit]⟩

private theorem branch_11_4504 (proofs : Premises C) : C 11 (563/256 : ℚ) (5741/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9007 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9008 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72056, by norm_num [bit]⟩
  · exact ⟨91848, by norm_num [bit]⟩

private theorem branch_11_4510 (proofs : Premises C) : C 11 (2255/1024 : ℚ) (5735/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9019 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9020 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72152, by norm_num [bit]⟩
  · exact ⟨91752, by norm_num [bit]⟩

private theorem branch_11_4511 (proofs : Premises C) : C 11 (4511/2048 : ℚ) (2867/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9021 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9022 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72168, by norm_num [bit]⟩
  · exact ⟨91736, by norm_num [bit]⟩

private theorem branch_11_4520 (proofs : Premises C) : C 11 (565/256 : ℚ) (5725/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9039 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9040 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72312, by norm_num [bit]⟩
  · exact ⟨91592, by norm_num [bit]⟩

private theorem branch_11_4526 (proofs : Premises C) : C 11 (2263/1024 : ℚ) (5719/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9051 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9052 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72408, by norm_num [bit]⟩
  · exact ⟨91496, by norm_num [bit]⟩

private theorem branch_11_4527 (proofs : Premises C) : C 11 (4527/2048 : ℚ) (2859/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9053 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9054 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72424, by norm_num [bit]⟩
  · exact ⟨91480, by norm_num [bit]⟩

private theorem branch_11_4534 (proofs : Premises C) : C 11 (2267/1024 : ℚ) (5711/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9067 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9068 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72536, by norm_num [bit]⟩
  · exact ⟨91368, by norm_num [bit]⟩

private theorem branch_11_4535 (proofs : Premises C) : C 11 (4535/2048 : ℚ) (2855/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9069 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9070 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72552, by norm_num [bit]⟩
  · exact ⟨91352, by norm_num [bit]⟩

private theorem branch_11_4541 (proofs : Premises C) : C 11 (4541/2048 : ℚ) (713/256 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9081 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9082 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72648, by norm_num [bit]⟩
  · exact ⟨91256, by norm_num [bit]⟩

private theorem branch_11_4550 (proofs : Premises C) : C 11 (2275/1024 : ℚ) (5695/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9099 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert branch_12_9100 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72792, by norm_num [bit]⟩
  · exact ⟨91112, by norm_num [bit]⟩

private theorem branch_11_4551 (proofs : Premises C) : C 11 (4551/2048 : ℚ) (2847/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9101 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert branch_12_9102 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72808, by norm_num [bit]⟩
  · exact ⟨91096, by norm_num [bit]⟩

private theorem branch_11_4552 (proofs : Premises C) : C 11 (569/256 : ℚ) (5693/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9103 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9104 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72824, by norm_num [bit]⟩
  · exact ⟨91080, by norm_num [bit]⟩

private theorem branch_11_4554 (proofs : Premises C) : C 11 (2277/1024 : ℚ) (5691/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9107 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9108 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72856, by norm_num [bit]⟩
  · exact ⟨91048, by norm_num [bit]⟩

private theorem branch_11_4555 (proofs : Premises C) : C 11 (4555/2048 : ℚ) (2845/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9109 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9110 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72872, by norm_num [bit]⟩
  · exact ⟨91032, by norm_num [bit]⟩

private theorem branch_11_4557 (proofs : Premises C) : C 11 (4557/2048 : ℚ) (711/256 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9113 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert branch_12_9114 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72904, by norm_num [bit]⟩
  · exact ⟨91000, by norm_num [bit]⟩

private theorem branch_11_4558 (proofs : Premises C) : C 11 (2279/1024 : ℚ) (5687/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9115 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9116 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72920, by norm_num [bit]⟩
  · exact ⟨90984, by norm_num [bit]⟩

private theorem branch_11_4559 (proofs : Premises C) : C 11 (4559/2048 : ℚ) (2843/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9117 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9118 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨72936, by norm_num [bit]⟩
  · exact ⟨90968, by norm_num [bit]⟩

private theorem branch_11_4565 (proofs : Premises C) : C 11 (4565/2048 : ℚ) (355/128 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9129 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert branch_12_9130 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73032, by norm_num [bit]⟩
  · exact ⟨90872, by norm_num [bit]⟩

private theorem branch_11_4566 (proofs : Premises C) : C 11 (2283/1024 : ℚ) (5679/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9131 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9132 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73048, by norm_num [bit]⟩
  · exact ⟨90856, by norm_num [bit]⟩

private theorem branch_11_4567 (proofs : Premises C) : C 11 (4567/2048 : ℚ) (2839/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9133 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9134 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73064, by norm_num [bit]⟩
  · exact ⟨90840, by norm_num [bit]⟩

private theorem branch_11_4569 (proofs : Premises C) : C 11 (4569/2048 : ℚ) (1419/512 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9137 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9138 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73096, by norm_num [bit]⟩
  · exact ⟨90808, by norm_num [bit]⟩

private theorem branch_11_4573 (proofs : Premises C) : C 11 (4573/2048 : ℚ) (709/256 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9145 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9146 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73160, by norm_num [bit]⟩
  · exact ⟨90744, by norm_num [bit]⟩

private theorem branch_11_4581 (proofs : Premises C) : C 11 (4581/2048 : ℚ) (177/64 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9161 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert branch_12_9162 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73288, by norm_num [bit]⟩
  · exact ⟨90616, by norm_num [bit]⟩

private theorem branch_11_4582 (proofs : Premises C) : C 11 (2291/1024 : ℚ) (5663/2048 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9163 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9164 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73304, by norm_num [bit]⟩
  · exact ⟨90600, by norm_num [bit]⟩

private theorem branch_11_4583 (proofs : Premises C) : C 11 (4583/2048 : ℚ) (2831/1024 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9165 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9166 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73320, by norm_num [bit]⟩
  · exact ⟨90584, by norm_num [bit]⟩

private theorem branch_11_4585 (proofs : Premises C) : C 11 (4585/2048 : ℚ) (1415/512 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9169 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9170 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73352, by norm_num [bit]⟩
  · exact ⟨90552, by norm_num [bit]⟩

private theorem branch_11_4589 (proofs : Premises C) : C 11 (4589/2048 : ℚ) (707/256 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9177 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9178 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73416, by norm_num [bit]⟩
  · exact ⟨90488, by norm_num [bit]⟩

private theorem branch_11_4597 (proofs : Premises C) : C 11 (4597/2048 : ℚ) (353/128 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert branch_12_9193 proofs using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9194 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨73544, by norm_num [bit]⟩
  · exact ⟨90360, by norm_num [bit]⟩

private theorem branch_11_4837 (proofs : Premises C) : C 11 (4837/2048 : ℚ) (169/64 : ℚ) := by
  apply proofs.bisect (by norm_num [bit])
  · convert proofs.word 12 9673 (by decide +kernel) using 1
    all_goals norm_num [roofA, roofB, bit]
  · convert proofs.fixed.cell_12_9674 using 1
    all_goals norm_num [roofA, roofB, bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · norm_num [bit]
  · exact ⟨77384, by norm_num [bit]⟩
  · exact ⟨86520, by norm_num [bit]⟩

/-- The four inputs suffice for all 1,018 required roots. -/
theorem all_cells (word : WordLookup C) (fixed : FixedCells C) (key : KeyCell C)
    (bisect : Bisection C) : IndexedChecks C := by
  let proofs : Premises C := ⟨word, fixed, key, bisect⟩
  intro j lo hi c1 c2 c3 c4
  apply (root_coordinates j).mp
  by_cases side_4558 : j ≤ 4558
  · by_cases side_4508 : j ≤ 4508
    · by_cases side_4352 : j ≤ 4352
      · by_cases side_4129 : j ≤ 4129
        · by_cases side_4105 : j ≤ 4105
          · by_cases side_4101 : j ≤ 4101
            · omega
            · by_cases side_4104 : j ≤ 4104
              · exact proofs.word 11 j (word_block 4102 3 j (by omega) (by omega)
                  (by decide +kernel))
              · omega
          · by_cases side_4113 : j ≤ 4113
            · by_cases side_4112 : j ≤ 4112
              · exact proofs.word 11 j (word_block 4106 7 j (by omega) (by omega)
                  (by decide +kernel))
              · omega
            · by_cases side_4128 : j ≤ 4128
              · exact proofs.word 11 j (word_block 4114 15 j (by omega) (by omega)
                  (by decide +kernel))
              · omega
        · by_cases side_4257 : j ≤ 4257
          · by_cases side_4193 : j ≤ 4193
            · by_cases side_4161 : j ≤ 4161
              · exact proofs.word 11 j (word_block 4130 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 4162 32 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4225 : j ≤ 4225
              · exact proofs.word 11 j (word_block 4194 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 4226 32 j (by omega) (by omega)
                  (by decide +kernel))
          · by_cases side_4321 : j ≤ 4321
            · by_cases side_4289 : j ≤ 4289
              · exact proofs.word 11 j (word_block 4258 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 4290 32 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4351 : j ≤ 4351
              · exact proofs.word 11 j (word_block 4322 30 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4352 := by omega
                subst j
                convert branch_11_4352 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
      · by_cases side_4464 : j ≤ 4464
        · by_cases side_4416 : j ≤ 4416
          · by_cases side_4384 : j ≤ 4384
            · exact proofs.word 11 j (word_block 4353 32 j (by omega) (by omega)
                (by decide +kernel))
            · by_cases side_4415 : j ≤ 4415
              · exact proofs.word 11 j (word_block 4385 31 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4416 := by omega
                subst j
                convert proofs.fixed.cell_11_4416 using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4448 : j ≤ 4448
            · by_cases side_4447 : j ≤ 4447
              · exact proofs.word 11 j (word_block 4417 31 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4448 := by omega
                subst j
                convert proofs.fixed.cell_11_4448 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4463 : j ≤ 4463
              · exact proofs.word 11 j (word_block 4449 15 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4464 := by omega
                subst j
                convert proofs.fixed.cell_11_4464 using 1
                all_goals norm_num [roofA, roofB, bit]
        · by_cases side_4496 : j ≤ 4496
          · by_cases side_4472 : j ≤ 4472
            · by_cases side_4471 : j ≤ 4471
              · exact proofs.word 11 j (word_block 4465 7 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4472 := by omega
                subst j
                convert proofs.fixed.cell_11_4472 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4495 : j ≤ 4495
              · exact proofs.word 11 j (word_block 4473 23 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4496 := by omega
                subst j
                convert branch_11_4496 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4504 : j ≤ 4504
            · by_cases side_4503 : j ≤ 4503
              · exact proofs.word 11 j (word_block 4497 7 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4504 := by omega
                subst j
                convert branch_11_4504 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4507 : j ≤ 4507
              · exact proofs.word 11 j (word_block 4505 3 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4508 := by omega
                subst j
                convert proofs.fixed.cell_11_4508 using 1
                all_goals norm_num [roofA, roofB, bit]
    · by_cases side_4535 : j ≤ 4535
      · by_cases side_4523 : j ≤ 4523
        · by_cases side_4511 : j ≤ 4511
          · by_cases side_4509 : j ≤ 4509
            · exact proofs.word 11 j (word_block 4509 1 j (by omega) (by omega)
                (by decide +kernel))
            · by_cases side_4510 : j ≤ 4510
              · have same : j = 4510 := by omega
                subst j
                convert branch_11_4510 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4511 := by omega
                subst j
                convert branch_11_4511 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4519 : j ≤ 4519
            · by_cases side_4512 : j ≤ 4512
              · have same : j = 4512 := by omega
                subst j
                convert proofs.fixed.cell_11_4512 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4513 7 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4520 : j ≤ 4520
              · have same : j = 4520 := by omega
                subst j
                convert branch_11_4520 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4521 3 j (by omega) (by omega)
                  (by decide +kernel))
        · by_cases side_4527 : j ≤ 4527
          · by_cases side_4525 : j ≤ 4525
            · by_cases side_4524 : j ≤ 4524
              · have same : j = 4524 := by omega
                subst j
                convert proofs.fixed.cell_11_4524 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4525 1 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4526 : j ≤ 4526
              · have same : j = 4526 := by omega
                subst j
                convert branch_11_4526 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4527 := by omega
                subst j
                convert branch_11_4527 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4533 : j ≤ 4533
            · by_cases side_4528 : j ≤ 4528
              · have same : j = 4528 := by omega
                subst j
                convert proofs.fixed.cell_11_4528 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4529 5 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4534 : j ≤ 4534
              · have same : j = 4534 := by omega
                subst j
                convert branch_11_4534 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4535 := by omega
                subst j
                convert branch_11_4535 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
      · by_cases side_4550 : j ≤ 4550
        · by_cases side_4539 : j ≤ 4539
          · by_cases side_4537 : j ≤ 4537
            · by_cases side_4536 : j ≤ 4536
              · have same : j = 4536 := by omega
                subst j
                convert proofs.fixed.cell_11_4536 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4537 1 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4538 : j ≤ 4538
              · have same : j = 4538 := by omega
                subst j
                convert proofs.fixed.cell_11_4538 using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4539 := by omega
                subst j
                convert proofs.fixed.cell_11_4539 using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4541 : j ≤ 4541
            · by_cases side_4540 : j ≤ 4540
              · exact proofs.word 11 j (word_block 4540 1 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4541 := by omega
                subst j
                convert branch_11_4541 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4549 : j ≤ 4549
              · exact proofs.word 11 j (word_block 4542 8 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4550 := by omega
                subst j
                convert branch_11_4550 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
        · by_cases side_4554 : j ≤ 4554
          · by_cases side_4552 : j ≤ 4552
            · by_cases side_4551 : j ≤ 4551
              · have same : j = 4551 := by omega
                subst j
                convert branch_11_4551 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4552 := by omega
                subst j
                convert branch_11_4552 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4553 : j ≤ 4553
              · exact proofs.word 11 j (word_block 4553 1 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4554 := by omega
                subst j
                convert branch_11_4554 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4556 : j ≤ 4556
            · by_cases side_4555 : j ≤ 4555
              · have same : j = 4555 := by omega
                subst j
                convert branch_11_4555 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4556 := by omega
                subst j
                convert proofs.fixed.cell_11_4556 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4557 : j ≤ 4557
              · have same : j = 4557 := by omega
                subst j
                convert branch_11_4557 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4558 := by omega
                subst j
                convert branch_11_4558 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
  · by_cases side_4693 : j ≤ 4693
    · by_cases side_4582 : j ≤ 4582
      · by_cases side_4568 : j ≤ 4568
        · by_cases side_4564 : j ≤ 4564
          · by_cases side_4559 : j ≤ 4559
            · have same : j = 4559 := by omega
              subst j
              convert branch_11_4559 proofs using 1
              all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4560 : j ≤ 4560
              · have same : j = 4560 := by omega
                subst j
                convert proofs.fixed.cell_11_4560 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4561 4 j (by omega) (by omega)
                  (by decide +kernel))
          · by_cases side_4566 : j ≤ 4566
            · by_cases side_4565 : j ≤ 4565
              · have same : j = 4565 := by omega
                subst j
                convert branch_11_4565 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4566 := by omega
                subst j
                convert branch_11_4566 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4567 : j ≤ 4567
              · have same : j = 4567 := by omega
                subst j
                convert branch_11_4567 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4568 := by omega
                subst j
                convert proofs.fixed.cell_11_4568 using 1
                all_goals norm_num [roofA, roofB, bit]
        · by_cases side_4572 : j ≤ 4572
          · by_cases side_4570 : j ≤ 4570
            · by_cases side_4569 : j ≤ 4569
              · have same : j = 4569 := by omega
                subst j
                convert branch_11_4569 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4570 := by omega
                subst j
                convert proofs.fixed.cell_11_4570 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4571 : j ≤ 4571
              · have same : j = 4571 := by omega
                subst j
                convert proofs.fixed.cell_11_4571 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4572 1 j (by omega) (by omega)
                  (by decide +kernel))
          · by_cases side_4580 : j ≤ 4580
            · by_cases side_4573 : j ≤ 4573
              · have same : j = 4573 := by omega
                subst j
                convert branch_11_4573 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4574 7 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4581 : j ≤ 4581
              · have same : j = 4581 := by omega
                subst j
                convert branch_11_4581 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4582 := by omega
                subst j
                convert branch_11_4582 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
      · by_cases side_4590 : j ≤ 4590
        · by_cases side_4586 : j ≤ 4586
          · by_cases side_4584 : j ≤ 4584
            · by_cases side_4583 : j ≤ 4583
              · have same : j = 4583 := by omega
                subst j
                convert branch_11_4583 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4584 := by omega
                subst j
                convert proofs.fixed.cell_11_4584 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4585 : j ≤ 4585
              · have same : j = 4585 := by omega
                subst j
                convert branch_11_4585 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4586 := by omega
                subst j
                convert proofs.fixed.cell_11_4586 using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4588 : j ≤ 4588
            · by_cases side_4587 : j ≤ 4587
              · have same : j = 4587 := by omega
                subst j
                convert proofs.fixed.cell_11_4587 using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4588 := by omega
                subst j
                convert proofs.fixed.cell_11_4588 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4589 : j ≤ 4589
              · have same : j = 4589 := by omega
                subst j
                convert branch_11_4589 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4590 := by omega
                subst j
                convert proofs.fixed.cell_11_4590 using 1
                all_goals norm_num [roofA, roofB, bit]
        · by_cases side_4596 : j ≤ 4596
          · by_cases side_4592 : j ≤ 4592
            · by_cases side_4591 : j ≤ 4591
              · have same : j = 4591 := by omega
                subst j
                convert proofs.fixed.cell_11_4591 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4592 1 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4593 : j ≤ 4593
              · have same : j = 4593 := by omega
                subst j
                convert proofs.fixed.cell_11_4593 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4594 3 j (by omega) (by omega)
                  (by decide +kernel))
          · by_cases side_4629 : j ≤ 4629
            · by_cases side_4597 : j ≤ 4597
              · have same : j = 4597 := by omega
                subst j
                convert branch_11_4597 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4598 32 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4661 : j ≤ 4661
              · exact proofs.word 11 j (word_block 4630 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 4662 32 j (by omega) (by omega)
                  (by decide +kernel))
    · by_cases side_4828 : j ≤ 4828
      · by_cases side_4812 : j ≤ 4812
        · by_cases side_4789 : j ≤ 4789
          · by_cases side_4725 : j ≤ 4725
            · exact proofs.word 11 j (word_block 4694 32 j (by omega) (by omega)
                (by decide +kernel))
            · by_cases side_4757 : j ≤ 4757
              · exact proofs.word 11 j (word_block 4726 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 4758 32 j (by omega) (by omega)
                  (by decide +kernel))
          · by_cases side_4808 : j ≤ 4808
            · by_cases side_4807 : j ≤ 4807
              · exact proofs.word 11 j (word_block 4790 18 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4808 := by omega
                subst j
                convert proofs.fixed.cell_11_4808 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4811 : j ≤ 4811
              · exact proofs.word 11 j (word_block 4809 3 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4812 := by omega
                subst j
                convert proofs.fixed.cell_11_4812 using 1
                all_goals norm_num [roofA, roofB, bit]
        · by_cases side_4816 : j ≤ 4816
          · by_cases side_4814 : j ≤ 4814
            · by_cases side_4813 : j ≤ 4813
              · exact proofs.word 11 j (word_block 4813 1 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4814 := by omega
                subst j
                convert proofs.fixed.cell_11_4814 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4815 : j ≤ 4815
              · have same : j = 4815 := by omega
                subst j
                convert proofs.fixed.cell_11_4815 using 1
                all_goals norm_num [roofA, roofB, bit]
              · have same : j = 4816 := by omega
                subst j
                convert proofs.fixed.cell_11_4816 using 1
                all_goals norm_num [roofA, roofB, bit]
          · by_cases side_4822 : j ≤ 4822
            · by_cases side_4821 : j ≤ 4821
              · exact proofs.word 11 j (word_block 4817 5 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4822 := by omega
                subst j
                convert proofs.fixed.cell_11_4822 using 1
                all_goals norm_num [roofA, roofB, bit]
            · by_cases side_4823 : j ≤ 4823
              · have same : j = 4823 := by omega
                subst j
                convert proofs.fixed.cell_11_4823 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4824 5 j (by omega) (by omega)
                  (by decide +kernel))
      · by_cases side_4944 : j ≤ 4944
        · by_cases side_4869 : j ≤ 4869
          · by_cases side_4836 : j ≤ 4836
            · by_cases side_4829 : j ≤ 4829
              · have same : j = 4829 := by omega
                subst j
                convert proofs.fixed.cell_11_4829 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4830 7 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4837 : j ≤ 4837
              · have same : j = 4837 := by omega
                subst j
                convert branch_11_4837 proofs using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 4838 32 j (by omega) (by omega)
                  (by decide +kernel))
          · by_cases side_4933 : j ≤ 4933
            · by_cases side_4901 : j ≤ 4901
              · exact proofs.word 11 j (word_block 4870 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 4902 32 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_4943 : j ≤ 4943
              · exact proofs.word 11 j (word_block 4934 10 j (by omega) (by omega)
                  (by decide +kernel))
              · have same : j = 4944 := by omega
                subst j
                convert proofs.fixed.cell_11_4944 using 1
                all_goals norm_num [roofA, roofB, bit]
        · by_cases side_5044 : j ≤ 5044
          · by_cases side_5008 : j ≤ 5008
            · by_cases side_4976 : j ≤ 4976
              · exact proofs.word 11 j (word_block 4945 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 4977 32 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_5040 : j ≤ 5040
              · exact proofs.word 11 j (word_block 5009 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 5041 4 j (by omega) (by omega)
                  (by decide +kernel))
          · by_cases side_5077 : j ≤ 5077
            · by_cases side_5045 : j ≤ 5045
              · have same : j = 5045 := by omega
                subst j
                convert proofs.fixed.cell_11_5045 using 1
                all_goals norm_num [roofA, roofB, bit]
              · exact proofs.word 11 j (word_block 5046 32 j (by omega) (by omega)
                  (by decide +kernel))
            · by_cases side_5109 : j ≤ 5109
              · exact proofs.word 11 j (word_block 5078 32 j (by omega) (by omega)
                  (by decide +kernel))
              · exact proofs.word 11 j (word_block 5110 13 j (by omega) (by omega)
                  (by decide +kernel))

#print axioms all_cells

end FusibleNumber.TheoremC.HeightBridge.EB.FrontierTreeDispatch
