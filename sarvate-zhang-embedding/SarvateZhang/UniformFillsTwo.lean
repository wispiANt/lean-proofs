module

public import SarvateZhang.DoubleEdgeAssembly
public import SarvateZhang.FillsTwo
public import SarvateZhang.Transfer
public import SarvateZhang.ShapeBudget

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- The difference classes used by the prefill or the consecutive core
cannot be sent through the other new vertices. -/
theorem anchoredDoubleTwo_base {n s j : ℕ} [NeZero n] [NeZero s]
    (hs : s % 6 = 2) (hs26 : 26 ≤ s) (hn : n = s + 3 + 6 * j)
    (hbound : n ≤ 2 * (s + 3) + s) :
    ∃ D : Blocks (Fin n ⊕ Fin s), IsLocalFill 2 (doubleEdgeQuota 0 1) D ∧
      ({.inl 0, .inr 0, .inr 1} : Finset (Fin n ⊕ Fin s)) ∈ D ∧
      ({.inl 0, .inl 1, .inl 2} : Finset (Fin n ⊕ Fin s)) ∈ D := by
  classical
  let S := Finset.Icc 1 ((n - 1) / 2)
  let G := genericDiffs j
  let E := insert 1 (insert 2 G)
  have hgeneric : 4 * j + 5 ≤ (n - 1) / 2 := by omega
  have hG : G ⊆ S := genericDiffs_subset hgeneric
  have hno1 : 1 ∉ G := by
    intro h
    exact (by omega : ¬ ((4 ≤ 1 ∧ 1 ≤ 2*j + 2 ∧ 1 % 2 = 0) ∨
      (2*j+3 ≤ 1 ∧ 1 ≤ 3*j+2) ∨ (3*j+6 ≤ 1 ∧ 1 ≤ 4*j+5))) (mem_genericDiffs.mp h)
  have hno2 : 2 ∉ G := by
    intro h
    exact (by omega : ¬ ((4 ≤ 2 ∧ 2 ≤ 2*j + 2 ∧ 2 % 2 = 0) ∨
      (2*j+3 ≤ 2 ∧ 2 ≤ 3*j+2) ∨ (3*j+6 ≤ 2 ∧ 2 ≤ 4*j+5))) (mem_genericDiffs.mp h)
  have hE : E ⊆ S := by
    intro d hd
    simp only [E, Finset.mem_insert] at hd
    rcases hd with rfl | rfl | hd
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact hG hd
  have hcardE : E.card = 3 * j + 2 := by
    simp [E, Finset.card_insert_of_notMem, hno1, hno2, G, card_genericDiffs]
  let deficit (d : ℕ) := if d ∈ E then 0 else 2
  have hsum : ∑ d ∈ S, deficit d = s - 2 := by
    have hused : (∑ d ∈ S, (if d ∈ E then 2 else 0 : ℕ)) = E.card * 2 := by
      calc
        _ = ∑ d ∈ S, (if d ∈ E then 1 else 0) * 2 := by
          apply Finset.sum_congr rfl
          intro d _
          by_cases h : d ∈ E <;> simp [h]
        _ = ∑ _d ∈ E, 2 := (sum_indicator_classes E S hE (fun _ => (2 : ℕ))).symm
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hsum : (∑ d ∈ S, (deficit d + (if d ∈ E then 2 else 0 : ℕ))) = S.card * 2 := by
      calc
        _ = ∑ _d ∈ S, 2 := by
          apply Finset.sum_congr rfl
          intro d _
          by_cases h : d ∈ E <;> simp [deficit, h]
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_add_distrib, hused, hcardE] at hsum
    have hS : S.card = (n - 1) / 2 := by simp [S, Nat.card_Icc]
    omega
  obtain ⟨c, hcmem, hcfib⟩ := exists_copyAssign ((n - 1) / 2) (s - 2) 1 deficit (by simpa [S] using hsum)
  let w (i : Fin (s - 2) × Fin 1) : Fin s := ⟨i.1.val + 2, by have := i.1.isLt; omega⟩
  have hnew0 : (0 : Fin s).val = 0 := by simp
  have hnew1 : (1 : Fin s).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < s)]
  have hfiber (y : Fin s) :
      (Finset.univ.filter (fun i => w i = y)).card = if y = 0 ∨ y = 1 then 0 else 1 := by
    by_cases h : y = 0 ∨ y = 1
    · rw [ite_eq_left h, Finset.card_eq_zero]
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      have hh := congrArg Fin.val hi
      dsimp [w] at hh
      rcases h with rfl | rfl <;> omega
    · rw [ite_eq_right h, Finset.card_eq_one]
      have h2 : 2 ≤ y.val := by
        by_contra! hy
        rcases (show y.val = 0 ∨ y.val = 1 by omega) with h0 | h1
        · exact h (Or.inl (Fin.ext (h0.trans hnew0.symm)))
        · exact h (Or.inr (Fin.ext (h1.trans hnew1.symm)))
      let i : Fin (s - 2) × Fin 1 := (⟨y.val - 2, by have := y.isLt; omega⟩, 0)
      refine ⟨i, Finset.ext fun p => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hv := congrArg Fin.val h
        apply Prod.ext _ (Subsingleton.elim _ _)
        apply Fin.ext
        dsimp [w, i] at hv ⊢
        omega
      · rintro rfl
        apply Fin.ext
        dsimp [w, i]
        omega
  refine assembleAnchoredDoubleEdge (n := n) (s := s) (k := 2) (by omega) (by omega) (by omega)
    ((isTripleSystem_genericBlocks (n := n) (j := j) (by omega)).nsmul 2)
    (fun d => if d ∈ G then 2 else 0) ?_ w c hcmem ?_ ?_
  · intro x y hxy
    rw [pairMultiplicity_nsmul, genericBlocks_classes hgeneric hxy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∈ G <;> simp [hd, G, ← mul_assoc] at *
  · intro d hd
    rw [hcfib d hd]
    by_cases hdG : d ∈ G
    · have hf : ¬ (d = 1 ∨ d = 2) := by
        intro ha
        rcases ha with rfl | rfl
        · exact hno1 hdG
        · exact hno2 hdG
      simp [hdG, hf, deficit, E]
    · by_cases hf : d = 1 ∨ d = 2
      · simp [hdG, hf, deficit, E]
      · simp [hdG, hf, deficit, E]
  · intro y
    rw [hfiber]
    split_ifs <;> decide

/-- The star at index five for every size at least 26 in the residue two
branch. The one-hole transfer covers old orders beyond the cyclic bases. -/
theorem localStarFive_mod_two {n s : ℕ} (hs : s % 6 = 2) (hs26 : 26 ≤ s)
    (hn : n % 6 = 5) (hsize : s + 3 ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 5
      (fun x y : Fin s => Shape.star.mult x.val y.val) B := by
  refine transfer_of_bases_six (n₀ := s + 3) (by omega) ?_ n hsize (by omega)
  intro j hj
  let : NeZero (s + 3 + 6 * j) := ⟨by omega⟩
  let : NeZero s := ⟨by omega⟩
  exact localStarFive_of_anchoredDouble hs (by omega) (by omega) (by omega)
    (anchoredDoubleTwo_base hs hs26 rfl hj)

#print axioms localStarFive_mod_two

end SarvateZhang
