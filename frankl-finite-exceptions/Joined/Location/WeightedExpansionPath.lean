module

public import Joined.Location.OperationPathCap
public import Joined.Location.UniformOneStep

@[expose] public section

namespace Window.Location

open Finset

noncomputable def expansionPath {M : ℕ} (mass : ℕ → ℕ → ℝ) (f : Test M) (j : ℕ) :
    Test (M+j) :=
  _root_.Location.operationPath (Ω := fun k => Row (M+k))
    (fun k => weightedSuffixExpansion (mass k)) f j

noncomputable def uniformExpansionPath {M : ℕ} (f : Test M) (j : ℕ) : Test (M+j) :=
  _root_.Location.operationPath (Ω := fun k => Row (M+k)) (fun _ => suffixExpansion 0) f j

private theorem full_suffix_mono {M d : ℕ} (hd : d ≤ M) (f g : Test M)
    (hfg : ∀ X ∈ slice M d, f X ≤ g X) (X : Row (M+1)) (hX : X.card = d) :
    suffixExpansion 0 f X ≤ suffixExpansion 0 g X := by
  have hC : 0 < Xᶜ.card := by rw [card_compl,Fintype.card_fin,hX]; omega
  have hP : prefixCount 0 Xᶜ < Xᶜ.card := by simpa [prefixCount,initialSegment] using hC
  rw [suffix_expansion_eq_zero_average _ f X hP,suffix_expansion_eq_zero_average _ g X hP]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun z hz =>
    hfg _ (mem_slice.mpr (deleteAt_order_card z X (mem_filter.mp hz).2.2 hX))

/-- Uniform expansions at all intermediate lengths are the single
uniform zero-deletion operator, on the appropriate slice. -/
theorem uniform_expansion_path_eq_deletion {M d : ℕ} (hd : d ≤ M) (f : Test M) :
    ∀ j (X : Row (M+j)), X ∈ slice (M+j) d →
      uniformExpansionPath f j X = deletionTest d f X := by
  intro j
  induction j with
  | zero =>
    intro X hX
    change f X = deletionTest d f X
    let X₀ : Row M := X
    change f X₀ = deletionTest (L := M) d f X₀
    unfold deletionTest
    have h : (slice M M).filter (fun I => X₀ ⊆ I) = {univ} := by
      ext I
      constructor
      · intro hi
        have hc : I.card = M := mem_slice.mp (mem_filter.mp hi).1
        have he : I = univ := eq_of_subset_of_card_le (subset_univ I)
          (by rw [card_univ,Fintype.card_fin,hc])
        simp only [he,mem_singleton]
      · rintro hi
        rw [mem_singleton.mp hi]
        exact mem_filter.mpr ⟨mem_slice.mpr (by simp),subset_univ X₀⟩
    rw [h,sum_singleton,Nat.choose_self,Nat.cast_one,div_one,dite_eq_left (by simp)]
    congr 1
    ext z
    have he : ((univ : Row M).orderEmbOfFin (by simp)) z = z :=
      congrFun (orderEmbOfFin_unique (by simp : (univ : Row M).card = M)
        (f := id) (fun _ => mem_univ _) strictMono_id).symm z
    simp only [compression,mem_filter,mem_univ,true_and,he]
  | succ j ih =>
    intro X hX
    let g := uniformExpansionPath f j
    let f₀ : Test (M+j) := deletionTest d f
    have hdk : d ≤ M+j := hd.trans (Nat.le_add_right M j)
    have he : suffixExpansion 0 g X = suffixExpansion 0 f₀ X :=
      le_antisymm (full_suffix_mono hdk g f₀ (fun Y hY => (ih Y hY).le) X (mem_slice.mp hX))
        (full_suffix_mono hdk f₀ g (fun Y hY => (ih Y hY).ge) X (mem_slice.mp hX))
    change suffixExpansion 0 g X = _
    rw [he, uniform_expansion_eq_deletion hdk f₀ X (mem_slice.mp hX)]
    exact deletion_test_composition hd (Nat.le_add_right _ _) (Nat.le_succ _) f X hX

/-- Every weighted expansion stage is close in L¹ to one uniform
zero-deletion kernel, controlled by the final weighted gain. -/
theorem weighted_expansion_path_l1_le {M d : ℕ} (hd : d ≤ M)
    (mass : ℕ → ℕ → ℝ)
    (hMass : ∀ j, ∑ k ∈ range (M+j),mass j k = 1)
    (hN : ∀ j k, k ∈ range (M+j) → 0 ≤ mass j k)
    (f : Test M) (hf : ShiftedTest (d := d) f) (n : ℕ) :
    ∀ j ≤ n, expectation (slice (M+j) d) (fun X =>
      |expansionPath mass f j X-deletionTest d f X|) ≤
      expectation (slice (M+n) d) (expansionPath mass f n)-expectation (slice M d) f := by
  let op (j : ℕ) (g : Test (M+j)) : Test (M+(j+1)) := weightedSuffixExpansion (mass j) g
  let op₀ (j : ℕ) (g : Test (M+j)) : Test (M+(j+1)) := suffixExpansion 0 g
  have h := _root_.Location.operation_path_l1_le_of_class (fun j => slice (M+j) d)
    op op₀ f n (fun _ g => ShiftedTest (d := d) g) hf
    (fun j g hg => weighted_suffix_expansion_shifted (mass j) (hMass j) (hN j) g hg)
    (fun j g hg => suffix_expansion_shifted 0 (Nat.zero_le _) g hg)
    (fun j g g' hgg X hX => weighted_suffix_expansion_mono (mass j) (hN j) g g' hgg X (mem_slice.mp hX))
    (fun j g hg X hX => weighted_suffix_expansion_dominates_uniform (mass j)
      (hMass j) (hN j) g hg X (mem_slice.mp hX)) (fun j g => by
        have hdj : d ≤ M+j := hd.trans (Nat.le_add_right M j)
        have he : expectation (slice (M+j+1) d) (op₀ j g) =
            expectation (slice (M+j+1) d) (deletionTest d g) := by
          unfold expectation
          congr 1
          exact sum_congr rfl fun X hX => uniform_expansion_eq_deletion hdj g X (mem_slice.mp hX)
        exact he.trans (deletion_test_mean hdj (Nat.le_succ _) g))
  intro j hj
  have hK : expectation (slice (M+j) d) (fun X =>
      |expansionPath mass f j X-deletionTest d f X|) =
      expectation (slice (M+j) d) (fun X =>
        |expansionPath mass f j X-uniformExpansionPath f j X|) := by
    unfold expectation
    congr 1
    refine sum_congr rfl fun X hX => ?_
    change |expansionPath mass f j X-deletionTest d f X| =
      |expansionPath mass f j X-uniformExpansionPath f j X|
    rw [uniform_expansion_path_eq_deletion hd f j X hX]
  rw [hK]
  exact h j hj

end Window.Location

namespace Window.Location

open Finset

/-- A weighted expansion path never shifts any ordered one rightward
when it is traced back to the initial word. -/
theorem weighted_expansion_path_capped {M d : ℕ} (hd : d ≤ M)
    (mass : ℕ → ℕ → ℝ)
    (hMass : ∀ j, ∑ k ∈ range (M+j),mass j k = 1)
    (hN : ∀ j k, k ∈ range (M+j) → 0 ≤ mass j k)
    (f : Test M) (hf : ShiftedTest (d := d) f) :
    ∀ j (X : Row (M+j)) (hX : X.card = d),
      expansionPath mass f j X ≤ f (cappedPlacementRow hd 0 X hX) := by
  have hh := operation_path_capped (N := fun j => M+j) (h := fun _ => 0) hd
    (fun j => weightedSuffixExpansion (mass j)) f hf
    (fun j g X hX B hB => weighted_suffix_expansion_step_le (hd.trans (Nat.le_add_right M j))
      (mass j) (hMass j) (hN j) g X hX B hB)
  intro j X hX
  have h := hh j X hX
  rw [sum_const_zero] at h
  exact h

end Window.Location
