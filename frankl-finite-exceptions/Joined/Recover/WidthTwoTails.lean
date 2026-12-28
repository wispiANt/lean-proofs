module

public import Joined.Recover.WidthGeometry
public import Joined.Recover.WidthRate
public import Joined.Recover.WidthTails

@[expose] public section

open Finset

namespace Window.Recover

/-- Apply the geometric bound by reflecting the indices about a reference
point on the left. -/
theorem width_left_tail (f : ℕ → ℝ) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (I D : ℕ) (hf : ∀ i, 0 ≤ f i) (hstep : ∀ j < I, f j ≤ q*f (j+1)) :
    ∑ j ∈ (range (I+1)).filter (fun j => j+D ≤ I), f j ≤ q^D*f I/(1-q) := by
  classical
  by_cases hD : D ≤ I
  · have hfilter : (range (I+1)).filter (fun j => j+D ≤ I) = range (I-D+1) := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [hfilter]
    have hr := width_tail_of_ratios (fun k => if k ≤ I then f (I-k) else 0)
      q hq₀ hq₁ 0 D (I-D+1) (by simpa using hf I)
      (by
        intro i hi
        simp only [Nat.zero_add]
        by_cases h : i+1 ≤ I
        · rw [ite_eq_left h,ite_eq_left (by omega : i ≤ I)]
          simpa only [show I-(i+1)+1=I-i by omega] using hstep (I-(i+1)) (by omega)
        · have hiI : i=I := by omega
          subst i
          simpa only [show ¬ I+1 ≤ I by omega,ite_false,le_refl,ite_true,Nat.sub_self] using
            mul_nonneg hq₀ (hf 0))
    simp only [Nat.zero_add,Nat.sub_zero] at hr
    have he : (∑ i ∈ range (I-D+1), if D+i ≤ I then f (I-(D+i)) else 0) =
        ∑ i ∈ range (I-D+1), f i := by
      calc
        _ = ∑ i ∈ range (I-D+1), f (I-D-i) := by
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.mp hi
          rw [ite_eq_left (by omega : D+i ≤ I),Nat.sub_sub]
        _ = _ := by simpa only [Nat.add_sub_cancel] using sum_range_reflect f (I-D+1)
    rwa [he] at hr
  · have hfilter : (range (I+1)).filter (fun j => j+D ≤ I) = ∅ := by
      ext j
      simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
      omega
    rw [hfilter,sum_empty]
    exact div_nonneg (mul_nonneg (pow_nonneg hq₀ _) (hf I)) (sub_nonneg.mpr hq₁.le)

/-- The right-tail version, with a finite upper endpoint of the support. -/
theorem width_right_tail (f : ℕ → ℝ) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (J D K : ℕ) (hf : ∀ j, 0 ≤ f j) (hstep : ∀ j, J ≤ j → j < K → f (j+1) ≤ q*f j) :
    ∑ j ∈ Icc (J+D) K, f j ≤ q^D*f J/(1-q) := by
  classical
  by_cases hD : J+D ≤ K
  · let N := K-(J+D)+1
    have hr := width_tail_of_ratios (fun j => if j ≤ K then f j else 0)
      q hq₀ hq₁ J D N (by rw [ite_eq_left (by omega)]; exact hf J)
      (by
        intro i hi
        dsimp [N] at hi
        by_cases h : J+i+1 ≤ K
        · rw [ite_eq_left h,ite_eq_left (by omega : J+i ≤ K)]
          exact hstep _ (by omega) (by omega)
        · have he : J+i=K := by omega
          rw [ite_eq_right h,ite_eq_left (by omega : J+i ≤ K),he]
          exact mul_nonneg hq₀ (hf K))
    have he : ∑ i ∈ range N, (if J + (D + i) ≤ K then f (J+(D+i)) else 0) =
        ∑ j ∈ Icc (J+D) K, f j := by
      refine sum_bij (fun i _ => J+(D+i)) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := mem_range.mp hi
        dsimp [N] at hi'
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro i _ j _ h
        omega
      · intro j hj
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
        exact ⟨j-(J+D),mem_range.mpr (by dsimp [N]; omega),by omega⟩
      · intro i hi
        have hi' := mem_range.mp hi
        dsimp [N] at hi'
        exact ite_eq_left (by omega)
    simpa only [he,ite_eq_left (by omega : J ≤ K)] using hr
  · rw [Icc_eq_empty hD,sum_empty]
    exact div_nonneg (mul_nonneg (pow_nonneg hq₀ _) (hf J)) (sub_nonneg.mpr hq₁.le)

/-- Bound the distant-width count once each distant index lies at least
D steps past one of the two reference widths. -/
theorem width_distant_bound (a : Parameters) (ρ q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (I J D : ℕ)
    (hI : I ∈ feasibleWidths a) (hJ : J ∈ feasibleWidths a)
    (hleft : ∀ j < I, feasibleAtom a j ≤ q*feasibleAtom a (j+1))
    (hright : ∀ j, J ≤ j → j < a.d → feasibleAtom a (j+1) ≤ q*feasibleAtom a j)
    (hdist : ∀ j ∈ (feasibleWidths a).filter (fun j => ((2 : ℕ) : ℝ)*ρ*a.w < |(width a j : ℝ)-a.w|),
      j+D ≤ I ∨ J+D ≤ j) :
    distantAtomMass a ρ ≤ 2*q^D*peakAtom a/(1-q) := by
  classical
  let L := (range (I+1)).filter (fun j => j+D ≤ I)
  let R := Icc (J+D) a.d
  let f := feasibleAtom a
  have hsub : (feasibleWidths a).filter (fun j => ((2 : ℕ) : ℝ)*ρ*a.w < |(width a j : ℝ)-a.w|) ⊆ L ∪ R := by
    intro j hj
    have hjd := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
    rcases hdist j hj with hl | hr
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨hr,by omega⟩)
  have hI' : f I ≤ peakAtom a := by dsimp [f,feasibleAtom]; rw [ite_eq_left hI]; exact peak_atom_dominates a hI
  have hJ' : f J ≤ peakAtom a := by dsimp [f,feasibleAtom]; rw [ite_eq_left hJ]; exact peak_atom_dominates a hJ
  have h : ∑ j ∈ L ∪ R, f j ≤ (∑ j ∈ L, f j) + ∑ j ∈ R, f j := by
    have hh := sum_union_inter (s₁ := L) (s₂ := R) (f := f)
    have hn : 0 ≤ ∑ j ∈ L ∩ R, f j := sum_nonneg fun j _ => feasible_atom_nonneg a j
    linarith only [hh,hn]
  have hl := width_left_tail f q hq₀ hq₁ I D (feasible_atom_nonneg a) hleft
  have hr := width_right_tail f q hq₀ hq₁ J D a.d (feasible_atom_nonneg a) hright
  have hEq : distantAtomMass a ρ =
      ∑ j ∈ (feasibleWidths a).filter (fun j => ((2 : ℕ) : ℝ)*ρ*a.w < |(width a j : ℝ)-a.w|), f j := by
    unfold distantAtomMass
    refine sum_congr rfl fun j hj => ?_
    dsimp [f,feasibleAtom]
    rw [ite_eq_left (mem_filter.mp hj).1]
  calc
    _ = _ := hEq
    _ ≤ ∑ j ∈ L ∪ R, f j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => feasible_atom_nonneg a j)
    _ ≤ (∑ j ∈ L, f j) + ∑ j ∈ R, f j := h
    _ ≤ q^D*f I/(1-q)+q^D*f J/(1-q) := add_le_add hl hr
    _ ≤ q^D*peakAtom a/(1-q)+q^D*peakAtom a/(1-q) := by gcongr
    _ = _ := by ring

end Window.Recover
