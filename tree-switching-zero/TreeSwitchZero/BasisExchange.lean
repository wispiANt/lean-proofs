module

public import TreeSwitchZero.PairedSpace

@[expose] public section


/-! Reexpress all labelled basis fractions in bases containing a
prescribed label, by expanding its linear form in the original basis. -/
namespace TreeSwitchZero.Residue.Forms
open Submodule Substitution Finset MvPolynomial
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (A : Paired I) (ha : ∀ i b, A i (i,b) ≠ 0)

lemma replaced_spans {s : Finset (Label I)} {c : Label I → ℝ} {b j : Label I}
    (e : ∑ i ∈ s, c i • arrangement A i = arrangement A b)
    (hj : j ∈ s) (hc : c j ≠ 0) :
    span ℝ (arrangement A '' (s : Set (Label I))) ≤
      span ℝ (arrangement A '' (↑(insert b (s.erase j)) : Set (Label I))) := by
  let W := span ℝ (arrangement A '' (↑(insert b (s.erase j)) : Set (Label I)))
  have keep (i : Label I) (hi : i ∈ s.erase j) : arrangement A i ∈ W :=
    subset_span ⟨i,mem_insert_of_mem hi,rfl⟩
  refine span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  change arrangement A i ∈ W
  by_cases h : i = j
  · subst i
    have rest : (∑ k ∈ s.erase j, c k • arrangement A k) ∈ W :=
      Submodule.sum_mem _ fun k hk => W.smul_mem _ (keep k hk)
    have hb : arrangement A b ∈ W := subset_span ⟨b,mem_insert_self _ _,rfl⟩
    rw [← e, ← add_sum_erase _ _ hj] at hb
    have z := W.sub_mem hb rest
    rw [add_sub_cancel_right] at z
    simpa only [inv_smul_smul₀ hc] using W.smul_mem (c j)⁻¹ z
  · exact keep i (mem_erase.mpr ⟨h,hi⟩)

include ha
lemma ratio_replace (s : Finset (Label I)) (b : Label I) (hb : b ∉ s)
    (i : Label I) (hi : i ∈ s) :
    basisValue A (insert b (s.erase i)) =
      inc (arrangement A i) * (basisValue A s / inc (arrangement A b)) := by
  have hn := inc_ne (arrangement_ne A ha i)
  have hne := inc_ne (arrangement_ne A ha b)
  have hrest : inc (∏ k ∈ s.erase i, arrangement A k) ≠ 0 :=
    inc_ne (prod_ne_zero_iff.mpr fun k _ => arrangement_ne A ha k)
  rw [basisValue, basisValue, prod_insert (fun h => hb (mem_of_mem_erase h)),
    ← mul_prod_erase s (arrangement A) hi, map_mul, map_mul]
  field_simp

theorem exchange_span (b : Label I) : space A ≤
    span ℝ {z | ∃ B : Finset (Label I), B.card = Fintype.card (Col I) ∧
      Lin (Col I) ℝ ≤ span ℝ (arrangement A '' (B : Set (Label I))) ∧
      b ∈ B ∧ z = basisValue A B} := by
  apply span_le.mpr
  rintro _ ⟨s,hs,sp,rfl⟩
  by_cases hb : b ∈ s
  · exact subset_span ⟨s,hs,sp,hb,rfl⟩
  obtain ⟨c,e⟩ := (mem_span_image_finset_iff_exists_fun' ℝ).mp (sp (arrangement_lin A b))
  have eq : ∑ i ∈ s, c i • basisValue A (insert b (s.erase i)) = basisValue A s := by
    calc
      _ = ∑ i ∈ s, inc (c i • arrangement A i) * (basisValue A s / inc (arrangement A b)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [ratio_replace A ha s b hb i hi, real_smul, smul_eq_C_mul, map_mul, mul_assoc]
        rfl
      _ = _ := by rw [← sum_mul, ← map_sum, e, mul_div_cancel₀ _ (inc_ne (arrangement_ne A ha b))]
  rw [← eq]
  apply Submodule.sum_mem
  intro i hi
  by_cases hc : c i = 0
  · rw [hc,zero_smul]; exact zero_mem _
  apply Submodule.smul_mem
  refine subset_span ⟨insert b (s.erase i), ?_, sp.trans (replaced_spans A e hi hc),
    mem_insert_self _ _,rfl⟩
  rw [card_insert_of_notMem (fun h => hb (mem_of_mem_erase h)),card_erase_add_one hi,hs]

end
end TreeSwitchZero.Residue.Forms
