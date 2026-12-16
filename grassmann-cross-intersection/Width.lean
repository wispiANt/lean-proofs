module

public import Width.Main

@[expose] public section

/-! Weighted mixed products on the union and intersection sides. -/
noncomputable section
open Module Finset Real FT
open scoped Classical
namespace Width

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r d : ℕ} {j : Fin r → ℕ}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

def factor (F : Finset (Gr K V d)) : ℝ :=
  ((F.card:ℝ) / gaussian K (n-1) d) ^ (1 / slope q d (↑(n)-1))

omit [FiniteDimensional K V] in
lemma center_count (hd : d < n) :
    B q d (↑(n)-1) = (gaussian K (n-1) d:ℝ) := by
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ n),count K (by omega)]

omit [Fintype K] [FiniteDimensional K V] in
lemma center_rank (hd : d < n) : (d:ℝ) ≤ ↑(n)-1 := by
  have : (d:ℝ)+1 ≤ ↑(n) := by exact_mod_cast (show d+1 ≤ n from hd)
  linarith

omit [FiniteDimensional K V] in
lemma factor_empty (hd : 0 < d) (hn : d < n) :
    factor (∅ : Finset (Gr K V d)) = 0 := by
  have h := slope_pos (field_gt_one K) hd (center_rank hn)
  rw [factor,card_empty,Nat.cast_zero,zero_div,zero_rpow (by positivity)]

lemma factor_bound {F : Finset (Gr K V d)} (hd : 0 < d) (hn : d < n)
    (hf : F.Nonempty) :
    0 < factor F ∧ log (factor F) ≤ (width F-(↑(n)-1))*log q := by
  have hq := field_gt_one K
  have hw := width_spec hd hf
  have hl := center_rank hn
  have hh := slope_pos hq hd hl
  have hp := pos hq hw.lo
  have ht := pos hq hl
  rw [factor,← center_count hn,← hw.count]
  refine ⟨rpow_pos_of_pos (div_pos hp ht) _,?_⟩
  rw [log_rpow (div_pos hp ht),log_div hp.ne' ht.ne',one_div,inv_mul_le_iff₀ hh]
  exact tangent hq hw.lo hl

variable (F : ∀ i, Finset (Gr K V (j i)))

theorem weighted (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, n ≤ r*j i) (hc : CrossUnion F) :
    (∏ i, factor (F i)) ≤ 1 ∧ ((∏ i, factor (F i)) = 1 ↔ Extremal F) := by
  by_cases hf : ∀ i, (F i).Nonempty
  · obtain ⟨hb,he,ht⟩ := nonempty F hr hj hn hc hf
    have h i := factor_bound (hj i).1 (hj i).2 (hf i)
    have hp := prod_pos (s := univ) (fun i _ => (h i).1)
    have hq := log_pos (field_gt_one K)
    have hh := sum_le_sum (s := univ) (fun i _ => (h i).2)
    rw [← log_prod (fun i _ => (h i).1.ne'),← sum_mul,sum_sub_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    constructor
    · apply (log_le_log_iff hp zero_lt_one).mp
      rw [log_one]
      exact hh.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hq.le)
    constructor
    · intro h1
      rw [h1,log_one] at hh
      exact he.mp (le_antisymm hb (sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hq)))
    · intro h1
      apply prod_eq_one
      intro i _
      have hcard := (width_spec (hj i).1 (hf i)).count
      rw [ht.mp h1 i,center_count (hj i).2] at hcard
      have p : (0:ℝ) < (F i).card := by exact_mod_cast card_pos.mpr (hf i)
      rw [factor,hcard,div_self p.ne',one_rpow]
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  have h0 : (∏ i, factor (F i)) = 0 :=
    prod_eq_zero (mem_univ i) (by rw [hi,factor_empty (hj i).1 (hj i).2])
  have he : ¬ Extremal F := fun h => (extremal_ne F hj h i).ne_empty hi
  simp [h0,he]

omit [Fintype K] in
lemma annihilator_union (hj : ∀ i, j i ≤ n) (hc : CrossIntersecting F) :
    CrossUnion (fun i => dualFam (F i)) := by
  intro D hd he
  let A := fun i => (annGr (hj i)).symm (D i)
  have h (i) : annGr (hj i) (A i) = D i := Equiv.apply_symm_apply _ _
  have hh := hc A (fun i => (dual_mem (hj i) _).mp (by rw [h]; exact hd i))
  let C : Submodule K V := ⨅ i, (A i).val
  have hl : (⨆ i, (D i).val) ≤ C.dualAnnihilator := by
    refine iSup_le fun i => ?_
    rw [← h i]
    exact Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (iInf_le _ i)
  rw [he] at hl
  have hb := Submodule.dualAnnihilator_eq_top_iff.mp (top_unique hl)
  exact Nat.not_succ_le_zero 0 (hh.trans_eq (Submodule.finrank_eq_zero.mpr hb))

/-- The weighted star product. The weights use the *codimensions*. -/
theorem weighted_star (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, r*j i ≤ (r-1)*n) (hc : CrossIntersecting F) :
    let P := ∏ i, ((F i).card / (gaussian K (n-1) (j i-1):ℝ)) ^
      (1 / slope q (n-j i) (↑(n)-1))
    P ≤ 1 ∧ (P = 1 ↔ FT.Extremal F) := by
  intro P
  let G := fun i => dualFam (F i)
  have hle i := (hj i).2.le
  have hg := annihilator_union F hle hc
  have hk i : 0 < n-j i ∧ n-j i < finrank K (Dual K V) := by
    rw [Subspace.dual_finrank_eq]; have := hj i; omega
  have hd i : finrank K (Dual K V) ≤ r*(n-j i) := by
    rw [Subspace.dual_finrank_eq,Nat.mul_sub]
    have h := hn i
    rw [Nat.sub_mul,one_mul] at h
    have := Nat.le_mul_of_pos_left (n) (show 0 < r by omega)
    omega
  have eq i : gaussian K (finrank K (Dual K V)-1) (n-j i) =
      gaussian K (n-1) (j i-1) := by
    have := hj i
    rw [Subspace.dual_finrank_eq,symmetry K (show n-j i ≤ n-1 by omega),
      show n-1-(n-j i) = j i-1 by omega]
  have he : P = ∏ i, factor (G i) := by
    refine prod_congr rfl fun i _ => ?_
    rw [factor,eq,dual_card _ (hle i),Subspace.dual_finrank_eq]
  rw [he]
  obtain ⟨hb,heq⟩ := weighted G hr hk hd hg
  refine ⟨hb,?_⟩
  constructor
  · intro h
    have hx := heq.mp h
    have hf := extremal_ne G hk hx
    have ht := (nonempty G hr hk hd hg hf).2.2.mp hx
    apply (frankl_tokushige F hr hj hn hc).2.mp
    apply prod_congr rfl
    intro i _
    have h1 := (width_spec (hk i).1 (hf i)).count
    rw [ht i,center_count (hk i).2,eq,dual_card _ (hle i)] at h1
    exact (Nat.cast_injective (R := ℝ) h1).symm
  · intro h
    rw [← he]
    obtain ⟨A⟩ := gr_nonempty ((hj ⟨0,by omega⟩).1.trans_le (hj ⟨0,by omega⟩).2.le)
    have hh := extremal_ratios ((FT.extremal_iff F).mp h) (fun i _ => hj i)
    unfold P
    apply prod_eq_one
    intro i hi
    have h1 := hh i hi
    rw [ratio_card _ (hle i) A,card_star_gaussian A (hj i).1 (hle i)] at h1
    rw [h1,one_rpow]

end Width
