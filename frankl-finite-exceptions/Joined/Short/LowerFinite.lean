module

public import Joined.Short.Quadrature
public import Joined.Short.RecoveryClip

@[expose] public section

/-! §30.2 in finite form: comparison with the block at the same width. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a} {q : PrecisionScore a.n} {D : Family a.n}
  {M L : ℕ} {Ω C c E hi lo : ℝ}

/-- An average over the slice is the weighted sum of the rank averages. -/
theorem slice_by_ranks (b : Split a) (f : Row a.n → ℝ) :
    expectation (slice a.n a.d) f =
      ∑ j ∈ (slice a.n a.d).image b.offset, b.W j * expectation (b.rank j) f := by
  classical
  have h (j : ℤ) : b.W j * expectation (b.rank j) f =
      (∑ X ∈ b.rank j, f X) / (slice a.n a.d).card := by
    unfold Split.W expectation
    by_cases hc : ((b.rank j).card : ℝ) = 0
    · have : b.rank j = ∅ := card_eq_zero.mp (by exact_mod_cast hc)
      simp [this]
    · field_simp
  simp only [h]
  rw [← sum_div]
  unfold expectation
  congr 1
  exact (sum_fiberwise_of_maps_to (fun X hX => mem_image_of_mem _ hX) f).symm

theorem weight_nonneg (b : Split a) (j : ℤ) : 0 ≤ b.W j := by unfold Split.W; positivity

open Classical in
/-- Rows above the clip have a very negative residual outside the bad event. -/
theorem escape_le (h : RecoveryFacts b q D M L Ω C c E) (hl : 0 ≤ lo) (hl' : lo ≤ b.P / 20) :
    expectation (slice a.n a.d)
      (fun X => if (L : ℤ) < b.offset X ∧ -lo ≤ q.residual b X then (1 : ℝ) else 0) ≤
    expectation (univ : Finset (ChainOrders b)) (fun o => if Good b q M L o then (0 : ℝ) else 1) := by
  let pb := expectation (univ : Finset (ChainOrders b))
    (fun o => if Good b q M L o then (0 : ℝ) else 1)
  have hpb : 0 ≤ pb := div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    (Nat.cast_nonneg _)
  have hLf : Feasible b L := h.feasible_clip L (by omega) le_rfl
  change _ ≤ pb
  have hrank (j : ℤ) (hj : j ∈ (slice a.n a.d).image b.offset) :
      expectation (b.rank j)
        (fun X => if (L : ℤ) < b.offset X ∧ -lo ≤ q.residual b X then (1 : ℝ) else 0) ≤ pb := by
    by_cases hjL : (L : ℤ) < j
    · obtain ⟨X, hX, hXj⟩ := mem_image.mp hj
      have hne : (b.rank j).Nonempty := ⟨X, mem_filter.mpr ⟨hX, hXj⟩⟩
      have hjf : Feasible b j := by
        have hb := rank_bounds h.hm h.hK hne
        unfold Feasible
        omega
      rw [← chain_rank_law h.hm h.hK hjf (fun X =>
        if (L : ℤ) < b.offset X ∧ -lo ≤ q.residual b X then (1 : ℝ) else 0)]
      refine expectation_mono _ fun o _ => ?_
      by_cases hres : -lo ≤ q.residual b ((chainOfOrders o).row j)
      · have hanti := residual_antitone h.hm h.score.step o hjL.le hLf hjf
        have hbad : ¬ Good b q M L o := by
          intro ho
          have hr := abs_le.mp (residual_of_close h.hm ho.1 hLf (by omega) le_rfl)
          have hz := abs_le.mp ho.2
          have hint := abs_le.mp h.score.intercept
          have hlarge := h.large
          have hlong := h.long
          have hP := h.P_pos
          have hc : ((L : ℤ) : ℝ) = L := by simp
          rw [hc] at hr
          linarith [hr.2, hz.2, hint.2]
        rw [if_neg hbad]
        split_ifs <;> norm_num
      · rw [if_neg (fun hh => hres hh.2)]
        split_ifs <;> norm_num
    · have : expectation (b.rank j) (fun X =>
          if (L : ℤ) < b.offset X ∧ -lo ≤ q.residual b X then (1 : ℝ) else 0) = 0 := by
        unfold expectation
        rw [sum_eq_zero, zero_div]
        intro X hX
        have hXj : b.offset X = j := (mem_filter.mp hX).2
        rw [if_neg (fun hh => hjL (hXj ▸ hh.1))]
      rw [this]; exact hpb
  rw [slice_by_ranks b]
  calc
    _ ≤ ∑ j ∈ (slice a.n a.d).image b.offset, b.W j * pb :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrank j hj) (weight_nonneg b j)
    _ = expectation (slice a.n a.d) (fun _ => pb) := by
      rw [slice_by_ranks b]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨X, hX, hXj⟩ := mem_image.mp hj
      have hne : (b.rank j).Nonempty := ⟨X, mem_filter.mpr ⟨hX, hXj⟩⟩
      rw [expectation_const hne]
    _ ≤ pb := by
      rcases (slice a.n a.d).eq_empty_or_nonempty with he | hne
      · rw [he]; simpa [expectation] using hpb
      · rw [expectation_const hne]

theorem clip_signedSum {M L : ℕ} (f : ℤ → ℝ) {T : ℤ} (h₁ : -(M : ℤ) ≤ T) (h₂ : T ≤ L) :
    ∑ j ∈ Ioc (-(M : ℤ)) L, f j * ((if j ≤ T then (1 : ℝ) else 0) - (if j ≤ 0 then 1 else 0)) =
      signedSum f T := by
  classical
  unfold signedSum
  have e₁ : ∑ j ∈ Ioc 0 T, f j = ∑ j ∈ Ioc (-(M : ℤ)) L, if 0 < j ∧ j ≤ T then f j else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_filter, mem_Ioc]; omega
  have e₂ : ∑ j ∈ Ioc T 0, f j = ∑ j ∈ Ioc (-(M : ℤ)) L, if T < j ∧ j ≤ 0 then f j else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_filter, mem_Ioc]; omega
  rw [e₁, e₂, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases p : j ≤ T <;> by_cases r : j ≤ 0
  · simp [p, r, not_lt.mpr p, not_lt.mpr r]
  · simp [p, r, not_le.mp r]
  · simp [p, r, not_le.mp p]
  · simp [p, r]

open Classical in
/-- **Finite comparison with the block.** -/
theorem block_comparison (h : RecoveryFacts b q D M L Ω C c E) (hD : D ⊆ slice a.n a.d)
    (hblock : ((slice a.n a.d).filter fun X => b.offset X ≤ 0).card ≤ D.card)
    (hh : 0 ≤ hi) (hl : 0 < lo) (hl' : lo ≤ b.P / 20) :
    0 ≤ expectation (univ : Finset (ChainOrders b))
        (fun o => signedSum b.W (modifiedCutoff b q D hi lo M L o)) +
      expectation (slice a.n a.d)
        (fun X => if q.normalized b X < -(lo / b.P) then familyTest D X else 0) +
      expectation (univ : Finset (ChainOrders b))
        (fun o => if Good b q M L o then (0 : ℝ) else 1) := by
  have hP := h.P_pos
  let S := slice a.n a.d
  let pass (X : Row a.n) : ℝ := if modifiedPass b q D hi lo M L (b.offset X) X then 1 else 0
  let low (X : Row a.n) : ℝ := if b.offset X ≤ 0 then 1 else 0
  let trim (X : Row a.n) : ℝ := if q.normalized b X < -(lo / b.P) then familyTest D X else 0
  let esc (X : Row a.n) : ℝ :=
    if (L : ℤ) < b.offset X ∧ -lo ≤ q.residual b X then (1 : ℝ) else 0
  have hsum : 0 ≤ expectation S (fun X => familyTest D X - low X) := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rw [sum_sub_distrib]
    have e₁ : ∑ X ∈ S, familyTest D X = D.card := by
      simp only [familyTest]
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hD]
    have e₂ : ∑ X ∈ S, low X = (S.filter fun X => b.offset X ≤ 0).card := sum_boole _ _
    rw [e₁, e₂]
    exact sub_nonneg.mpr (by exact_mod_cast hblock)
  have hpt (X : Row a.n) : familyTest D X - low X ≤ (pass X - low X) + trim X + esc X := by
    have p₁ : 0 ≤ pass X := by dsimp only [pass]; split_ifs <;> norm_num
    have p₂ : 0 ≤ trim X := by dsimp only [trim, familyTest]; split_ifs <;> norm_num
    have p₃ : 0 ≤ esc X := by dsimp only [esc]; split_ifs <;> norm_num
    by_cases hX : X ∈ D
    · have hf : familyTest D X = 1 := if_pos hX
      by_cases hr : -lo ≤ q.residual b X
      · by_cases hjL : (L : ℤ) < b.offset X
        · have : esc X = 1 := if_pos ⟨hjL, hr⟩
          linarith
        · have : pass X = 1 := if_pos (Or.inr ⟨not_lt.mp hjL, Or.inr ⟨hX, hr⟩⟩)
          linarith
      · have hn : q.normalized b X < -(lo / b.P) := by
          unfold PrecisionScore.normalized
          rw [← neg_div]
          exact div_lt_div_of_pos_right (not_le.mp hr) hP
        have : trim X = 1 := (if_pos hn).trans hf
        linarith
    · have : familyTest D X = 0 := if_neg hX
      linarith
  have hmain : expectation S (fun X => pass X - low X) =
      expectation (univ : Finset (ChainOrders b))
        (fun o => signedSum b.W (modifiedCutoff b q D hi lo M L o)) := by
    have hrank (j : ℤ) (hj : j ∈ Ioc (-(M : ℤ)) L) :
        expectation (b.rank j) (fun X => pass X - low X) =
        expectation (univ : Finset (ChainOrders b)) (fun o =>
          (if j ≤ modifiedCutoff b q D hi lo M L o then (1 : ℝ) else 0) -
            (if j ≤ 0 then 1 else 0)) := by
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hj
      have hf := h.feasible_clip j h₁.le h₂
      rw [← chain_rank_law h.hm h.hK hf]
      unfold expectation
      congr 1
      refine sum_congr rfl fun o _ => ?_
      dsimp only [pass, low]
      rw [chain_offset h.hm o hf]
      congr 1
      exact if_congr (le_modifiedCutoff_iff h.hm h.shifted h.score.step h.feasible_clip o h₁ h₂).symm
        rfl rfl
    have hzero (j : ℤ) (hj : j ∉ Ioc (-(M : ℤ)) L) :
        b.W j * expectation (b.rank j) (fun X => pass X - low X) = 0 := by
      have : expectation (b.rank j) (fun X => pass X - low X) = 0 := by
        unfold expectation
        rw [sum_eq_zero, zero_div]
        intro X hX
        have hXj : b.offset X = j := (mem_filter.mp hX).2
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hj
        dsimp only [pass, low]
        rw [hXj]
        rcases hj with hj | hj
        · have hp : modifiedPass b q D hi lo M L j X := Or.inl hj
          rw [if_pos hp, if_pos (by omega)]; norm_num
        · have hn : ¬ modifiedPass b q D hi lo M L j X := by
            rintro (hh | ⟨hh, _⟩) <;> omega
          rw [if_neg hn, if_neg (by omega)]; norm_num
      rw [this, mul_zero]
    have hempty (j : ℤ) (hj : j ∉ S.image b.offset) :
        b.W j * expectation (b.rank j) (fun X => pass X - low X) = 0 := by
      have : b.rank j = ∅ := by
        refine eq_empty_of_forall_notMem fun X hX => hj ?_
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hX
        exact mem_image.mpr ⟨X, h₁, h₂⟩
      rw [this]; simp [expectation]
    rw [slice_by_ranks b]
    calc
      _ = ∑ j ∈ S.image b.offset ∪ Ioc (-(M : ℤ)) L,
          b.W j * expectation (b.rank j) (fun X => pass X - low X) :=
        sum_subset subset_union_left fun j _ hj => hempty j hj
      _ = ∑ j ∈ Ioc (-(M : ℤ)) L, b.W j * expectation (b.rank j) (fun X => pass X - low X) :=
        (sum_subset subset_union_right fun j _ hj => hzero j hj).symm
      _ = ∑ j ∈ Ioc (-(M : ℤ)) L, expectation (univ : Finset (ChainOrders b)) (fun o =>
          b.W j * ((if j ≤ modifiedCutoff b q D hi lo M L o then (1 : ℝ) else 0) -
            (if j ≤ 0 then 1 else 0))) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hrank j hj, expectation_const_mul]
      _ = _ := by
        rw [← expectation_sum]
        unfold expectation
        congr 1
        refine sum_congr rfl fun o _ => ?_
        obtain ⟨h₁, h₂⟩ := modifiedCutoff_bounds (q := q) (D := D) (hi := hi) (lo := lo) (M := M)
          (L := L) o
        exact clip_signedSum b.W h₁ h₂
  have h₁ := hsum.trans (expectation_mono S fun X _ => hpt X)
  rw [expectation_add, expectation_add, hmain] at h₁
  have h₂ := escape_le h hl.le hl'
  change expectation S esc ≤ _ at h₂
  change 0 ≤ _ + expectation S trim + _
  linarith

end WindowShort
