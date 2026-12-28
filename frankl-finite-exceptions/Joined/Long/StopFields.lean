module

public import Joined.Long.FirstStop
public import Joined.Long.LocalFields
public import Joined.Long.MaskedTime

@[expose] public section

/-! The fields of the first stop in §33.5, with the same mask on both sums, and their value
at the stop. The averages over supersets become averages over disjoint rows, so that the
difference of the two fields is the masked time times the local mass, up to the error
of `first_stop_error`. -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

/-- The main term: all increments have the same sign, so the error is relative. -/
theorem masked_shift_sum {m I g : ℤ → ℝ} {N : ℤ} (hI : Antitone I) (hm : ∀ z, 0 ≤ m z) (t : ℤ)
    {d ε : ℝ} (hg : ∀ z ∈ Icc (-N) N, |g z - d| ≤ ε) :
    |∑ z ∈ Icc (-N) N, m z * (I (z - t) - I z) * g z - maskedTime m I N t * d| ≤
      ε * |maskedTime m I N t| := by
  have habs : ∑ z ∈ Icc (-N) N, |m z * (I (z - t) - I z)| = |maskedTime m I N t| := by
    unfold maskedTime
    rcases le_total 0 t with h | h
    · have h0 (z) : 0 ≤ m z * (I (z - t) - I z) :=
        mul_nonneg (hm z) (sub_nonneg.mpr (hI (by omega)))
      rw [abs_of_nonneg (sum_nonneg fun z _ => h0 z)]
      exact sum_congr rfl fun z _ => abs_of_nonneg (h0 z)
    · have h0 (z) : m z * (I (z - t) - I z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hm z) (sub_nonpos.mpr (hI (by omega)))
      rw [abs_of_nonpos (sum_nonpos fun z _ => h0 z), ← sum_neg_distrib]
      exact sum_congr rfl fun z _ => abs_of_nonpos (h0 z)
  rw [← habs, maskedTime, sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  rw [← mul_sub, abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hg z hz) (abs_nonneg _)

/-- The value at a stop `t`, for arbitrary finite families `s z` of second rows. -/
theorem stop_value {Y : Type*} (s : ℤ → Finset Y) {m I : ℤ → ℝ} {N : ℤ} (hI : Antitone I)
    (hm : ∀ z, 0 ≤ m z) (χ p f : ℤ → Y → ℝ) (hχ : ∀ z y, 0 ≤ χ z y)
    (t : ℤ) {d ε : ℝ} (hg : ∀ z ∈ Icc (-N) N, |𝔼 y ∈ s z, χ z y - d| ≤ ε) :
    |∑ z ∈ Icc (-N) N, m z * 𝔼 y ∈ s z, χ z y * ((p z y - I z) - (f z y - I (z - t))) -
        maskedTime m I N t * d| ≤
      ε * |maskedTime m I N t| +
        ∑ z ∈ Icc (-N) N, 𝔼 y ∈ s z, m z * χ z y * |p z y - f z y| := by
  have e (z : ℤ) : m z * 𝔼 y ∈ s z, χ z y * ((p z y - I z) - (f z y - I (z - t))) =
      m z * (I (z - t) - I z) * 𝔼 y ∈ s z, χ z y + 𝔼 y ∈ s z, m z * χ z y * (p z y - f z y) := by
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_congr rfl fun y _ => by ring
  simp only [e]
  rw [sum_add_distrib, add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add (masked_shift_sum hI hm t hg) ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  refine (abs_expect_le _ _).trans (expect_le_expect fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hm z) (hχ z y))]

theorem sum_fin_offset (N : ℕ) (F : ℤ → ℝ) :
    ∑ j : Fin (2 * N + 1), F ((j : ℤ) - N) = ∑ z ∈ Icc (-(N : ℤ)) N, F z := by
  refine sum_bij (fun j _ => (j : ℤ) - N) (fun j _ => ?_) (fun i _ j _ h => ?_) (fun z hz => ?_)
    fun _ _ => rfl
  · have := j.isLt; exact mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Fin.ext (by have : (i : ℤ) - N = (j : ℤ) - N := h; omega)
  · have := mem_Icc.mp hz
    exact ⟨⟨(z + N).toNat, by omega⟩, mem_univ _, by
      change (((z + N).toNat : ℕ) : ℤ) - N = z; omega⟩

/-- A sum over the second offset, for a mask that vanishes far out. -/
theorem sum_shift_mask {m F : ℤ → ℝ} {N : ℕ} {i : ℤ} (hm : ∀ z, m z ≠ 0 → |z| + |i| ≤ N) :
    ∑ l ∈ Icc (-(N : ℤ)) N, m (i + l) * F l = ∑ z ∈ Icc (-(N : ℤ)) N, m z * F (z - i) := by
  have hz (z : ℤ) (h : m z ≠ 0) : z ∈ Icc (-(N:ℤ)) N ∧ z - i ∈ Icc (-(N:ℤ)) N := by
    have h1 := hm z h
    have h2 := abs_le.mp (le_refl |z|)
    have h3 := abs_le.mp (le_refl |i|)
    exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine sum_bij_ne_zero (fun l _ _ => i + l) (fun l _ h => (hz _ (left_ne_zero_of_mul h)).1)
    (fun _ _ _ _ _ _ h => add_left_cancel h) (fun z _ h => ?_) fun l _ _ => by
      rw [add_sub_cancel_left]
  exact ⟨z - i, (hz z (left_ne_zero_of_mul h)).2, by rwa [add_sub_cancel], add_sub_cancel _ _⟩

variable {a : Parameters} (b : Split a)

open Classical in
/-- The fields `𝖲𝗎𝗉` and `𝖣𝗂𝗌` of §33.5 with the mask `χ (z / R)` on the aggregate offset. Here
`p z` is the trial probability and `test l` the test of the second row at offset `l`. -/
noncomputable def stopFields (c : Fin a.n → ℝ) (P R : ℝ) (χ : ℝ → ℝ) (I : ℤ → ℝ) (N : ℕ)
    (p : ℤ → Row a.n → ℝ) (test : ℤ → Row a.n → Prop) : LocalFields a where
  count := 2 * N + 1
  sup j := let z : ℤ := (j : ℤ) - N
    ⟨.contains, (2 * (b.K : ℤ) + z).toNat, (2 * (b.g : ℤ) - z).toNat,
      fun A => χ (z / R) * (χ (score c A / P) * (p z A - I z)), 0⟩
  dis j := let l : ℤ := (j : ℤ) - N
    ⟨.avoids, ((b.K : ℤ) + l).toNat, ((b.g : ℤ) - l).toNat,
      fun Y => (if test l Y then 1 else 0) - I l, 0⟩
  place j := (j : ℤ) - N

/-- The disjoint second rows of offset `l`. -/
noncomputable def secondRows (o : ChainOrders b) (i l : ℤ) : Finset (Row b.m × Row b.N) :=
  hiddenPartRows .avoids ((b.K : ℤ) + l).toNat (orderedPrefix o.1 ((b.K : ℤ) + i).toNat) ×ˢ
    hiddenPartRows .avoids ((b.g : ℤ) - l).toNat (orderedPrefix o.2 ((b.g : ℤ) - i).toNat)

theorem containing_as_disjoint {n k d : ℕ} (X : Row n) (hk : X.card = k) (hkd : k ≤ d)
    (g : Row n → ℝ) : 𝔼 A ∈ hiddenPartRows .contains d X, g A =
      𝔼 Y ∈ hiddenPartRows .avoids (d - k) X, g (X ∪ Y) := by
  refine Eq.trans (expect_congr ?_ fun _ _ => rfl)
    ((expect_supersets_by_extensions X hk hkd g).trans (expect_congr ?_ fun _ _ => rfl))
  · ext Y; simp only [hiddenPartRows, mem_filter]
  · ext Y
    simp only [hiddenPartRows, mem_filter, Window.slice, mem_powersetCard, subset_univ, true_and,
      subset_compl_iff_disjoint_left]
    exact and_comm

theorem rank_pair_union (hm : b.m ≤ a.n) (X Y : RowPair b.m b.N) :
    rankPairRow b hm (X.1 ∪ Y.1, X.2 ∪ Y.2) = rankPairRow b hm X ∪ rankPairRow b hm Y := by
  classical
  ext x
  simp only [rankPairRow, mem_union, mem_map]
  constructor
  · rintro (⟨y, h | h, e⟩ | ⟨y, h | h, e⟩)
    · exact Or.inl (Or.inl ⟨y, h, e⟩)
    · exact Or.inr (Or.inl ⟨y, h, e⟩)
    · exact Or.inl (Or.inr ⟨y, h, e⟩)
    · exact Or.inr (Or.inr ⟨y, h, e⟩)
  · rintro ((⟨y, h, e⟩ | ⟨y, h, e⟩) | (⟨y, h, e⟩ | ⟨y, h, e⟩))
    · exact Or.inl ⟨y, Or.inl h, e⟩
    · exact Or.inr ⟨y, Or.inl h, e⟩
    · exact Or.inl ⟨y, Or.inr h, e⟩
    · exact Or.inr ⟨y, Or.inr h, e⟩

/-- A second row in the ground set. -/
noncomputable def secondRow (hm : b.m ≤ a.n) (Y : Row b.m × Row b.N) : Row a.n := rankPairRow b hm Y

theorem second_row_disjoint (hm : b.m ≤ a.n) {o : ChainOrders b} {i l : ℤ}
    {Y : Row b.m × Row b.N} (hY : Y ∈ secondRows b o i l) :
    Disjoint ((chainOfOrders o).row i) (secondRow b hm Y) := by
  classical
  rw [chain_row_as_rank_pair hm, secondRow, rankPairRow_disjoint_iff]
  obtain ⟨h1, h2⟩ := mem_product.mp hY
  simp only [hiddenPartRows, mem_filter] at h1 h2
  exact ⟨h1.2, h2.2⟩

theorem score_disjoint_union {n : ℕ} (c : Fin n → ℝ) {X Y : Row n} (h : Disjoint X Y) :
    score c (X ∪ Y) = score c X + score c Y := sum_union h

/-- Room for the stop at `i` and the aggregate at `z`. -/
structure StopRoom (i z : ℤ) : Prop where
  inside : 0 ≤ (b.K : ℤ) + i ∧ (b.K : ℤ) + i ≤ b.m
  outside : 0 ≤ (b.g : ℤ) - i ∧ (b.g : ℤ) - i ≤ b.N
  second_inside : 0 ≤ (b.K : ℤ) + (z - i)
  second_outside : 0 ≤ (b.g : ℤ) - (z - i)

/-- An average over supersets of the row at `i` is an average over second rows. -/
theorem superset_average (hm : b.m ≤ a.n) (o : ChainOrders b) {i z : ℤ} (h : StopRoom b i z)
    (F : Row b.m → Row b.N → ℝ) :
    𝔼 A ∈ hiddenPartRows .contains (2 * (b.K : ℤ) + z).toNat
        (orderedPrefix o.1 ((b.K : ℤ) + i).toNat),
      𝔼 B ∈ hiddenPartRows .contains (2 * (b.g : ℤ) - z).toNat
        (orderedPrefix o.2 ((b.g : ℤ) - i).toNat), F A B =
    𝔼 Y ∈ secondRows b o i (z - i), F (orderedPrefix o.1 ((b.K : ℤ) + i).toNat ∪ Y.1)
      (orderedPrefix o.2 ((b.g : ℤ) - i).toNat ∪ Y.2) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  have e1 : (2 * (b.K : ℤ) + z).toNat - ((b.K : ℤ) + i).toNat = ((b.K : ℤ) + (z - i)).toNat := by omega
  have e2 : (2 * (b.g : ℤ) - z).toNat - ((b.g : ℤ) - i).toNat = ((b.g : ℤ) - (z - i)).toNat := by omega
  rw [secondRows, expect_product, containing_as_disjoint (orderedPrefix o.1 _)
    (prefix_permutation_card o.1 (show ((b.K : ℤ) + i).toNat ≤ b.m by omega)) (by omega), e1]
  refine expect_congr rfl fun A _ => ?_
  rw [containing_as_disjoint (orderedPrefix o.2 _)
    (prefix_permutation_card o.2 (show ((b.g : ℤ) - i).toNat ≤ b.N by omega)) (by omega), e2]

open Classical in
/-- The value of the fields at the row of offset `i`. -/
theorem stop_fields_value (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) {P R : ℝ} {χ u : ℝ → ℝ} (I : ℤ → ℝ)
    (N : ℕ) (p : ℤ → Row a.n → ℝ) (test : ℤ → Row a.n → Prop)
    (o : ChainOrders b) (i : ℤ)
    (hroom : ∀ z ∈ Icc (-(N : ℤ)) N, χ (z / R) ≠ 0 → StopRoom b i z)
    (hmask : ∀ z : ℤ, χ (z / R) ≠ 0 → |z| + |i| ≤ N) (hi : 0 ≤ (b.K : ℤ) + i ∧ (b.K : ℤ) + i ≤ b.m) :
    let X := (chainOfOrders o).row i
    (stopFields b c P R χ I N p test).value b c P R χ u X = u (score c X / P) *
      ∑ z ∈ Icc (-(N : ℤ)) N, χ (z / R) * 𝔼 Y ∈ secondRows b o i (z - i),
        χ (score c X / P + score c (secondRow b hm Y) / P) *
          ((p z (X ∪ secondRow b hm Y) - I z) -
            ((if test (z - i) (secondRow b hm Y) then 1 else 0) - I (z - i))) := by
  intro X
  have hX : X = rankPairRow b hm (orderedPrefix o.1 ((b.K : ℤ) + i).toNat,
      orderedPrefix o.2 ((b.g : ℤ) - i).toNat) := chain_row_as_rank_pair hm o i
  unfold LocalFields.value
  congr 1
  have hsup : ∑ j, ((stopFields b c P R χ I N p test).sup j).value b X =
      ∑ z ∈ Icc (-(N : ℤ)) N, χ (z / R) * 𝔼 Y ∈ secondRows b o i (z - i),
        χ (score c X / P + score c (secondRow b hm Y) / P) *
          (p z (X ∪ secondRow b hm Y) - I z) := by
    rw [← sum_fin_offset]
    refine sum_congr rfl fun j _ => ?_
    have hj : (j : ℤ) - N ∈ Icc (-(N:ℤ)) N := by
      have : (j : ℕ) < 2 * N + 1 := j.isLt
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    set z : ℤ := (j : ℤ) - N with hz
    rw [hX, hidden_field_value_coordinates b hm]
    change 𝔼 A ∈ hiddenPartRows .contains (2 * (b.K : ℤ) + z).toNat _,
      𝔼 B ∈ hiddenPartRows .contains (2 * (b.g : ℤ) - z).toNat _,
        χ (z / R) * (χ (score c (rankPairRow b hm (A, B)) / P) *
          (p z (rankPairRow b hm (A, B)) - I z)) = _
    by_cases h0 : χ (z / R) = 0
    · simp [h0]
    · rw [superset_average b hm o (hroom z hj h0) fun A B => χ (z / R) *
        (χ (score c (rankPairRow b hm (A, B)) / P) * (p z (rankPairRow b hm (A, B)) - I z)),
        mul_expect]
      refine expect_congr rfl fun Y hY => ?_
      have h1 := second_row_disjoint b hm hY
      rw [chain_row_as_rank_pair hm] at h1
      rw [rank_pair_union b hm (_, _) Y]
      change χ (z / R) * (χ (score c (_ ∪ secondRow b hm Y) / P) * _) = _
      rw [score_disjoint_union c h1, add_div]
      rfl
  have hoff : rowOffset b X = i := row_offset_chain hm o hi.1 hi.2
  have hdis : ∑ j, χ (rowOffset b X / R + (stopFields b c P R χ I N p test).place j / R) *
        (HiddenField.mul ((stopFields b c P R χ I N p test).dis j) c P
          fun y => χ (score c X / P + y)).value b X =
      ∑ z ∈ Icc (-(N : ℤ)) N, χ (z / R) * 𝔼 Y ∈ secondRows b o i (z - i),
        χ (score c X / P + score c (secondRow b hm Y) / P) *
          ((if test (z - i) (secondRow b hm Y) then 1 else 0) - I (z - i)) := by
    rw [← sum_shift_mask (m := fun z : ℤ => χ (z / R)) (i := i) (N := N)
      (F := fun l => 𝔼 Y ∈ secondRows b o i l,
        χ (score c X / P + score c (secondRow b hm Y) / P) *
          ((if test l (secondRow b hm Y) then 1 else 0) - I l)) hmask, ← sum_fin_offset]
    refine sum_congr rfl fun j _ => ?_
    rw [hoff]
    set l : ℤ := (j : ℤ) - N with hl
    have e1 : (i : ℝ) / R + ((stopFields b c P R χ I N p test).place j : ℝ) / R =
        ((i + l : ℤ) : ℝ) / R := by
      change (i : ℝ) / R + ((l : ℤ) : ℝ) / R = _
      push_cast; ring
    rw [e1]
    congr 1
    conv_lhs => rw [hX, hidden_field_value_coordinates b hm]
    rw [secondRows, expect_product]
    refine expect_congr rfl fun A _ => expect_congr rfl fun B _ => ?_
    rw [← hX]
    rfl
  rw [hsup, hdis, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sub, ← expect_sub_distrib]
  congr 1
  exact expect_congr rfl fun Y _ => by ring

end WindowLong
