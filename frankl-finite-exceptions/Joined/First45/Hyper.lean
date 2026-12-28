module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Joined.LastStretch.Avg

@[expose] public section

open Finset LastStretch
namespace First45
variable {S T B : Finset ℕ} {a i : ℕ}

/-- the `a`-sets that contain a given set -/
theorem card_super (hB : B ⊆ S) (h : B.card ≤ a) :
    ((S.powersetCard a).filter fun A => B ⊆ A).card = (S.card - B.card).choose (a - B.card) := by
  rw [← card_sdiff_of_subset hB, ← card_powersetCard]
  refine card_bij' (fun A _ => A \ B) (fun C _ => B ∪ C) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff h3 Subset.rfl, by rw [card_sdiff_of_subset h2, h4]⟩
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hC
    have hd : Disjoint B C := disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (h1 hx')).2 hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hB (h1.trans sdiff_subset),
      by rw [card_union_of_disjoint hd, h2]; omega⟩, subset_union_left⟩
  · intro A hA
    exact union_sdiff_of_subset (mem_filter.mp hA).2
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hC
    have hd : Disjoint C B := disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (h1 hx)).2 hx'
    change (B ∪ C) \ B = C
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd]

theorem card_super_zero (h : a < B.card) : ((S.powersetCard a).filter fun A => B ⊆ A).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro A hA hB
  have := card_le_card hB
  rw [(mem_powersetCard.mp hA).2] at this; omega

theorem choose_ratio {s M : ℕ} (h : s ≤ M) (i : ℕ) : s.choose i * M ^ i ≤ M.choose i * s ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := Nat.choose_succ_right_eq s i
    have h2 := Nat.choose_succ_right_eq M i
    have h3 : (s - i) * M ≤ (M - i) * s := by
      rcases Nat.le_total s i with h4 | h4
      · simp [Nat.sub_eq_zero_of_le h4]
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h4
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
        have e1 : i + u - i = u := by omega
        have e2 : i + u + v - i = u + v := by omega
        rw [e1, e2]; nlinarith [Nat.zero_le (v * i)]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos i)
    calc s.choose (i+1) * M ^ (i+1) * (i+1) = (s.choose (i+1) * (i+1)) * M ^ i * M := by ring
      _ = (s.choose i * M ^ i) * ((s - i) * M) := by rw [h1]; ring
      _ ≤ (M.choose i * s ^ i) * ((M - i) * s) := Nat.mul_le_mul ih h3
      _ = (M.choose i * (M - i)) * s ^ i * s := by ring
      _ = _ := by rw [← h2, Nat.succ_eq_add_one]; ring

theorem choose_ratio' {s M : ℕ} (h : s ≤ M) (hM : 0 < M) (i : ℕ) :
    (s.choose i : ℝ) ≤ M.choose i * ((s:ℝ) / M) ^ i := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact_mod_cast choose_ratio h i

/-- **Lemma 2.2(a)** for `z ≥ 0`, as a sum -/
theorem mgf_pos (hT : T ⊆ S) (ha : a ≤ S.card) {z : ℝ} (hz : 0 ≤ z) :
    avg S a (fun A => (1 + z) ^ (A ∩ T).card) ≤ (1 + z * (T.card / S.card)) ^ a := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hM
  · obtain rfl : a = 0 := by omega
    have : T = ∅ := subset_empty.mp ((card_eq_zero.mp h0) ▸ hT)
    simp [avg_zero, this]
  have hc := choose_pos' ha
  unfold avg
  rw [div_le_iff₀ hc]
  have h1 : ∀ A : Finset ℕ, (1 + z) ^ (A ∩ T).card = ∑ B ∈ T.powerset, if B ⊆ A then z ^ B.card else 0 := by
    intro A
    have := (sum_pow_mul_eq_add_pow z 1 (A ∩ T)).symm
    simp only [one_pow, mul_one] at this
    rw [add_comm, this, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext B; simp only [mem_powerset, mem_filter, subset_inter_iff]; tauto
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ B ∈ T.powerset, (∑ A ∈ S.powersetCard a, if B ⊆ A then z ^ B.card else 0) =
      (fun j => if j ≤ a then z ^ j * ((S.card - j).choose (a - j) : ℝ) else 0) B.card := by
    intro B hB
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp only
    split_ifs with h
    · rw [card_super ((mem_powerset.mp hB).trans hT) h, mul_comm]
    · rw [card_super_zero (by omega)]; simp
  rw [sum_congr rfl h2, sum_powerset_apply_card (fun j => if j ≤ a then z ^ j * ((S.card - j).choose (a - j) : ℝ) else 0)]
  have h3 : (1 + z * (T.card / S.card)) ^ a * (S.card.choose a : ℝ) =
      ∑ j ∈ range (a + 1), z ^ j * (S.card.choose j * (T.card / S.card : ℝ) ^ j) * (S.card - j).choose (a - j) := by
    rw [add_comm, add_pow, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have : ((S.card.choose a : ℕ) : ℝ) * (a.choose j : ℕ) = (S.card.choose j : ℕ) * ((S.card - j).choose (a - j) : ℕ) := by
      exact_mod_cast Nat.choose_mul hj
    rw [one_pow, mul_one, mul_pow]
    linear_combination z ^ j * ((T.card : ℝ) / S.card) ^ j * this
  rw [h3]
  have h4 : ∀ j, 0 ≤ z ^ j * (S.card.choose j * (T.card / S.card : ℝ) ^ j) * (S.card - j).choose (a - j) := fun j => by positivity
  calc _ ≤ ∑ j ∈ range (T.card + 1), if j ≤ a then z ^ j * (S.card.choose j * (T.card / S.card : ℝ) ^ j) * (S.card - j).choose (a - j) else 0 := by
        refine sum_le_sum fun j _ => ?_
        split_ifs with h
        · rw [nsmul_eq_mul]
          have := choose_ratio' (card_le_card hT) hM j
          calc _ = z ^ j * (T.card.choose j : ℝ) * (S.card - j).choose (a - j) := by ring
            _ ≤ _ := by gcongr
        · simp
    _ = ∑ j ∈ (range (T.card + 1)).filter (fun j => j ≤ a), z ^ j * (S.card.choose j * (T.card / S.card : ℝ) ^ j) * (S.card - j).choose (a - j) :=
        (sum_filter _ _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (by have := (mem_filter.mp hj).2; omega)) fun j _ _ => h4 j

/-- **Lemma 2.2(a)** for all `x = 1 + z > 0` -/
theorem mgf (hT : T ⊆ S) (ha : a ≤ S.card) {x : ℝ} (hx : 0 < x) :
    avg S a (fun A => x ^ (A ∩ T).card) ≤ (1 + (x - 1) * (T.card / S.card)) ^ a := by
  rcases le_total 1 x with h | h
  · have := mgf_pos hT ha (sub_nonneg.mpr h)
    simpa using this
  rcases Nat.eq_zero_or_pos S.card with h0 | hM
  · obtain rfl : a = 0 := by omega
    have : T = ∅ := subset_empty.mp ((card_eq_zero.mp h0) ▸ hT)
    simp [avg_zero, this]
  have h1 : 0 ≤ x⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hx).mpr h)
  have h2 := mgf_pos (S := S) (T := S \ T) sdiff_subset ha h1
  have e : ∀ A ⊆ S, A.card = a → x ^ (A ∩ T).card = x ^ a * (1 + (x⁻¹ - 1)) ^ (A ∩ (S \ T)).card := by
    intro A hA hAc
    have h3 : (A ∩ T).card + (A ∩ (S \ T)).card = a := by
      rw [← hAc, ← card_inter_add_card_sdiff A T]
      congr 2; ext y; simp only [mem_inter, mem_sdiff]; constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hA h1, h2⟩
    rw [← h3, pow_add, add_sub_cancel, inv_pow]; field_simp
  rw [avg_congr e, avg_mul_left]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  have hS : (S.card : ℝ) ≠ 0 := by positivity
  rw [card_sdiff_of_subset hT, Nat.cast_sub (card_le_card hT)]
  field_simp; ring

theorem mgf_exp (hT : T ⊆ S) (ha : a ≤ S.card) {x : ℝ} (hx : 0 < x) :
    avg S a (fun A => x ^ (A ∩ T).card) ≤ Real.exp ((x - 1) * (a * T.card / S.card)) := by
  refine (mgf hT ha hx).trans ?_
  have hq : (T.card : ℝ) / S.card ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast card_le_card hT) (by positivity)
  have hq0 : (0:ℝ) ≤ (T.card : ℝ) / S.card := by positivity
  have h0 : 0 ≤ 1 + (x - 1) * (T.card / S.card : ℝ) := by nlinarith
  calc _ ≤ (Real.exp ((x - 1) * (T.card / S.card))) ^ a :=
        pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp ((x - 1) * (T.card / S.card : ℝ))]) a
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- the `a`-sets with at least `i` elements in `T` -/
theorem card_many (hT : T ⊆ S) (hi : i ≤ a) :
    ((S.powersetCard a).filter fun A => i ≤ (A ∩ T).card).card ≤ T.card.choose i * (S.card - i).choose (a - i) := by
  have h1 : ((S.powersetCard a).filter fun A => i ≤ (A ∩ T).card) ⊆
      (T.powersetCard i).biUnion fun B => (S.powersetCard a).filter fun A => B ⊆ A := by
    intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq h2
    exact mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨hB.trans inter_subset_right, hBc⟩,
      mem_filter.mpr ⟨h1, hB.trans inter_subset_left⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨h2, h3⟩ := mem_powersetCard.mp hB
  rw [card_super (h2.trans hT) (by omega), h3]

/-- **Lemma 2.2(b)**: the proportion is at most `μ^i / i!` -/
theorem prob_many (hT : T ⊆ S) (ha : a ≤ S.card) (hi : i ≤ a) :
    (((S.powersetCard a).filter fun A => i ≤ (A ∩ T).card).card : ℝ) ≤
      S.card.choose a * ((a * T.card / S.card : ℝ) ^ i / i.factorial) := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hM
  · obtain rfl : a = 0 := by omega
    obtain rfl : i = 0 := by omega
    simp
  have h1 : (((S.powersetCard a).filter fun A => i ≤ (A ∩ T).card).card : ℝ) ≤
      T.card.choose i * (S.card - i).choose (a - i) := by exact_mod_cast card_many hT hi
  refine h1.trans ?_
  have h2 := choose_ratio' (card_le_card hT) hM i
  have h3 : ((S.card.choose a : ℕ) : ℝ) * (a.choose i : ℕ) = (S.card.choose i : ℕ) * ((S.card - i).choose (a - i) : ℕ) := by
    exact_mod_cast Nat.choose_mul hi
  have h4 : (a.choose i : ℝ) ≤ a ^ i / i.factorial := Nat.choose_le_pow_div i a
  calc _ ≤ (S.card.choose i * ((T.card : ℝ) / S.card) ^ i) * (S.card - i).choose (a - i) := by gcongr
    _ = S.card.choose a * a.choose i * ((T.card : ℝ) / S.card) ^ i := by rw [h3]; ring
    _ ≤ S.card.choose a * (a ^ i / i.factorial) * ((T.card : ℝ) / S.card) ^ i := by gcongr
    _ = _ := by rw [mul_div_assoc (a:ℝ), mul_pow]; ring

theorem pow_div_fac (x : ℝ) (hx : 0 ≤ x) (i : ℕ) : (i * x) ^ i / i.factorial ≤ (Real.exp 1 * x) ^ i := by
  have h := Real.pow_div_factorial_le_exp (i:ℝ) (Nat.cast_nonneg i) i
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
  calc _ = ((i:ℝ) ^ i / i.factorial) * x ^ i := by ring
    _ ≤ _ := by gcongr

end First45
