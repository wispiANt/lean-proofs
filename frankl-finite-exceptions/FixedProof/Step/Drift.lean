module

public import FixedProof.Step.Move

@[expose] public section

/-! (12.1): the mean of the cutoff, from Lemma 28 (a) and (8.1). -/
open Finset
open scoped BigOperators Pointwise

namespace Last

theorem sum_line (α : ℝ) (k : ℕ) : ∑ j ∈ range k, (1 + α * (j + 1)) = k + α * (k * (k + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_line' (α : ℝ) (k : ℕ) : ∑ l ∈ range k, (1 - α * l) = k - α * (k * (k - 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- sums over the accepted offsets of a chain with cutoff `T` -/
theorem line_cut (α : ℝ) {B L : ℕ} {T : ℤ} (h1 : -(B : ℤ) ≤ T) (h2 : T ≤ L) :
    ∑ j ∈ range L, (1 + α * (j + 1)) * (if ((j + 1 : ℕ) : ℤ) ≤ T then 1 else 0) - ∑ l ∈ range B, (1 - α * l) * (if -(l : ℤ) ≤ T then 0 else 1) =
      T + α * (T * (T + 1) / 2) := by
  have pull : ∀ (M k : ℕ) (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P], k ≤ M → (∀ i < M, P i ↔ i < k) →
      ∑ i ∈ range M, f i * (if P i then 1 else 0) = ∑ i ∈ range k, f i := fun M k f P _ hk hP => by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]; congr 1; ext i; simp only [mem_filter, mem_range]
    exact ⟨fun h => (hP i h.1).mp h.2, fun h => ⟨by omega, (hP i (by omega)).mpr h⟩⟩
  have flip : ∀ l : ℕ, (if -(l : ℤ) ≤ T then (0 : ℝ) else 1) = if ¬ -(l : ℤ) ≤ T then 1 else 0 := fun l => by split_ifs <;> rfl
  simp only [flip]
  rcases le_or_gt 0 T with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [pull L k _ _ (by omega) (fun i _ => by omega), pull B 0 _ _ (by omega) (fun i _ => by omega), sum_line]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, T = -k := ⟨T.natAbs, by omega⟩
    rw [pull L 0 _ _ (by omega) (fun i _ => by omega), pull B k _ _ (by omega) (fun i _ => by omega), sum_line']
    push_cast; simp; ring

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

namespace Cut

/-- the mean of `T` and `T (T + 1) / 2` in terms of the acceptance probabilities -/
theorem line_acc (c : Cut r n t u d m K h η F) (α : ℝ) (L : ℕ) :
    ∑ j ∈ range L, (1 + α * (j + 1)) * acc m d F (K + (j + 1)) - ∑ l ∈ range ((r - 1) * L), (1 - α * l) * (1 - acc m d F (K - l)) =
      avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) + α * (avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) / 2) := by
  classical
  have e : avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) + α * (avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) / 2) =
      avg n m (fun σ => (cutoff r m d K L F σ : ℝ) + α * ((cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1) / 2)) := by
    rw [avg_add, avg_mul]
    congr 2
    rw [div_eq_inv_mul, ← avg_mul]; exact avg_congr fun σ _ => by ring
  rw [e]
  have a1 : ∀ a, acc m d F a = avg n m (fun σ => ind F (chain m d σ a)) := fun a => acc_avg F a
  have a2 : ∀ a, 1 - acc m d F a = avg n m (fun σ => 1 - ind F (chain m d σ a)) := fun a => by rw [avg_sub, avg_const, a1]
  simp only [a2]
  simp only [a1, ← avg_mul]
  rw [← avg_sum, ← avg_sum, ← avg_sub]
  refine avg_congr fun σ hσ => ?_
  have g1 := cutoff_ge (r := r) (m := m) (d := d) (K := K) (F := F) L σ
  have g2 := cutoff_le (r := r) (m := m) (d := d) (K := K) (F := F) L σ
  rw [← line_cut α (B := (r - 1) * L) (L := L) (by exact_mod_cast g1) g2]
  have hr := c.hr
  have key := fun j : ℤ => le_cutoff (r := r) (K := K) (L := L) (j := j) c.sized c.shifted c.hdm c.hd0 hσ
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := key ((j + 1 : ℕ) : ℤ) (lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) (by positivity)) (by have := mem_range.mp hj; omega)
    rw [rank_nat] at this; unfold ind; congr 1
    exact if_congr this.symm rfl rfl
  · refine sum_congr rfl fun l hl => ?_
    have hl' : (l : ℤ) < ((r - 1 : ℕ) * L : ℤ) := by exact_mod_cast mem_range.mp hl
    have := key (-(l : ℤ)) (by linarith) (by omega)
    rw [rank_neg] at this; unfold ind; congr 1
    by_cases h : chain m d σ (K - l) ∈ F
    · rw [ite_eq_left h, ite_eq_left (this.mpr h)]; norm_num
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mp h'))]; norm_num

/-- `T (T + 1) ≥ 0` -/
theorem cut_prod_nonneg (T : ℤ) : (0 : ℝ) ≤ (T : ℝ) * (T + 1) := by
  have : (0 : ℤ) ≤ T * (T + 1) := by
    rcases le_or_gt 0 T with h | h
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  exact_mod_cast this

/-- one-sided form of (8.1) for `j ≤ e h m`, `j ≤ e / h` -/
theorem weights_line (c : Cut r n t u d m K h η F) {e τ : ℝ} (hτ : 0 < τ) (τ1 : τ ≤ 1) (e0 : 0 < e) (he : 10000 * r ^ 2 * e ≤ τ) (hη : 10000 * r ^ 2 * η ≤ τ)
    {j : ℕ} (h1 : (j : ℝ) ≤ e * (h * m)) (h2 : (j : ℝ) * h ≤ e) (hjK : j ≤ K) :
    weight n d m (K + j) ≤ weight n d m K * (1 + (2 / v r + 2 * τ) * h * j) ∧ weight n d m K * (1 - (2 / v r + 2 * τ) * h * j) ≤ weight n d m (K - j) := by
  have r3 := c.r3; have m0 := c.m0'; have hh := c.hh; have W0 := c.W0; have η0 := c.η0
  have r0 : (0 : ℝ) < r := by linarith
  have rη : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη r0.le).trans c.hη
  have r9 : (9 : ℝ) ≤ r ^ 2 := by nlinarith
  have e1 : e ≤ 1 := by nlinarith
  have j0 : (0 : ℝ) ≤ j := by positivity
  have jm : (j : ℝ) ≤ m / (16 * r) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ e * (h * m) * (16 * r) := by gcongr
      _ = 16 * e * (r * h) * m := by ring
      _ ≤ 16 * 1 * (1 / 100) * m := by gcongr
      _ ≤ m := by linarith
  have v2 := v_inv_le r3; have v0 := v_pos r3
  have jq : (j : ℝ) / m ≤ e * h := by rw [div_le_iff₀ m0]; linarith
  have jq0 : 0 ≤ (j : ℝ) / m := by positivity
  have y1 : (j : ℝ) ^ 3 / m ^ 2 ≤ e * h * j := by
    have : (j : ℝ) / m ≤ 1 := by rw [div_le_one m0]; exact jm.trans (div_le_self m0.le (by linarith))
    calc (j : ℝ) ^ 3 / m ^ 2 = (j / m) * (j / m) * j := by field_simp
      _ ≤ (e * h) * 1 * j := by gcongr
      _ = _ := by ring
  have hj0 : 0 ≤ h * j := by positivity
  have err : 500 * r ^ 2 * (η * h * j + j ^ 3 / m ^ 2) ≤ τ / 8 * (h * j) := by
    calc _ ≤ 500 * r ^ 2 * (η * h * j + e * h * j) := by gcongr
      _ = (500 * r ^ 2 * η + 500 * r ^ 2 * e) * (h * j) := by ring
      _ ≤ _ := by gcongr; linarith
  have lam2 : lam r n m * (j : ℝ) ^ 2 / (2 * m) ≤ τ / 8 * (h * j) := by
    calc _ = lam r n m / 2 * (j / m) * j := by field_simp
      _ ≤ 6 * r / 2 * (e * h) * j := by gcongr; exact c.lam_le
      _ = 3 * r * e * (h * j) := by ring
      _ ≤ _ := by
        have : 3 * r * e ≤ τ / 8 := by
          have : r * e ≤ r ^ 2 * e := by gcongr; nlinarith
          linarith
        gcongr
  have lam3 : 0 ≤ lam r n m * (j : ℝ) ^ 2 / (2 * m) := by have := c.lam_pos; positivity
  have hdm := c.hdm
  constructor
  · obtain ⟨g1, g2, g3⟩ := c.log_up jm
    have wp : 0 < weight n d m (K + j) := weight_pos hdm g1 g2
    obtain ⟨y, hy⟩ : ∃ y, y = (2 / v r + τ / 8) * (h * j) := ⟨_, rfl⟩
    have g4 : Real.log (weight n d m (K + j)) ≤ y + Real.log (weight n d m K) := by
      have := (abs_le.mp g3).2
      have : 2 * h * j / v r = 2 / v r * (h * j) := by ring
      rw [hy]; linarith
    have vb : 2 / v r + τ / 8 ≤ 5 * r := by
      have : 2 / v r = 2 * (1 / v r) := by ring
      rw [this]; linarith
    have y0 : 0 ≤ y := by rw [hy]; positivity
    have y2 : y ≤ 5 * r * e := by
      rw [hy]; calc _ ≤ 5 * r * (h * j) := by gcongr
        _ ≤ _ := by gcongr; linarith
    have re : r * e ≤ r ^ 2 * e := by gcongr; nlinarith
    have yone : y ≤ 1 := by linarith
    have ex : Real.exp y ≤ 1 + y + y ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg y0]; exact yone)
      linarith [(abs_le.mp this).2]
    have ysq : y ^ 2 ≤ τ * (h * j) := by
      calc y ^ 2 = y * y := by ring
        _ ≤ (5 * r * e) * (5 * r * (h * j)) := by
            gcongr; rw [hy]; gcongr
        _ = 25 * r ^ 2 * e * (h * j) := by ring
        _ ≤ _ := by gcongr; linarith [show 0 ≤ r ^ 2 * e by positivity]
    calc _ ≤ Real.exp y * weight n d m K := of_log wp W0 g4
      _ ≤ (1 + (2 / v r + 2 * τ) * h * j) * weight n d m K := by
          gcongr; refine ex.trans ?_
          have : τ * (h * j) ≥ 0 := by positivity
          rw [hy] at ysq ⊢; linarith
      _ = _ := by ring
  · have g3 := c.log_down jm hjK
    have wp : 0 < weight n d m (K - j) := weight_pos hdm (by have := c.K_le_m; omega) (by have := c.hKd; omega)
    obtain ⟨y, hy⟩ : ∃ y, y = -((2 / v r + τ) * (h * j)) := ⟨_, rfl⟩
    have g4 : y + Real.log (weight n d m K) ≤ Real.log (weight n d m (K - j)) := by
      have := (abs_le.mp g3).1
      have e1 : 2 * h * j / v r = 2 / v r * (h * j) := by ring
      have : 0 ≤ τ * (h * j) := by positivity
      rw [hy]; linarith
    have g5 : Real.exp y * weight n d m K ≤ weight n d m (K - j) := by
      have := Real.exp_le_exp.mpr g4
      rwa [Real.exp_add, Real.exp_log W0, Real.exp_log wp] at this
    refine le_trans ?_ g5
    rw [mul_comm]; gcongr
    have := Real.add_one_le_exp y
    have : 0 ≤ τ * (h * j) := by positivity
    rw [hy] at *; linarith

/-- **(12.1)** -/
theorem drift (c : Cut r n t u d m K h η F) {e τ : ℝ} (hτ : 0 < τ) (τ1 : τ ≤ 1) (e0 : 0 < e) (he : 10000 * r ^ 2 * e ≤ τ) (hη : 10000 * r ^ 2 * η ≤ τ)
    {L : ℕ} (h1 : (((r - 1) * L : ℕ) : ℝ) ≤ e * (h * m)) (h2 : (((r - 1) * L : ℕ) : ℝ) * h ≤ e) (hLK : (r - 1) * L ≤ K) :
    -avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) ≤
      (1 / v r + τ) * h * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) + upper m d K F L / weight n d m K := by
  have W0 := c.W0; have hh := c.hh; have hr := c.hr
  have LB : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by omega)
  have hj : ∀ j ≤ (r - 1) * L, (j : ℝ) ≤ e * (h * m) ∧ (j : ℝ) * h ≤ e ∧ j ≤ K := fun j hj => by
    have : (j : ℝ) ≤ ((r - 1) * L : ℕ) := by exact_mod_cast hj
    exact ⟨this.trans h1, le_trans (by gcongr) h2, hj.trans hLK⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (2 / v r + 2 * τ) * h := ⟨_, rfl⟩
  have ch := c.charge 0
  rw [mul_zero] at ch
  have hdm := c.hdm; have hKd := c.hKd
  have KL : K + L ≤ d := by
    by_contra hcon; push Not at hcon
    have jm : (L : ℝ) ≤ m / (16 * r) := by
      have r3 := c.r3; have m0 := c.m0'
      have rη : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη (by linarith)).trans c.hη
      rw [le_div_iff₀ (by positivity)]
      have e1 : e ≤ 1 := by nlinarith [show (9 : ℝ) ≤ r ^ 2 by nlinarith]
      calc _ ≤ e * (h * m) * (16 * r) := by gcongr; exact (hj L LB).1
        _ = 16 * e * (r * h) * m := by ring
        _ ≤ 16 * 1 * (1 / 100) * m := by gcongr
        _ ≤ m := by linarith
    have := (c.log_up jm).2.1; omega
  have up : upper m d K F 0 = ∑ j ∈ range L, weight n d m (K + (j + 1)) * acc m d F (K + (j + 1)) + upper m d K F L := by
    unfold upper
    have : (range (d + 1)).filter (K + 0 < ·) = (range L).image (fun j => K + (j + 1)) ∪ (range (d + 1)).filter (K + L < ·) := by
      ext a; simp only [mem_filter, mem_range, mem_union, mem_image]
      constructor
      · rintro ⟨x1, x2⟩
        by_cases h : K + L < a
        · exact .inr ⟨x1, h⟩
        · exact .inl ⟨a - K - 1, by omega, by omega⟩
      · rintro (⟨j, x1, rfl⟩ | ⟨x1, x2⟩) <;> omega
    rw [this, sum_union, sum_image (fun a _ b _ h => by omega)]
    rw [disjoint_left]; intro a x1 x2
    obtain ⟨j, y1, rfl⟩ := mem_image.mp x1
    have := (mem_filter.mp x2).2; have := mem_range.mp y1; omega
  have lo : ∑ l ∈ range ((r - 1) * L), weight n d m (K - l) * (1 - acc m d F (K - l)) ≤ lower m d K F 0 := by
    unfold lower
    rw [← sum_image (f := fun a => weight n d m a * (1 - acc m d F a)) (g := fun l => K - l) (fun a ha b hb h => by
      have := mem_range.mp ha; have := mem_range.mp hb; simp only at h; omega)]
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => mul_nonneg (weight_nonneg _ _ _ _) (by linarith [acc_le_one (m := m) (d := d) F a])
    obtain ⟨l, _, rfl⟩ := mem_image.mp ha
    simp only [mem_filter, mem_range]; omega
  have b1 : ∑ j ∈ range L, weight n d m (K + (j + 1)) * acc m d F (K + (j + 1)) ≤ weight n d m K * ∑ j ∈ range L, (1 + α * (j + 1)) * acc m d F (K + (j + 1)) := by
    rw [mul_sum]; refine sum_le_sum fun j hj' => ?_
    obtain ⟨x1, x2, x3⟩ := hj (j + 1) (by have := mem_range.mp hj'; omega)
    have := (c.weights_line hτ τ1 e0 he hη x1 x2 x3).1
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (acc_nonneg F _)
    rw [hα]; push_cast at this; exact this
  have b2 : weight n d m K * ∑ l ∈ range ((r - 1) * L), (1 - α * l) * (1 - acc m d F (K - l)) ≤ ∑ l ∈ range ((r - 1) * L), weight n d m (K - l) * (1 - acc m d F (K - l)) := by
    rw [mul_sum]; refine sum_le_sum fun l hl => ?_
    obtain ⟨x1, x2, x3⟩ := hj l (by have := mem_range.mp hl; omega)
    have := (c.weights_line hτ τ1 e0 he hη x1 x2 x3).2
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by linarith [acc_le_one (m := m) (d := d) F (K - l)])
    rw [hα]; exact this
  have la := c.line_acc α L
  have key : 0 ≤ weight n d m K * (avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) + α * (avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) / 2)) + upper m d K F L := by
    rw [← la, mul_sub]; linarith
  have key2 : 0 ≤ avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) + α * (avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) / 2) + upper m d K F L / weight n d m K := by
    have := div_nonneg key W0.le
    rwa [add_div, mul_div_cancel_left₀ _ W0.ne'] at this
  have : α * (avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) / 2) =
      (1 / v r + τ) * h * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) := by rw [hα]; ring
  linarith

end Cut
end Last
