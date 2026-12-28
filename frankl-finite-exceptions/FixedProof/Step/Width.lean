module

public import FixedProof.Step.Count

@[expose] public section

/-! **Lemma 35**: assumption (S) at a width close to `m`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem block_sized (n d m K : ℕ) : Sized d (block n d m K) := fun X hX => by
  unfold block ball at hX; exact (mem_filter.mp hX).2.1

/-- blocks are feasible -/
theorem block_feasible (hm : m = t + r * K) (hmn : m ≤ n) : Feasible r t (block n d m K) := fun X hX => by
  have h1 := union_le hmn X
  have h2 : ∑ i, (X i ∩ inside n m).card ≤ ∑ _i : Fin r, K := sum_le_sum fun i _ => by
    have := hX i; unfold block ball at this; exact (mem_filter.mp this).2.2
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- the label sets of ranks at two widths -/
theorem card_inside_add {m l : ℕ} (X : Finset (Fin n)) :
    (X ∩ inside n (m + l)).card = (X ∩ inside n m).card + (X ∩ seg n m (m + l)).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_inter, mem_union, mem_inside, mem_seg]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h3 : x.val < m <;> [exact .inl ⟨h1, h3⟩; exact .inr ⟨h1, by omega, h2⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega⟩
  · rw [disjoint_left]; intro x h1 h2
    rw [mem_inter, mem_inside] at h1; rw [mem_inter, mem_seg] at h2; omega

theorem div_mul_le_quarter {x l N : ℝ} (hx : 0 ≤ x) (hl : l ≤ N / 4) (hN : 0 < N) : x / N * l ≤ x / 4 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hN]; nlinarith

namespace Cut

theorem near_hη' (hs : 1000000 * r * η ≤ 1) (c : Cut r n t u d m K h η F) : 32 * r * 1 * η ≤ 1 := by
  have := c.r3; have := c.η0; nlinarith [mul_pos (by linarith : (0 : ℝ) < r) c.η0]

/-- the weights near the center against the total weight below -/
theorem W_le_below (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) :
    weight n d m K ≤ Real.exp (2000 * r ^ 2) * HH h m * below n d m K := by
  have h1 := c.below_ge hs
  have H0 := c.HH0
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), div_le_iff₀ H0] at h1
  linarith

set_option maxHeartbeats 1000000 in
/-- the part of the block at `m` that lies outside of the block at `m'` -/
theorem block_diff (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {ω : ℝ} (w0 : 0 < ω) (w1 : ω ≤ 1 / 4) (hη : η ≤ ω ^ 4) {m' K' : ℕ}
    (hm' : m' = t + r * K') (hl : |(m' : ℝ) - m| * HH h m ^ 2 ≤ ω ^ 4) (hn : m' ≤ n) :
    pr n d (fun X => (X ∩ inside n m).card ≤ K ∧ K' < (X ∩ inside n m').card) ≤ 9 * Real.exp (2000 * r ^ 2) ^ 2 * ω * below n d m K := by
  classical
  obtain ⟨hm1, hn1, _⟩ := c.shares (by have := c.η1; linarith)
  have hmn := c.mn; have H0 := c.HH0; have r3 := c.r3; have m0 := c.m0'; have hh := c.hh; have hKm := c.K_le_m; have hKd := c.hKd; have hdm := c.hdm
  have hH := c.HH_le; have hN := c.hN; have η1 := c.η1; have h_H := c.h_le_HH; have hP := c.P_le_HH
  have b0 : 0 ≤ below n d m K := sum_nonneg fun _ _ => weight_nonneg _ _ _ _
  have W0 := c.W0
  set H := HH h m
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈ω / H⌉₊ := ⟨_, rfl⟩
  have M1 : ω / H ≤ M := hM ▸ Nat.le_ceil _
  have M2 : (M : ℝ) < ω / H + 1 := hM ▸ Nat.ceil_lt_add_one (by positivity)
  have M1' : ω ≤ M * H := by rwa [div_le_iff₀ H0] at M1
  have M0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) M1
  have w4 : ω ^ 4 ≤ ω / 64 := by
    have : ω ^ 3 ≤ (1 / 4) ^ 3 := by gcongr
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ ≤ (1 / 4) ^ 3 * ω := by gcongr
      _ = _ := by ring
  have M2' : (M : ℝ) * H ≤ ω + H := by
    have := mul_lt_mul_of_pos_right M2 H0
    rw [add_mul, div_mul_cancel₀ _ H0.ne', one_mul] at this; exact this.le
  obtain ⟨l, hl'⟩ : ∃ l : ℝ, l = |(m' : ℝ) - m| := ⟨_, rfl⟩
  rw [← hl'] at hl
  have l0 : 0 ≤ l := hl' ▸ abs_nonneg _
  have lM : l ≤ ω ^ 2 * M ^ 2 := by
    have h1 : ω ^ 2 ≤ (M * H) ^ 2 := by gcongr
    have h2 : l * H ^ 2 ≤ ω ^ 2 * M ^ 2 * H ^ 2 := by
      calc _ ≤ ω ^ 4 := hl
        _ = ω ^ 2 * ω ^ 2 := by ring
        _ ≤ ω ^ 2 * (M * H) ^ 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have lh : 2 * h * l ≤ M / 4 := by
    have h1 : l * H * H ≤ M * H / 64 := by
      calc _ = l * H ^ 2 := by ring
        _ ≤ ω / 64 := hl.trans w4
        _ ≤ _ := by gcongr
    have h2 : l * H ≤ M / 64 := le_of_mul_le_mul_right (by linarith) H0
    have : h * l ≤ l * H := by rw [mul_comm]; gcongr
    linarith
  have lm : l ≤ m / 8 := by
    have h1 : 1 / (m : ℝ) ≤ H ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hP 2
      rwa [div_pow, one_pow, Real.sq_sqrt m0.le] at this
    have h2 : l * (1 / m) ≤ 1 / 256 := (mul_le_mul_of_nonneg_left h1 l0).trans (hl.trans (by linarith))
    rw [mul_one_div, div_le_iff₀ m0] at h2; linarith
  have NN := c.N_cast
  have lN : l ≤ ((n - m : ℕ) : ℝ) / 4 := by rw [NN]; nlinarith
  have MK : M ≤ K := by
    have := c.near_hη' hs
    exact (c.log_near le_rfl this (j := M) (by linarith [w4])).2.2.1
  -- offsets down to `-M`, and the others
  have split : pr n d (fun X => (X ∩ inside n m).card ≤ K ∧ K' < (X ∩ inside n m').card) ≤
      ∑ a ∈ Icc (K - M) K, pr n d (fun X => (X ∩ inside n m).card = a) + ∑ a ∈ range (K - M), pr n d (fun X => (X ∩ inside n m).card = a ∧ K' < (X ∩ inside n m').card) := by
    refine le_trans ?_ (add_le_add (pr_bUnion _ _) (pr_bUnion _ _))
    refine le_trans (pr_mono fun X _ hX => ?_) (pr_or _ _)
    by_cases h1 : (X ∩ inside n m).card < K - M
    · exact .inr ⟨_, mem_range.mpr h1, rfl, hX.2⟩
    · exact .inl ⟨_, mem_Icc.mpr ⟨by omega, hX.1⟩, rfl⟩
  have near : ∑ a ∈ Icc (K - M) K, pr n d (fun X => (X ∩ inside n m).card = a) ≤ 5 * E ^ 2 * ω * below n d m K := by
    have one : ∀ a ∈ Icc (K - M) K, pr n d (fun X => (X ∩ inside n m).card = a) ≤ E * weight n d m K := fun a ha => by
      rw [mem_Icc] at ha
      rw [pr_rank_all hmn (by omega) (by omega) (by omega)]
      have := (c.weight_near le_rfl (c.near_hη' hs) (j := K - a) (by
        have : ((K - a : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega)
        calc _ ≤ (M : ℝ) * H := by gcongr
          _ ≤ 1 := by linarith) (a := a) (.inr (by omega))).2.1
      rw [hE]; convert this using 3; ring
    refine (sum_le_card_nsmul _ _ _ one).trans ?_
    rw [Nat.card_Icc, nsmul_eq_mul]
    have q1 : ((K + 1 - (K - M) : ℕ) : ℝ) ≤ M + 1 := by exact_mod_cast (by omega)
    have q2 := c.W_le_below hs
    rw [← hE] at q2
    calc _ ≤ ((M : ℝ) + 1) * (E * (E * H * below n d m K)) := by gcongr
      _ = E ^ 2 * below n d m K * (M * H + H) := by ring
      _ ≤ E ^ 2 * below n d m K * (5 * ω) := by gcongr; linarith
      _ = _ := by ring
  have far : ∑ a ∈ range (K - M), pr n d (fun X => (X ∩ inside n m).card = a ∧ K' < (X ∩ inside n m').card) ≤ 4 * ω ^ 2 * below n d m K := by
    have one : ∀ a ∈ range (K - M), pr n d (fun X => (X ∩ inside n m).card = a ∧ K' < (X ∩ inside n m').card) ≤ weight n d m a * (4 * ω ^ 2) := fun a ha => by
      rw [mem_range] at ha
      have a1 : (M : ℝ) + a ≤ K := by exact_mod_cast (by omega)
      have ada : ((d - a : ℕ) : ℝ) = d - a := Nat.cast_sub (by omega)
      have dK : ((d - K : ℕ) : ℝ) = d - K := Nat.cast_sub hKd
      obtain ⟨s1, s2⟩ := c.share_h
      have r0 : (0 : ℝ) < r := by linarith
      have mr : (m : ℝ) = t + r * K := by exact_mod_cast c.hm
      have mr' : (m' : ℝ) = t + r * K' := by exact_mod_cast hm'
      rcases le_total m m' with hc | hc
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hc
        have lq : l = q := by rw [hl']; push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        have cQ : (seg n m (m + q)).card = q := by rw [card_seg'' hn]; omega
        have dev := count_dev (d := d) hm1 hn1 (a := a) (by omega) (by omega) (by omega) (Q := seg n m (m + q)) (.inr ⟨seg_out le_rfl, rfl⟩) (y := (M : ℝ) / 2) (by positivity)
        refine le_trans (pr_mono fun X hX hP => ⟨hP.1, ?dev⟩) (dev.trans ?wt)
        case dev =>
          have h1 := hP.2
          rw [card_inside_add, hP.1] at h1
          have h2 : (K' : ℝ) < a + (X ∩ seg n m (m + q)).card := by exact_mod_cast h1
          rw [cQ, ada]
          refine le_trans ?_ (le_abs_self _)
          have e1 : (K' : ℝ) = K + q / r := by push_cast at mr'; field_simp; linarith
          have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast (by omega)
          have e2 : ((d : ℝ) - a) / (n - m : ℕ) * q ≤ (1 / r + 2 * h) * q + (K - a) / 4 := by
            have h3 := (abs_le.mp s2).2
            rw [dK] at h3
            have h4 : ((d : ℝ) - a) / (n - m : ℕ) = (d - K) / (n - m : ℕ) + (K - a) / (n - m : ℕ) := by ring
            rw [h4, add_mul]
            have h5 : ((K : ℝ) - a) / (n - m : ℕ) * q ≤ (K - a) / 4 := by
              rw [← lq]; exact div_mul_le_quarter (by linarith) lN N0
            have h6 : ((d : ℝ) - K) / (n - m : ℕ) * q ≤ (1 / r + 2 * h) * q := by gcongr; linarith
            linarith
          rw [← lq] at e1 e2 ⊢
          have : (1 / r + 2 * h) * l = l / r + 2 * h * l := by ring
          linarith
        case wt =>
          refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _ _)
          rw [cQ, div_le_iff₀ (by positivity), ← lq]; linarith
      · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hc
        have lq : l = q := by rw [hl', hq]; push_cast; rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
        have cQ : (seg n m' (m' + q)).card = q := by rw [card_seg'' (by omega)]; omega
        have dev := count_dev (d := d) hm1 hn1 (a := a) (by omega) (by omega) (by omega) (Q := seg n m' (m' + q)) (.inl ⟨seg_in (by omega), rfl⟩) (y := (M : ℝ) / 2) (by positivity)
        refine le_trans (pr_mono fun X hX hP => ⟨hP.1, ?dev⟩) (dev.trans ?wt)
        case dev =>
          have h1 := hP.2
          have h0 := card_inside_add (m := m') (l := q) X
          have h6 : (X ∩ inside n (m' + q)).card = a := by rw [← hq]; exact hP.1
          rw [h6] at h0
          have h2 : (K' : ℝ) + (X ∩ seg n m' (m' + q)).card < a := by exact_mod_cast (by omega)
          rw [cQ]
          refine le_trans ?_ (neg_le_abs _)
          have e1 : (K' : ℝ) = K - q / r := by
            have : (m : ℝ) = m' + q := by exact_mod_cast hq
            field_simp; linarith
          have e2 : (1 / r - 2 * h) * q - (K - a) / 4 ≤ (a : ℝ) / m * q := by
            have h3 := (abs_le.mp s1).1
            have h4 : (a : ℝ) / m = K / m - (K - a) / m := by ring
            rw [h4, sub_mul]
            have h5 : ((K : ℝ) - a) / m * q ≤ (K - a) / 4 := by
              rw [← lq]; exact div_mul_le_quarter (by linarith) (by linarith) m0
            have h6 : (1 / r - 2 * h) * q ≤ (K : ℝ) / m * q := by gcongr; linarith
            linarith
          rw [← lq] at e1 e2 ⊢
          have : (1 / r - 2 * h) * l = l / r - 2 * h * l := by ring
          linarith
        case wt =>
          refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _ _)
          rw [cQ, div_le_iff₀ (by positivity), ← lq]; linarith
    refine (sum_le_sum one).trans ?_
    rw [← sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => weight_nonneg _ _ _ _
  refine split.trans ((add_le_add near far).trans ?_)
  rw [← hE, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ b0
  have : ω ^ 2 ≤ E ^ 2 * ω := by
    have : 1 ≤ E ^ 2 := one_le_pow₀ E1
    nlinarith
  linarith

set_option maxHeartbeats 1600000 in
/-- the numbers in (S) at a close width -/
theorem move_numbers (c : Cut r n t u d m K h η F) {ε κ : ℝ} (ε1 : ε ≤ 1 / 2) (hr : r * ε ≤ 1 / 100) (hκ : κ ≤ ε / 16) (hη : η ≤ κ) {m' K' : ℕ}
    (hm' : m' = t + r * K') (hl : |(m' : ℝ) - m| ≤ κ * m)
    (hc : ((symmDiff F (block n d m' K')).card : ℝ) ≤ ε * (block n d m' K').card) : Cut r n t u d m' K' h ε F := by
  have r3 := c.r3; have m0 := c.m0'; have N0 := c.N0'; have hh := c.hh; have η0 := c.η0; have hN := c.hN; have η1 := c.η1
  have κ0 : 0 < κ := η0.trans_le hη
  have ε0 : 0 < ε := by linarith
  obtain ⟨l1, l2⟩ := abs_le.mp hl
  have r0 : (0 : ℝ) < r := by linarith
  have rh0 : 0 < r * h := by positivity
  have rη : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη r0.le).trans c.hη
  have t1 := c.t_le; have t2 := c.t_ge; have t3 := c.tu_le; have t4 := c.tu_ge
  have κ1 : κ ≤ 1 / 32 := by linarith
  have m0' : (0 : ℝ) < m' := by nlinarith
  have κN : κ * m ≤ 2 * κ * (n - m) := by nlinarith
  have N0' : (0 : ℝ) < n - m' := by nlinarith
  have up : ∀ {x y y' : ℝ}, 0 < y → 0 < y' → x ≤ (1 + η) * (r * h) * y → (1 - 2 * κ) * y ≤ y' → x ≤ (1 + ε) * (r * h) * y' := fun {x y y'} hy hy' h1 h2 => by
    have : (1 + η) * y ≤ (1 + ε) * y' := by
      calc _ ≤ (1 + κ) * y := by gcongr
        _ ≤ (1 + ε) * ((1 - 2 * κ) * y) := by rw [← mul_assoc]; gcongr; nlinarith
        _ ≤ _ := by gcongr
    calc x ≤ (r * h) * ((1 + η) * y) := by linarith
      _ ≤ (r * h) * ((1 + ε) * y') := by gcongr
      _ = _ := by ring
  have dn : ∀ {x y y' : ℝ}, 0 < y → 0 < y' → (1 - η) * (r * h) * y ≤ x → y' ≤ (1 + 2 * κ) * y → (1 - ε) * (r * h) * y' ≤ x := fun {x y y'} hy hy' h1 h2 => by
    have : (1 - ε) * y' ≤ (1 - η) * y := by
      calc _ ≤ (1 - ε) * ((1 + 2 * κ) * y) := by gcongr; linarith
        _ ≤ (1 - κ) * y := by rw [← mul_assoc]; gcongr; nlinarith
        _ ≤ _ := by gcongr
    calc _ = (r * h) * ((1 - ε) * y') := by ring
      _ ≤ (r * h) * ((1 - η) * y) := by gcongr
      _ ≤ _ := by linarith
  have ab : ∀ {x y : ℝ}, 0 < y → x ≤ (1 + ε) * (r * h) * y → (1 - ε) * (r * h) * y ≤ x → |x / y - r * h| ≤ ε * (r * h) := fun {x y} hy h1 h2 => by
    rw [abs_le]; constructor
    · have := (le_div_iff₀ hy).mpr h2; linarith
    · have := (div_le_iff₀ hy).mpr h1; linarith
  have hmn' : m' ≤ n := by have : (m' : ℝ) ≤ n := by linarith
                           exact_mod_cast this
  refine { c with
    hm := hm', hη := hr, hhη := c.hhη.trans (by linarith), close := hc
    hdm := ?_, hKd := ?_, tm := ab m0' (up m0 m0' t1 (by nlinarith)) (dn m0 m0' t2 (by nlinarith))
    tN := ab N0' (up N0 N0' t3 (by nlinarith)) (dn N0 N0' t4 (by nlinarith)), hN := ?_, large := ?_ }
  · have h1 := c.dKr; have h2 := c.Kr
    have t0 : (0 : ℝ) ≤ t := by positivity
    have q : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
    have h3 : (d : ℝ) ≤ 1 / 3 * m + 1 / 3 * (n - m) + 1 / 2 * (n - m) / 40 := by
      have a1 : (m : ℝ) / r ≤ 1 / 3 * m := by rw [div_eq_mul_one_div, mul_comm]; gcongr
      have a2 : ((n : ℝ) - m) / r ≤ 1 / 3 * (n - m) := by rw [div_eq_mul_one_div, mul_comm]; gcongr
      have a3 : ((t : ℝ) + u) / r ≤ 1 / 3 * (t + u) := by rw [div_eq_mul_one_div, mul_comm]; gcongr
      have a4 : (t : ℝ) + u ≤ 2 * (1 / 100) * (n - m) := t3.trans (by gcongr; linarith)
      have a5 : (0 : ℝ) ≤ t / r := by positivity
      linarith
    have : (d : ℝ) + m' ≤ n := by nlinarith
    exact_mod_cast this
  · by_contra h; push Not at h
    have : r * d < r * K' := Nat.mul_lt_mul_of_pos_left h (by have := c.hr; omega)
    have := c.hu; omega
  · nlinarith
  · have h1 := c.large
    have : η * (h * m) ≤ ε * (h * m') := by
      calc _ ≤ ε / 2 * (h * m) := by gcongr; linarith
        _ = ε * (h * (m / 2)) := by ring
        _ ≤ _ := by gcongr; nlinarith
    linarith

theorem H_two (c : Cut r n t u d m K h η F) {m' : ℕ} (hl : (m : ℝ) ≤ 4 * m') : HH h m' ≤ 2 * HH h m := by
  have m0 := c.m0'; have hh := c.hh
  have m0' : (0 : ℝ) < m' := by linarith
  have h1 : √(m : ℝ) ≤ 2 * √(m' : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hl
  have p0 := Real.sqrt_pos.mpr m0; have p1 := Real.sqrt_pos.mpr m0'
  have : 1 / √(m' : ℝ) ≤ 2 * (1 / √(m : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ p1 p0]; linarith
  unfold HH; linarith

end Cut
end Last
