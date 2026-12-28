module

public import Joined.Long.MarkedRounding

@[expose] public section

/-! Lemma 33.5, last two steps: from differences of coefficients on free pairs of
a design to all coefficients. The anchor argument is the one of 24.4(5). -/

open Finset Filter Window
open scoped Topology

namespace WindowLong

/-- Squared distance to the integers. -/
noncomputable def intDist (v : ℝ) : ℝ := (v - round v)^2

theorem intDist_nonneg (v : ℝ) : 0 ≤ intDist v := sq_nonneg _

theorem intDist_le (v : ℝ) (n : ℤ) : intDist v ≤ (v - n)^2 := sq_le_sq.mpr (round_le v n)

/-- The anchor argument with explicit constants. -/
theorem anchor_rounding {α : Type*} (M : Finset α) (c : α → ℝ) {V η : ℝ}
    (hne : M.Nonempty) (hη : 0 ≤ η) (hη' : η ≤ 1) (hV : 0 ≤ V)
    (hcenter : ∑ x ∈ M, c x = 0) (hsq : ∑ x ∈ M, (c x)^2 ≤ V)
    (hpairs : ∑ y ∈ M, ∑ x ∈ M, intDist (c x - c y) ≤ η * V * M.card) :
    ∑ x ∈ M, intDist (c x) ≤ 768 * V^2 / M.card + 6 * η * V := by
  have hm : (0 : ℝ) < M.card := by exact_mod_cast hne.card_pos
  obtain ⟨y, hy, hanchor⟩ := exists_le_of_sum_le hne (f := fun y => ∑ x ∈ M, intDist (c x - c y))
    (g := fun _ => η * V) (by rw [sum_const, nsmul_eq_mul]; linarith)
  generalize hmc : (M.card : ℝ) = m at *
  set n : α → ℤ := fun x => round (c x - c y) with hn
  set e : α → ℝ := fun x => c x - c y - n x with he
  have hE : ∑ x ∈ M, (e x)^2 ≤ η * V := hanchor
  set nb := (∑ x ∈ M, (n x : ℝ)) / m with hnb
  set eb := (∑ x ∈ M, e x) / m with heb
  set k := round nb with hk
  have hcy : c y = -nb - eb := by
    have h1 : ∑ x ∈ M, e x = -(m * c y) - ∑ x ∈ M, (n x : ℝ) := by
      simp only [he, sum_sub_distrib, hcenter, sum_const, nsmul_eq_mul, hmc]; ring
    rw [heb, h1, hnb]; field_simp; ring
  have hcx (x : α) : c x = n x - nb + (e x - eb) := by
    simp only [he]; rw [hcy]; ring
  have hebsq : m * eb^2 ≤ η * V := by
    have := sq_sum_le_card_mul_sum_sq (s := M) (f := e)
    rw [hmc] at this
    rw [heb, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc m * (∑ x ∈ M, e x)^2 ≤ m * (m * ∑ x ∈ M, (e x)^2) := by gcongr
      _ ≤ m * (m * (η * V)) := by gcongr
      _ = _ := by ring
  have hcentered : ∑ x ∈ M, (e x - eb)^2 ≤ η * V := by
    have := sum_sq_sub_mean_le M e
    rw [hmc] at this
    exact this.trans hE
  -- integer coordinates after subtracting the nearest integer to the mean
  have hround : |nb - k| ≤ 1/2 := abs_sub_round nb
  have hint (x : α) : |((n x - k : ℤ) : ℝ)| ≤ 2 * |(n x : ℝ) - nb| := by
    by_cases h0 : n x - k = 0
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ |((n x - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 : ((n x - k : ℤ) : ℝ) = (n x - nb) + (nb - k) := by push_cast; ring
      have h3 := abs_add_le ((n x : ℝ) - nb) (nb - k)
      rw [← h2] at h3
      linarith
  have hsum : ∑ x ∈ M, ((n x - k : ℤ) : ℝ)^2 ≤ 16 * V := by
    calc _ ≤ ∑ x ∈ M, (8 * (c x)^2 + 8 * (e x - eb)^2) := by
          refine sum_le_sum fun x _ => ?_
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hint x) 2
          rw [sq_abs, mul_pow, sq_abs] at h1
          have h2 : (n x : ℝ) - nb = c x - (e x - eb) := by rw [hcx x]; ring
          rw [h2] at h1
          nlinarith only [h1, sq_nonneg (c x + (e x - eb))]
      _ = 8 * ∑ x ∈ M, (c x)^2 + 8 * ∑ x ∈ M, (e x - eb)^2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by nlinarith only [hsq, hcentered, hη', hV, mul_le_mul_of_nonneg_right hη' hV]
  have hmean : m * |nb - k| ≤ 16 * V := by
    have h1 : m * (nb - k) = ∑ x ∈ M, ((n x - k : ℤ) : ℝ) := by
      push_cast
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hmc, hnb]; field_simp
    rw [show m * |nb - k| = |m * (nb - k)| by rw [abs_mul, abs_of_pos hm], h1]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)).trans hsum
    by_cases h0 : n x - k = 0
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ |((n x - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      rw [← sq_abs ((n x - k : ℤ) : ℝ)]
      nlinarith only [h1]
  have hmean2 : m * (nb - k)^2 ≤ 256 * V^2 / m := by
    rw [le_div_iff₀ hm]
    have := pow_le_pow_left₀ (by positivity) hmean 2
    rw [mul_pow, sq_abs] at this
    nlinarith only [this]
  calc ∑ x ∈ M, intDist (c x) ≤
        ∑ x ∈ M, (3 * (nb - k)^2 + 3 * (e x)^2 + 3 * eb^2) := by
        refine sum_le_sum fun x _ => (intDist_le _ (n x - k)).trans ?_
        have h1 : c x - ((n x - k : ℤ) : ℝ) = -(nb - k) + e x - eb := by
          push_cast; rw [hcx x]; ring
        rw [h1]
        nlinarith only [sq_nonneg ((nb - k) + e x), sq_nonneg ((nb - k) - eb), sq_nonneg (e x + eb)]
    _ = 3 * (m * (nb - k)^2) + 3 * ∑ x ∈ M, (e x)^2 + 3 * (m * eb^2) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, sum_const]
        simp only [nsmul_eq_mul, hmc]; ring
    _ ≤ 3 * (256 * V^2 / m) + 3 * (η * V) + 3 * (η * V) := by gcongr
    _ = _ := by ring

/-- Average over a uniform design of `h` labels of a nonnegative sum over ordered pairs of
free labels. The design leaves at least three quarters of the part. -/
theorem free_pairs_to_all {α : Type*} [DecidableEq α] (M : Finset α) (h : ℕ) (f : α → α → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hh : 4 * h ≤ M.card) (B : ℝ)
    (hB : ∑ H ∈ M.powersetCard h, ∑ x ∈ M \ H, ∑ y ∈ M \ H, f x y ≤
      (M.powersetCard h).card * B) :
    ∑ x ∈ M, ∑ y ∈ M, f x y ≤ 2 * B := by
  have hcardpos : 0 < (M.powersetCard h).card := by
    rw [card_powersetCard]; exact Nat.choose_pos (by omega)
  -- a fixed label is used by a quarter of the designs
  have hone : ∀ x ∈ M, 4 * ((M.powersetCard h).filter (x ∈ ·)).card ≤
      (M.powersetCard h).card := by
    intro x hx
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      have : (M.powersetCard 0).filter (x ∈ ·) = ∅ := by
        rw [powersetCard_zero]; ext H; simp
        rintro rfl; simp
      rw [this]; simp
    · obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m, M.card = m + 1 := ⟨M.card - 1, by have := card_pos.mpr ⟨x, hx⟩; omega⟩
      have hc : ((M.powersetCard (j+1)).filter (x ∈ ·)).card = m.choose j := by
        have hcongr : ((M.powersetCard (j+1)).filter (x ∈ ·)) =
            ((M.erase x).powersetCard j).image (insert x) := by
          ext H
          simp only [mem_filter, mem_powersetCard, mem_image]
          constructor
          · rintro ⟨⟨hs, hc⟩, hxH⟩
            exact ⟨H.erase x, ⟨erase_subset_erase _ hs, by rw [card_erase_of_mem hxH, hc]; rfl⟩,
              insert_erase hxH⟩
          · rintro ⟨G, ⟨hs, hc⟩, rfl⟩
            have hxG : x ∉ G := fun hG => (mem_erase.mp (hs hG)).1 rfl
            exact ⟨⟨insert_subset hx (hs.trans (erase_subset _ _)),
              by rw [card_insert_of_notMem hxG, hc]⟩, mem_insert_self _ _⟩
        rw [hcongr, card_image_of_injOn, card_powersetCard, card_erase_of_mem hx, hm]
        · rfl
        · intro G hG G' hG' e
          have h1 : x ∉ G := fun h =>
            (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hG)).1 h)).1 rfl
          have h2 : x ∉ G' := fun h =>
            (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hG')).1 h)).1 rfl
          rw [← erase_insert h1, ← erase_insert h2]
          exact congrArg (fun S => S.erase x) e
      rw [hc, card_powersetCard, hm]
      have hid := Nat.add_one_mul_choose_eq m j
      rw [hm] at hh
      have h3 : 4 * m.choose j * (j + 1) ≤ (m+1).choose (j+1) * (j + 1) := by
        rw [← hid]
        calc _ = (4 * (j + 1)) * m.choose j := by ring
          _ ≤ (m + 1) * m.choose j := Nat.mul_le_mul_right _ hh
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos j)
  -- hence each pair is free in half of the designs
  have hpair : ∀ x ∈ M, ∀ y ∈ M, (M.powersetCard h).card ≤
      2 * ((M.powersetCard h).filter fun H => x ∉ H ∧ y ∉ H).card := by
    intro x hx y hy
    have h1 := hone x hx
    have h2 := hone y hy
    have h3 : (M.powersetCard h).card ≤
        ((M.powersetCard h).filter fun H => x ∉ H ∧ y ∉ H).card +
          (((M.powersetCard h).filter (x ∈ ·)).card +
            ((M.powersetCard h).filter (y ∈ ·)).card) := by
      refine (card_le_card ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
      intro H hH
      simp only [mem_union, mem_filter]
      by_cases a : x ∈ H
      · exact Or.inr (Or.inl ⟨hH, a⟩)
      · by_cases b : y ∈ H
        · exact Or.inr (Or.inr ⟨hH, b⟩)
        · exact Or.inl ⟨hH, a, b⟩
    omega
  have hswap : ∑ H ∈ M.powersetCard h, ∑ x ∈ M \ H, ∑ y ∈ M \ H, f x y =
      ∑ x ∈ M, ∑ y ∈ M,
        (((M.powersetCard h).filter fun H => x ∉ H ∧ y ∉ H).card : ℝ) * f x y := by
    have e1 : ∀ H ∈ M.powersetCard h, ∑ x ∈ M \ H, ∑ y ∈ M \ H, f x y =
        ∑ x ∈ M, ∑ y ∈ M, if x ∉ H ∧ y ∉ H then f x y else 0 := by
      intro H _
      have : M \ H = M.filter (· ∉ H) := by ext; simp
      rw [this, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_filter]
      by_cases hx : x ∈ H <;> simp [hx]
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hswap] at hB
  have hc : (0 : ℝ) < (M.powersetCard h).card := by exact_mod_cast hcardpos
  have hlow : ((M.powersetCard h).card : ℝ) * ∑ x ∈ M, ∑ y ∈ M, f x y ≤
      2 * ∑ x ∈ M, ∑ y ∈ M,
        (((M.powersetCard h).filter fun H => x ∉ H ∧ y ∉ H).card : ℝ) * f x y := by
    simp only [mul_sum]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpair x hx y hy) (hf x y)
  have : ((M.powersetCard h).card : ℝ) * ∑ x ∈ M, ∑ y ∈ M, f x y ≤
      (M.powersetCard h).card * (2 * B) := by linarith
  exact le_of_mul_le_mul_left this hc

end WindowLong
