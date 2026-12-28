module

public import BoundProof.First45.Dual
public import BoundProof.First45.Cells

@[expose] public section

open Finset
namespace First45

/-- the error of `X` at the cut `h` -/
noncomputable def U (r N : ℕ) (X : Finset ℕ) (h : ℕ) : ℝ := ((X \ range h).card : ℝ) - ((N:ℝ) - h)/r

variable {r t n d N P s Q J : ℕ} {D Kf : Finset (Finset ℕ)}

theorem U_wit (F : Fam r t n d D) (hr : 0 < r) (hn : N + t = n) (f : Fin r → Finset ℕ) (hf : ∀ k, f k ∈ D) :
    ∃ h ≤ n, ∑ k, U r N (f k) h ≤ 0 := by
  obtain ⟨h, h1, h2⟩ := F.wit f hf
  refine ⟨h, h1, ?_⟩
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : (h:ℝ) + ∑ k, ((f k \ range h).card:ℝ) ≤ N := by
    exact_mod_cast (by omega : h + ∑ k, (f k \ range h).card ≤ N)
  unfold U
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ r0]
  linarith

/-- moving the cut to the right by at most `s` -/
theorem U_shift (hr : 0 < r) (X : Finset ℕ) {h h' : ℕ} (h1 : h ≤ h') (h2 : h' ≤ h + s) : U r N X h' - (s:ℝ)/r ≤ U r N X h := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have h3 : ((X \ range h').card : ℝ) ≤ (X \ range h).card := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff subset_rfl (range_subset_range.mpr h1))
  have h4 : ((N:ℝ)-h)/r ≤ ((N:ℝ)-h')/r + s/r := by
    rw [← add_div]; gcongr
    have : (h':ℝ) ≤ h + s := by exact_mod_cast h2
    linarith
  unfold U; linarith

/-- **the weights** -/
theorem weights (F : Fam r t n d D) (hr : 0 < r) (hn : N + t = n) (hsQ : Q*s ≤ P) (hs0 : 0 < s) (hK : Kf ⊆ D) (hne : Kf.Nonempty)
    {e b : ℝ} (h1 : ∀ X ∈ Kf, ∀ a ≤ 2*Q, |U r N X (gp P s Q a)| ≤ b)
    (h2 : ∀ X ∈ Kf, ∀ h ≤ n, h < gp P s Q 0 ∨ gp P s Q (2*Q) < h → 0 < U r N X h)
    (hse : (s:ℝ) ≤ r*e/2) (hrb : 2*(((2*Q+1:ℕ):ℝ)+1)*b < r*e/2) :
    ∃ π : Fin (2*Q+1) → ℝ, (∀ a, 0 ≤ π a) ∧ ∑ a, π a = 1 ∧ ∀ X ∈ Kf, ∑ a, π a * U r N X (gp P s Q a) ≤ e := by
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  refine dual Kf hne (fun X (a : Fin (2*Q+1)) => U r N X (gp P s Q a)) (b := b) (fun X hX a => h1 X hX a (by omega)) r hrb fun f hf => ?_
  by_contra hn'
  push Not at hn'
  obtain ⟨h, hh, hw⟩ := U_wit F hr hn f fun k => hK (hf k)
  by_cases hc : h < gp P s Q 0 ∨ gp P s Q (2*Q) < h
  · have : 0 < ∑ k, U r N (f k) h := sum_pos (fun k _ => h2 _ (hf k) h hh hc) ⟨⟨0, hr⟩, mem_univ _⟩
    linarith
  · push Not at hc
    obtain ⟨c1, c2⟩ := hc
    -- the next grid position
    have key : ∃ a ≤ 2*Q, h ≤ gp P s Q a ∧ gp P s Q a ≤ h + s := by
      have hex : ∃ a, h ≤ gp P s Q a := ⟨2*Q, c2⟩
      classical
      refine ⟨Nat.find hex, Nat.find_min' hex c2, Nat.find_spec hex, ?_⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0]; omega
      · have h3 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
        have h4 := gp_succ (P := P) (s := s) (Q := Q) (a := Nat.find hex - 1)
        rw [Nat.sub_add_cancel h0] at h4
        omega
    obtain ⟨a, a1, a2, a3⟩ := key
    have h3 := hn' ⟨a, by omega⟩
    have h4 : ∑ k, (U r N (f k) (gp P s Q a) - (s:ℝ)/r) ≤ ∑ k, U r N (f k) h := sum_le_sum fun k _ => U_shift hr _ a2 a3
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ r0.ne'] at h4
    dsimp only at h3
    linarith

/-- the accumulated weight -/
noncomputable def tau (π : Fin (2*Q+1) → ℝ) (c : ℕ) : ℝ := ∑ a, if a.val ≤ c then π a else 0

variable {π : Fin (2*Q+1) → ℝ}

theorem tau_nonneg (h0 : ∀ a, 0 ≤ π a) (c : ℕ) : 0 ≤ tau π c := sum_nonneg fun a _ => by split_ifs; exacts [h0 a, le_rfl]
theorem tau_le (h0 : ∀ a, 0 ≤ π a) (h1 : ∑ a, π a = 1) (c : ℕ) : tau π c ≤ 1 := by
  rw [← h1]; exact sum_le_sum fun a _ => by split_ifs; exacts [le_rfl, h0 a]
theorem tau_mono (h0 : ∀ a, 0 ≤ π a) {c c' : ℕ} (h : c ≤ c') : tau π c ≤ tau π c' :=
  sum_le_sum fun a _ => by split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans h) h2, h0 a, le_rfl]
theorem tau_last (h1 : ∑ a, π a = 1) : tau π (2*Q) = 1 := by
  rw [← h1]; exact sum_congr rfl fun a _ => if_pos (by omega)

/-- the weighted error in terms of the cell counts -/
theorem weighted (hr : 0 < r) (hsQ : Q*s ≤ P) (hN : P + r*J = N) (h1 : ∑ a, π a = 1) (X : Finset ℕ) :
    ∑ a, π a * U r N X (gp P s Q a) = ((X \ range P).card - (J:ℝ)) +
      ∑ c : Fin (2*Q), (tau π c - if Q ≤ c.val then 1 else 0) * ((X ∩ cell P s Q c).card - (s:ℝ)/r) := by
  have h2 : ∀ a : Fin (2*Q+1), U r N X (gp P s Q a) = ((X \ range P).card - (J:ℝ)) +
      ∑ c : Fin (2*Q), th Q a c * ((X ∩ cell P s Q c).card - (s:ℝ)/r) := fun a => by
    have := err_grid (J := J) hr hsQ X (a := a) (by omega)
    rw [hN] at this; exact this
  simp only [h2, mul_add, sum_add_distrib]
  rw [← sum_mul, h1, one_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul]
  congr 1
  unfold th tau
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun a _ => by split_ifs <;> simp
  · rw [← sum_mul, h1, one_mul]

/-- **rounding**: at the position where the accumulated weight crosses 1/2 the error is small -/
theorem cross (hr : 0 < r) (hsQ : Q*s ≤ P) (hN : P + r*J = N) (h0 : ∀ a, 0 ≤ π a) (h1 : ∑ a, π a = 1) :
    ∃ a ≤ 2*Q, ∀ X : Finset ℕ, U r N X (gp P s Q a) ≤ ∑ a, π a * U r N X (gp P s Q a) +
      2 * ∑ c : Fin (2*Q), tau π c * (1 - tau π c) * ((X ∩ cell P s Q c).card + (s:ℝ)/r) := by
  classical
  have hex : ∃ a, 1/2 ≤ tau π a := ⟨2*Q, by rw [tau_last h1]; norm_num⟩
  have ha := Nat.find_min' hex (m := 2*Q) (by rw [tau_last h1]; norm_num)
  refine ⟨Nat.find hex, ha, fun X => ?_⟩
  set a := Nat.find hex with had
  rw [weighted hr hsQ hN h1 X]
  have h2 := err_grid (J := J) hr hsQ X ha
  rw [hN] at h2
  change ((X \ range (gp P s Q a)).card : ℝ) - ((N:ℝ) - gp P s Q a)/r ≤ _
  rw [h2, add_assoc]
  refine add_le_add_right ?_ _
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have t0 := tau_nonneg h0 c.val
  have t1 := tau_le h0 h1 c.val
  have x0 : (0:ℝ) ≤ (X ∩ cell P s Q c).card := Nat.cast_nonneg _
  have y0 : (0:ℝ) ≤ (s:ℝ)/r := by positivity
  set x : ℝ := ((X ∩ cell P s Q c).card : ℝ)
  set y : ℝ := (s:ℝ)/r
  set u := tau π c.val
  unfold th
  by_cases hc : a ≤ c.val
  · have h3 : 1/2 ≤ u := (Nat.find_spec hex).trans (tau_mono h0 hc)
    rw [if_pos hc]
    have h4 : (1-u)*(x+y) ≤ 2*(u*(1-u)*(x+y)) := by
      have : 0 ≤ (2*u-1)*((1-u)*(x+y)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      linarith
    have h5 : 0 ≤ (1-u)*y := mul_nonneg (by linarith) y0
    linarith
  · have h3 : u < 1/2 := not_le.mp (Nat.find_min hex (not_le.mp hc))
    rw [if_neg hc]
    have h4 : u*(x+y) ≤ 2*(u*(1-u)*(x+y)) := by
      have : 0 ≤ (1-2*u)*(u*(x+y)) := mul_nonneg (by linarith) (mul_nonneg t0 (by linarith))
      linarith
    have h5 : 0 ≤ u*x := mul_nonneg t0 x0
    linarith

end First45
