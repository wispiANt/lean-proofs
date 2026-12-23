module

public import ArStar.Simple
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-! A numerical condition for the bound at odd `r`, and the bound for all odd `r ≥ 59`. -/

namespace ArStar

open Finset

/-- Crude penalties. -/
def zS (k u : ℕ) : ℚ := (u + 1) / (u + (2 * k + 2 - u) / 2).choose u

/-- Their weighted sum. -/
def SZ (k : ℕ) : ℚ := ∑ u ∈ Icc 1 (2 * k), (2 * k + 1).choose u * zS k u

lemma wt_mul_pr {k a e : ℕ} (h : a + e ≤ 2 * k + 1) :
    wt k a * pr k a e = ((2 * k + 1 - a - e : ℕ) + 1) / (2 * k + 1 - a).choose e := by
  have h1 : ((2 * k + 1).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : a ≤ 2 * k + 1)).ne'
  have h2 : ((2 * k + 1 - a).choose e : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : e ≤ 2 * k + 1 - a)).ne'
  have h3 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  unfold wt pr
  field_simp

lemma far_crude {k : ℕ} (hk : 3 ≤ k) :
    FarBound k (((2 * k).choose (k - 1) : ℚ) / (4 * k ^ 2)) := by
  intro F v b hF1 hint hb hv hfr
  have hW : Fintype.card (Fin (2 * k + 1)) = 2 * k + 1 := Fintype.card_fin _
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hb0 : (0 : ℚ) ≤ b := by positivity
  rw [div_le_iff₀ (by positivity)]
  rcases far_basic hk hF1 hint hb hv hfr with h | ⟨δ, h1, h2, h3⟩
  · have h' : ((2 * k).choose (k - 1) : ℚ) ≤ 6 * k * b := by exact_mod_cast h
    nlinarith [mul_nonneg hb0 (by linarith : (0 : ℚ) ≤ k)]
  · have h4 : δ ≤ (k - 1) * b := by
      rcases Nat.eq_zero_or_pos δ with h0 | h0
      · omega
      have := missing_linear (by omega) hW hF1 hint v (t := 2 * k - 2) h0 hb h1 (by omega)
        (h2.trans_eq (by rw [← Nat.choose_symm (by omega : k - 2 ≤ 2 * k - 2)]; congr 1; omega))
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (j + 1) - 2 - (j + 1) + 1 = j by omega] at this
      rw [Nat.add_sub_cancel]
      nlinarith
    have h4' : (δ : ℚ) ≤ (k - 1) * b := by
      have : (δ : ℚ) ≤ ((k - 1 : ℕ) : ℚ) * b := by exact_mod_cast h4
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have h5 : ((k : ℚ) + 1) * (2 * k).choose (k - 1) ≤ 2 * k * ((2 * k + 1) * δ + k * b) := by
      exact_mod_cast h3
    have h6 : (2 * (k : ℚ) + 1) * δ ≤ (2 * k + 1) * ((k - 1) * b) :=
      mul_le_mul_of_nonneg_left h4' (by positivity)
    have h7 : 2 * (k : ℚ) * ((2 * k + 1) * δ + k * b) ≤ 2 * k * ((2 * k + 1) * ((k - 1) * b) + k * b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 : 2 * (k : ℚ) * ((2 * k + 1) * ((k - 1) * b) + k * b) ≤ (k + 1) * (b * (4 * k ^ 2)) := by
      have : 0 ≤ (b : ℚ) * k := by positivity
      nlinarith
    exact le_of_mul_le_mul_left (h5.trans (h7.trans h8)) (by positivity)

/-- One numerical condition is enough. -/
theorem odd_simple {k : ℕ} (hk : 3 ≤ k)
    (h : (SZ k + (2 * k + 1)) * (4 * k ^ 2 * (k + 2)) ≤ 3 * (2 * k).choose (k - 1)) :
    Bound (2 * k + 1) := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hz : ∀ u, 0 ≤ zS k u := fun u => by unfold zS; positivity
  have hS0 : 0 ≤ SZ k := sum_nonneg fun u _ => mul_nonneg (by positivity) (hz u)
  have hg1 : 1 - ((k : ℚ) - 1) / (k + 2) = 3 / (k + 2) := by field_simp; ring
  have hk2 : (0 : ℚ) < k + 2 := by linarith
  have hC : ((2 * k).choose (k - 1) : ℚ) ≤ (2 * k - 2).choose (k - 2) * (4 * k ^ 2) := by
    have h1 := Nat.add_one_mul_choose_eq (2 * k - 1) (k - 2)
    have h2 := Nat.choose_mul_succ_eq (2 * k - 2) (k - 2)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 2 + 1 = k - 1 by omega] at h1
    rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega, show 2 * k - 1 - (k - 2) = k + 1 by omega] at h2
    have h1' : 2 * (k : ℚ) * (2 * k - 1).choose (k - 2) = (2 * k).choose (k - 1) * (k - 1) := by
      have : ((2 * k : ℕ) : ℚ) * (2 * k - 1).choose (k - 2) = (2 * k).choose (k - 1) * ((k - 1 : ℕ) : ℚ) := by
        exact_mod_cast h1
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
    have h2' : ((2 * k - 2).choose (k - 2) : ℚ) * (2 * k - 1) = (2 * k - 1).choose (k - 2) * (k + 1) := by
      have : ((2 * k - 2).choose (k - 2) : ℚ) * ((2 * k - 1 : ℕ) : ℚ) =
          (2 * k - 1).choose (k - 2) * ((k + 1 : ℕ) : ℚ) := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
    have p1 : (0 : ℚ) ≤ (2 * k).choose (k - 1) := by positivity
    have p2 : (0 : ℚ) ≤ (2 * k - 1).choose (k - 2) := by positivity
    have p3 : (0 : ℚ) ≤ (2 * k - 2).choose (k - 2) := by positivity
    generalize ((2 * k).choose (k - 1) : ℚ) = x at *
    generalize ((2 * k - 1).choose (k - 2) : ℚ) = y at *
    generalize ((2 * k - 2).choose (k - 2) : ℚ) = w at *
    have h3 : x * ((k - 1) * (k + 1)) = w * (2 * k * (2 * k - 1)) := by
      calc x * ((k - 1) * (k + 1)) = (x * (k - 1)) * (k + 1) := by ring
        _ = 2 * k * (y * (k + 1)) := by rw [← h1']; ring
        _ = _ := by rw [← h2']; ring
    have h4 : x ≤ x * ((k - 1) * (k + 1)) := by nlinarith
    have h5 : w * (2 * k * (2 * k - 1)) ≤ w * (4 * k ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) p3
    linarith
  set B : ℚ := (((2 * k).choose (k - 1) : ℕ) : ℚ) with hB
  have hmain : SZ k + (2 * k + 1) ≤ 3 / (k + 2) * (B / (4 * k ^ 2)) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith
  refine odd_bound hk (g := ((k : ℚ) - 1) / (k + 2)) (div_nonneg (by linarith) hk2.le)
    (by rw [div_le_one hk2]; linarith) (lam := fun a _ => wt k a) (nu := fun a _ => wt k a)
    (Z := SZ k) (b0 := B / (4 * k ^ 2))
    (fun a _ => by unfold wt; positivity) (fun a _ => by unfold wt; positivity)
    (perCycle_simple hk) (zS k) hz ?_ ?_ le_rfl ?_ (far_crude hk) ?_ ?_
  · intro a e ha hak hae hek hh
    rw [wt_mul_pr (by omega)]
    unfold zS
    have h1 : 2 * k + 1 - a = (2 * k + 1 - a - e) + e := by omega
    have h2 : (2 * k + 1 - a).choose e = (2 * k + 1 - a).choose (2 * k + 1 - a - e) :=
      (Nat.choose_symm (by omega : e ≤ 2 * k + 1 - a)).symm
    rw [h2]
    have h3 := Nat.choose_le_choose (2 * k + 1 - a - e)
      (show (2 * k + 1 - a - e) + (2 * k + 2 - (2 * k + 1 - a - e)) / 2 ≤ 2 * k + 1 - a by omega)
    have h4 := Nat.choose_pos (show 2 * k + 1 - a - e ≤
      (2 * k + 1 - a - e) + (2 * k + 2 - (2 * k + 1 - a - e)) / 2 by omega)
    gcongr
  · intro a e ha hae hek
    rw [wt_mul_pr (by omega), show 2 * k + 1 - a - (2 * k + 1 - e) = e - a by omega]
    unfold zS
    have h2 : (2 * k + 1 - a).choose (2 * k + 1 - e) = (2 * k + 1 - a).choose (e - a) := by
      rw [← Nat.choose_symm (by omega : 2 * k + 1 - e ≤ 2 * k + 1 - a)]; congr 1; omega
    rw [h2]
    have h3 := Nat.choose_le_choose (e - a)
      (show (e - a) + (2 * k + 2 - (e - a)) / 2 ≤ 2 * k + 1 - a by omega)
    have h4 := Nat.choose_pos (show e - a ≤ (e - a) + (2 * k + 2 - (e - a)) / 2 by omega)
    gcongr
  · rw [hg1, div_mul_eq_mul_div, le_div_iff₀ hk2]
    have : 2 * (k : ℚ) * SZ k * (k + 2) ≤ (SZ k + (2 * k + 1)) * (4 * k ^ 2 * (k + 2)) := by
      have h1 : 2 * (k : ℚ) ≤ 4 * k ^ 2 := by nlinarith
      have h2 : 2 * (k : ℚ) * SZ k ≤ 4 * k ^ 2 * (SZ k + (2 * k + 1)) :=
        mul_le_mul h1 (by linarith) hS0 (by positivity)
      calc _ ≤ 4 * (k : ℚ) ^ 2 * (SZ k + (2 * k + 1)) * (k + 2) := mul_le_mul_of_nonneg_right h2 hk2.le
        _ = _ := by ring
    linarith
  · rw [hg1]; linarith
  · rw [hg1]
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_le_iff₀ (by positivity)]; exact hC

lemma term_le {k u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 2 * k) :
    ((2 * k + 1).choose u : ℚ) * zS k u ≤ (2 * k + 1) ^ 2 * (5 / 4) ^ (2 * k + 1) := by
  obtain ⟨a, h, hn, hh, ha, ha'⟩ : ∃ a h, 2 * k + 1 = u + h + a ∧ (2 * k + 2 - u) / 2 = h ∧ a ≤ h ∧ h ≤ a + 1 :=
    ⟨2 * k + 1 - u - (2 * k + 2 - u) / 2, (2 * k + 2 - u) / 2, by omega, rfl, by omega, by omega⟩
  unfold zS
  rw [hh]
  have e1 : (u + h + a).choose u * (h + a).choose a = (u + h + a).choose a * (u + h).choose u := by
    have h3 := Nat.add_choose_mul_factorial_mul_factorial u (h + a)
    have h4 := Nat.add_choose_mul_factorial_mul_factorial h a
    have h5 := Nat.add_choose_mul_factorial_mul_factorial (u + h) a
    have h6 := Nat.add_choose_mul_factorial_mul_factorial u h
    rw [← add_assoc] at h3
    have s1 : (u + h + a).choose u = (u + h + a).choose (h + a) := by
      rw [← Nat.choose_symm (by omega : u ≤ u + h + a)]; congr 1; omega
    have s2 : (u + h).choose u = (u + h).choose h := by
      rw [← Nat.choose_symm (by omega : u ≤ u + h)]; congr 1; omega
    have hpos : 0 < u.factorial * h.factorial * a.factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    rw [s1, s2]
    calc _ = (u + h + a).choose (h + a) * u.factorial * ((h + a).choose a * h.factorial * a.factorial) := by ring
      _ = (u + h + a).choose a * ((u + h).choose h * u.factorial * h.factorial) * a.factorial := by
          rw [h4, h3, h6, h5]
      _ = _ := by ring
  have e2 : 4 ^ a ≤ (2 * a + 1) * (h + a).choose a := by
    refine (Nat.four_pow_le_two_mul_add_one_mul_central_binom a).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    exact Nat.choose_le_choose a (by omega)
  have e3 : ((u + h + a).choose a : ℚ) * (1 / 4) ^ a ≤ (5 / 4) ^ (u + h + a) := by
    have := add_pow (1 / 4 : ℚ) 1 (u + h + a)
    rw [show (1 / 4 : ℚ) + 1 = 5 / 4 by norm_num] at this
    rw [this]
    have h3 := single_le_sum (f := fun m => (1 / 4 : ℚ) ^ m * 1 ^ (u + h + a - m) * (u + h + a).choose m)
      (s := range (u + h + a + 1)) (fun m _ => by positivity) (mem_range.2 (show a < u + h + a + 1 by omega))
    simp only [one_pow, mul_one] at h3 ⊢
    linarith
  rw [hn]
  have p1 : (0 : ℚ) < (u + h).choose u := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℚ) < (h + a).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have e1' : ((u + h + a).choose u : ℚ) * (h + a).choose a = (u + h + a).choose a * (u + h).choose u := by
    exact_mod_cast e1
  have e2' : (4 : ℚ) ^ a ≤ (2 * a + 1) * (h + a).choose a := by exact_mod_cast e2
  have e4 : ((u + h + a).choose u : ℚ) / (u + h).choose u ≤ (2 * a + 1) * (5 / 4) ^ (u + h + a) := by
    rw [div_le_iff₀ p1]
    refine le_of_mul_le_mul_right ?_ p2
    rw [e1']
    have q4 : (0 : ℚ) < 4 ^ a := by positivity
    have e3' : ((u + h + a).choose a : ℚ) ≤ (5 / 4) ^ (u + h + a) * 4 ^ a := by
      rw [one_div, inv_pow] at e3
      calc ((u + h + a).choose a : ℚ) = (u + h + a).choose a * (4 ^ a)⁻¹ * 4 ^ a := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right e3 q4.le
    calc ((u + h + a).choose a : ℚ) * (u + h).choose u
        ≤ (5 / 4) ^ (u + h + a) * 4 ^ a * (u + h).choose u := mul_le_mul_of_nonneg_right e3' p1.le
      _ ≤ (5 / 4) ^ (u + h + a) * ((2 * a + 1) * (h + a).choose a) * (u + h).choose u := by gcongr
      _ = _ := by ring
  have hN : (2 * (k : ℚ) + 1) = u + h + a := by exact_mod_cast hn
  rw [hN]
  have hu : (u : ℚ) + 1 ≤ u + h + a := by
    have : u + 1 ≤ u + h + a := by omega
    exact_mod_cast this
  have ha2 : (2 * (a : ℚ) + 1) ≤ u + h + a := by
    have : 2 * a + 1 ≤ u + h + a := by omega
    exact_mod_cast this
  calc ((u + h + a).choose u : ℚ) * ((u + 1) / (u + h).choose u)
      = (u + 1) * ((u + h + a).choose u / (u + h).choose u) := by ring
    _ ≤ (u + 1) * ((2 * a + 1) * (5 / 4) ^ (u + h + a)) := mul_le_mul_of_nonneg_left e4 (by positivity)
    _ ≤ (u + h + a) * ((u + h + a) * (5 / 4) ^ (u + h + a)) := by gcongr
    _ = _ := by ring

lemma SZ_le (k : ℕ) (hk : 1 ≤ k) :
    SZ k + (2 * k + 1) ≤ (2 * k + 1) ^ 3 * (5 / 4) ^ (2 * k + 1) := by
  have h1 : SZ k ≤ ∑ u ∈ Icc 1 (2 * k), ((2 * k + 1) ^ 2 * (5 / 4) ^ (2 * k + 1) : ℚ) :=
    sum_le_sum fun u hu => term_le (mem_Icc.1 hu).1 (mem_Icc.1 hu).2
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
  push_cast at h1
  have h2 : (1 : ℚ) ≤ (5 / 4) ^ (2 * k + 1) := one_le_pow₀ (by norm_num)
  have h3 : (2 * (k : ℚ) + 1) ≤ (2 * k + 1) ^ 2 * (5 / 4) ^ (2 * k + 1) := by
    have h4 : (1 : ℚ) ≤ 2 * k + 1 := by linarith [(by positivity : (0 : ℚ) ≤ k)]
    calc (2 * (k : ℚ) + 1) ≤ (2 * k + 1) ^ 2 * 1 := by nlinarith
      _ ≤ _ := by gcongr
  calc _ ≤ 2 * (k : ℚ) * ((2 * k + 1) ^ 2 * (5 / 4) ^ (2 * k + 1)) +
        (2 * k + 1) ^ 2 * (5 / 4) ^ (2 * k + 1) := add_le_add h1 h3
    _ = _ := by ring

lemma growth (j : ℕ) : (10 : ℚ) * ((2 * (29 + j : ℕ) + 1) ^ 3 * ((29 + j : ℕ) : ℚ) ^ 2 *
    ((29 + j : ℕ) + 2) * ((29 + j : ℕ) + 1)) * (25 / 16) ^ (29 + j) ≤ 3 * 4 ^ (29 + j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hq : ((2 * (29 + (j + 1) : ℕ) + 1) ^ 3 * ((29 + (j + 1) : ℕ) : ℚ) ^ 2 *
        ((29 + (j + 1) : ℕ) + 2) * ((29 + (j + 1) : ℕ) + 1)) ≤
        2 * ((2 * (29 + j : ℕ) + 1) ^ 3 * ((29 + j : ℕ) : ℚ) ^ 2 *
          ((29 + j : ℕ) + 2) * ((29 + j : ℕ) + 1)) := by
      push_cast
      have : (0 : ℚ) ≤ j := by positivity
      rw [← sub_nonneg]
      ring_nf
      positivity
    have hp : (0 : ℚ) < (25 / 16) ^ (29 + j) := by positivity
    have h0 : (0 : ℚ) ≤ 4 ^ (29 + j) := by positivity
    rw [show 29 + (j + 1) = (29 + j) + 1 by omega] at hq ⊢
    rw [pow_succ (25 / 16 : ℚ), pow_succ (4 : ℚ)]
    generalize ((2 * (29 + j + 1 : ℕ) + 1) ^ 3 * ((29 + j + 1 : ℕ) : ℚ) ^ 2 *
        ((29 + j + 1 : ℕ) + 2) * ((29 + j + 1 : ℕ) + 1)) = q' at *
    generalize ((2 * (29 + j : ℕ) + 1) ^ 3 * ((29 + j : ℕ) : ℚ) ^ 2 *
          ((29 + j : ℕ) + 2) * ((29 + j : ℕ) + 1)) = q at *
    generalize ((25 / 16 : ℚ) ^ (29 + j)) = x at *
    generalize ((4 : ℚ) ^ (29 + j)) = y at *
    have h1 : q' * x ≤ 2 * q * x := mul_le_mul_of_nonneg_right hq hp.le
    nlinarith

theorem odd_large {k : ℕ} (hk : 29 ≤ k) : Bound (2 * k + 1) := by
  refine odd_simple (by omega) ?_
  have hkq : (29 : ℚ) ≤ k := by exact_mod_cast hk
  obtain ⟨j, hj⟩ : ∃ j, k = 29 + j := ⟨k - 29, by omega⟩
  have h1 := growth j
  rw [← hj] at h1
  have h2 := SZ_le k (by omega)
  have h3 : (4 : ℚ) ^ k ≤ 2 * (k + 1) * (2 * k).choose (k - 1) := by
    have a1 := Nat.four_pow_le_two_mul_self_mul_centralBinom k (by omega)
    have a2 := Nat.choose_succ_right_eq (2 * k) (k - 1)
    rw [show k - 1 + 1 = k by omega, show 2 * k - (k - 1) = k + 1 by omega] at a2
    rw [Nat.centralBinom_eq_two_mul_choose] at a1
    have : 4 ^ k ≤ 2 * (k + 1) * (2 * k).choose (k - 1) := by
      calc 4 ^ k ≤ 2 * k * (2 * k).choose k := a1
        _ = 2 * ((2 * k).choose k * k) := by ring
        _ = _ := by rw [a2]; ring
    exact_mod_cast this
  have e : ((5 : ℚ) / 4) ^ (2 * k + 1) = 5 / 4 * (25 / 16) ^ k := by
    rw [pow_succ, pow_mul]; norm_num; ring
  rw [e] at h2
  have hp : (0 : ℚ) < 2 * (k + 1) := by linarith
  refine le_of_mul_le_mul_left ?_ hp
  have c1 : (SZ k + (2 * (k : ℚ) + 1)) * (4 * (k : ℚ) ^ 2 * (k + 2)) ≤
      ((2 * (k : ℚ) + 1) ^ 3 * (5 / 4 * (25 / 16) ^ k)) * (4 * (k : ℚ) ^ 2 * (k + 2)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have c2 := mul_le_mul_of_nonneg_left c1 hp.le
  have c3 : 2 * ((k : ℚ) + 1) * (((2 * (k : ℚ) + 1) ^ 3 * (5 / 4 * (25 / 16) ^ k)) *
      (4 * (k : ℚ) ^ 2 * (k + 2))) =
      10 * ((2 * (k : ℚ) + 1) ^ 3 * (k : ℚ) ^ 2 * (k + 2) * (k + 1)) * (25 / 16) ^ k := by ring
  rw [c3] at c2
  linarith

end ArStar
