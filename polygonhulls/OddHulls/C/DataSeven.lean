module

public import OddHulls.C.Range

/-! `k = 7`, `5 ≤ n ≤ 21`, against `Target.words_seven`. At `n = 9` two groups of three edges and one more hub edge need exact values. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C.Check
open Real
open Chains (ang rad)

def H7 : List ℕ := [0, 111964, 222520, 330278, 433883, 532031, 623489, 707106]
def c7 : Cst := ⟨7, 11099175, 10953233, 10953195, 7031942, 3129505, 15977132, 4338830, 20765269, 9749282, [23,
  4338861, 7818329, 9749282, 9749282, 7818329, 4338861], [10000000, 9749282, 9009697, 7818329, 6234911, 4338861,
  2225230, 23, 2225230, 4338861, 6234911, 7818329, 9009697, 9749282]⟩
def r7 : List (ℕ × ℕ × ℕ) := [(3, 1, 120153268), (4, 1, 167180788), (5, 1, 217475619), (6, 1, 276925093), (7, 2,
  333754546), (8, 1, 404619471), (9, 1, 479558466), (10, 0, 561231783), (11, 0, 649399535), (12, 0, 741034034), (13,
  0, 841623784), (14, 0, 944673646), (15, 0, 1059139179), (16, 0, 1171343552), (17, 0, 1299844909), (18, 0,
  1428545218), (19, 0, 1566201086)]

/-- `z x` from below, for `l ≤ x ≤ u`. -/
def val (z : ℤ) (l u : ℕ) : ℤ := if 0 ≤ z then z * l else z * u
theorem val_le {z : ℤ} {l u : ℕ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ u) : (val z l u : ℝ) ≤ z * x := by
  unfold val; split_ifs with h
  · push_cast; exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
  · push_cast; exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast (not_le.1 h).le)

/-- `X < D (seven n - cell2 7)`. -/
def sevenOk (n X : ℕ) : Bool :=
  let v := seven2 n
  decide (2 * X * dn 7 H7 5 + 7 * up 7 H7 2 * D <
    (val v.1 (dn 7 H7 2) (up 7 H7 2) + val v.2.1 (dn 7 H7 4) (up 7 H7 4) + val v.2.2 (dn 7 H7 6) (up 7 H7 6)) * dn 7 H7 5)

theorem h7 : Half 7 H7 := half_ok (by norm_num) (by decide +kernel)

theorem sevenOk_lt {n X : ℕ} (h : sevenOk n X = true) : (X : ℝ) < (seven n - cell2 7) * D := by
  have h1 := of_decide_eq_true h
  have b : ∀ j ≤ 7, (dn 7 H7 j : ℝ) ≤ sin (j * (ang 7 / 2)) * D ∧ sin (j * (ang 7 / 2)) * D ≤ up 7 H7 j := fun j hj =>
    ⟨dn_ok h7 (by norm_num) hj, up_ok h7 (by norm_num) hj⟩
  have e : ang 7 = π / 7 := by simp [ang]
  have b2 := b 2 (by norm_num); have b4 := b 4 (by norm_num); have b6 := b 6 (by norm_num); have b5 := b 5 (by norm_num)
  rw [show ((2 : ℕ) : ℝ) * (ang 7 / 2) = π / 7 by rw [e]; push_cast; ring] at b2
  rw [show ((4 : ℕ) : ℝ) * (ang 7 / 2) = 2 * π / 7 by rw [e]; push_cast; ring] at b4
  rw [show ((6 : ℕ) : ℝ) * (ang 7 / 2) = 3 * π / 7 by rw [e]; push_cast; ring] at b6
  rw [show ((5 : ℕ) : ℝ) * (ang 7 / 2) = π / 2 - π / 7 by rw [e]; push_cast; ring, sin_pi_div_two_sub] at b5
  have p5 : (0 : ℝ) < dn 7 H7 5 := by have : 0 < dn 7 H7 5 := by decide +kernel
                                      exact_mod_cast this
  have v1 := val_le (z := (seven2 n).1) b2.1 b2.2
  have v2 := val_le (z := (seven2 n).2.1) b4.1 b4.2
  have v3 := val_le (z := (seven2 n).2.2) b6.1 b6.2
  have hc : 0 < cos (π / 7) := e ▸ cos_ang_pos (k := 7) (by norm_num)
  have h2 : (2 * (X : ℝ) * dn 7 H7 5 + 7 * up 7 H7 2 * D <
    (val (seven2 n).1 (dn 7 H7 2) (up 7 H7 2) + val (seven2 n).2.1 (dn 7 H7 4) (up 7 H7 4) + val (seven2 n).2.2 (dn 7 H7 6) (up 7 H7 6)) * dn 7 H7 5) := by
    exact_mod_cast h1
  have K : 2 * cell2 7 * D * dn 7 H7 5 ≤ 7 * up 7 H7 2 * D := by
    have h3 : 2 * cell2 7 * cos (π / 7) = 7 * sin (π / 7) := by
      unfold cell2; rw [e, tan_eq_sin_div_cos]; push_cast; field_simp
    have h4 : 0 ≤ cell2 7 := by
      unfold cell2; rw [e, tan_eq_sin_div_cos]
      have : 0 ≤ sin (π / 7) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      positivity
    calc 2 * cell2 7 * D * dn 7 H7 5 ≤ 2 * cell2 7 * D * (cos (π / 7) * D) := mul_le_mul_of_nonneg_left b5.1 (by positivity)
      _ = 7 * (sin (π / 7) * D) * D := by linear_combination (D : ℝ) ^ 2 * h3
      _ ≤ _ := by have := b2.2; gcongr
  have h6 : 2 * (X : ℝ) * dn 7 H7 5 < (2 * (seven n - cell2 7) * D) * dn 7 H7 5 := by
    have : 2 * seven n * D = (seven2 n).1 * (sin (π / 7) * D) + (seven2 n).2.1 * (sin (2 * π / 7) * D) + (seven2 n).2.2 * (sin (3 * π / 7) * D) := by
      unfold seven; ring
    have h7 := mul_le_mul_of_nonneg_right (add_le_add (add_le_add v1 v2) v3) p5.le
    rw [← this] at h7
    linarith
  have := lt_of_mul_lt_mul_right h6 p5.le
  linarith

theorem i7 : items c7 10 4 [0, 1, 2, 3, 4] r7 = true := by decide +kernel
theorem s7 : (r7.all fun r => sevenOk (r.1 + 2) r.2.2) = true := by decide +kernel

theorem loses_7 (g : Given) (hw : Target.words_seven) : ∀ r ∈ r7, Loses 7 (r.1 + 1) := fun r hr => by
  have hC : ContactOk 7 H7 11099175 10953233 11099152 10953195 := by decide +kernel
  have hc : mk 7 H7 11099175 10953233 10953195 = c7 := by decide +kernel
  have ok : c7.Ok (2 * rad 7) (contactOne 7) := hc ▸ contact_mk (by norm_num) (by decide) h7 hC
  have hf : ∀ (x : ℕ) (f : ℕ → Bool), force x f = f x := fun x f => force_eq x f
  have h1 := i7
  rw [items, forceList_eq (forceList_eq (forceList_eq hf)), List.all_eq_true] at h1
  have he : (r7.all fun r => r.2.1 = 0 ∨ r.1 + 1 ≤ 10) = true := by decide +kernel
  have t3 := List.all_eq_true.1 he r hr
  simp only [decide_eq_true_eq] at t3
  have hm : 1 ≤ r.1 := by
    have : (r7.all fun r => 1 ≤ r.1) = true := by decide +kernel
    simpa using List.all_eq_true.1 this r hr
  exact loses_item (c := c7) g ok (by norm_num) (fun h0 => t3.resolve_left h0) (item_ok (h1 r hr))
    ⟨_, hw (r.1 + 1) (by omega), sevenOk_lt (List.all_eq_true.1 s7 r hr)⟩

end OddHulls.C.Check
