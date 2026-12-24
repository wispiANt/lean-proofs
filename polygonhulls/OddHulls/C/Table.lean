module

public import OddHulls.C.Item
public import EvenHulls.TriangleRat

/-! Constants of the checker from one table `H` of `10⁶ sin (i π/(4k))`, `i ≤ k`, at most 2 below. The enclosures come from
`EvenHulls.Triangle.Approx.approx_check` (own earlier code, Apache-2.0). -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C.Check
open Real
open Chains (ang rad)
open EvenHulls.Triangle.Approx

/-- `T` holds `10⁶ sin (i π/(2m))` for `i` in `is`, at most 2 below. -/
def waveCheck (m : ℕ) (n : ℕ) (H : List ℕ) : Bool :=
  let d := approxDen (ay m)
  (List.range n).all fun i => let l : ℤ := H.getD i 0
    decide (l * d ≤ 1000000 * approxNum (ax i 31415926) (ay m) (-3)) &&
    decide (1000000 * approxNum (ax i 31415927) (ay m) 3 ≤ (l + 2) * d)

theorem wave_ok {m n : ℕ} {H : List ℕ} (h : waveCheck m n H = true) (hm : 0 < m) {i : ℕ} (hi : i < n)
    (hi' : i * (3.1415927 / (2 * m : ℝ)) ≤ 1.5) :
    (H.getD i 0 : ℝ) ≤ 1000000 * sin (i * (π / (2 * m))) ∧ 1000000 * sin (i * (π / (2 * m))) ≤ H.getD i 0 + 2 := by
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := approx_check hm hi' h1.1 h1.2
  unfold wave EvenHulls.alpha at h2
  push_cast at h2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- `H` holds `10⁶ sin (i t/4)` for `i ≤ k`, at most 2 below. -/
def Half (k : ℕ) (H : List ℕ) : Prop := ∀ i ≤ k,
  (H.getD i 0 : ℝ) ≤ 1000000 * sin (i * (ang k / 4)) ∧ 1000000 * sin (i * (ang k / 4)) ≤ H.getD i 0 + 2

theorem half_ok {k : ℕ} {H : List ℕ} (hk : 5 ≤ k) (h : waveCheck (2 * k) (k + 1) H = true) : Half k H := fun i hi => by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have := wave_ok h (by omega) (i := i) (by omega) (by
    have : (i : ℝ) ≤ k := by exact_mod_cast hi
    push_cast; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  rw [show ang k / 4 = π / (2 * (2 * k : ℕ)) by unfold ang; push_cast; field_simp; ring]
  exact this

/-- Upper bound of `D sin (j t/2)`, `j ≤ k`. -/
def up (k : ℕ) (H : List ℕ) (j : ℕ) : ℕ := D - 2 * H.getD (k - j) 0 ^ 2 / 100000
/-- Lower bound of `D sin (j t/2)`, `j ≤ k`. -/
def dn (k : ℕ) (H : List ℕ) (j : ℕ) : ℕ := D - (2 * (H.getD (k - j) 0 + 2) ^ 2 / 100000 + 1)

section
variable {k : ℕ} {H : List ℕ}

theorem half_nonneg (hk : 5 ≤ k) {i : ℕ} (hi : i ≤ k) : 0 ≤ sin (i * (ang k / 4)) := by
  have h1 := ang_pos hk
  have h2 : (i : ℝ) ≤ k := by exact_mod_cast hi
  have h3 := mul_ang hk
  refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  nlinarith [pi_pos]

theorem sin_half (hk : 5 ≤ k) {j : ℕ} (hj : j ≤ k) :
    sin (j * (ang k / 2)) = 1 - 2 * sin ((k - j : ℕ) * (ang k / 4)) ^ 2 := by
  have h := mul_ang hk
  have e : (j : ℝ) * (ang k / 2) = π / 2 - 2 * ((k - j : ℕ) * (ang k / 4)) := by rw [← h]; push_cast [Nat.cast_sub hj]; ring
  rw [e, sin_pi_div_two_sub, cos_two_mul, cos_sq']; ring

theorem up_ok (hH : Half k H) (hk : 5 ≤ k) {j : ℕ} (hj : j ≤ k) : sin (j * (ang k / 2)) * D ≤ up k H j := by
  have h1 := (hH (k - j) (by omega)).1
  rw [sin_half hk hj]
  set x := sin ((k - j : ℕ) * (ang k / 4)); set h := H.getD (k - j) 0 with hh
  have h2 : (h : ℝ) ^ 2 ≤ (1000000 * x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have h3 : ((2 * h ^ 2 / 100000 : ℕ) : ℝ) ≤ (2 * h ^ 2 : ℕ) / (100000 : ℕ) := Nat.cast_div_le
  have h4 : ((D : ℕ) : ℝ) ≤ ((D - 2 * h ^ 2 / 100000 : ℕ) : ℝ) + (2 * h ^ 2 / 100000 : ℕ) := by exact_mod_cast le_tsub_add
  rw [up, ← hh]
  push_cast at h3 h4 ⊢
  linarith

theorem dn_ok (hH : Half k H) (hk : 5 ≤ k) {j : ℕ} (hj : j ≤ k) : dn k H j ≤ sin (j * (ang k / 2)) * D := by
  have h1 := (hH (k - j) (by omega)).2
  have h5 := half_nonneg hk (show k - j ≤ k by omega)
  have h6 : 0 ≤ sin (j * (ang k / 2)) := by
    have h2 : (j : ℝ) ≤ k := by exact_mod_cast hj
    have h3 := mul_ang hk; have h4 := ang_pos hk
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    nlinarith [pi_pos]
  rcases Nat.eq_zero_or_pos (dn k H j) with h0 | h0
  · rw [h0]; push_cast; positivity
  rw [sin_half hk hj]
  unfold dn at h0 ⊢
  set x := sin ((k - j : ℕ) * (ang k / 4)); set h := H.getD (k - j) 0
  have h2 : (1000000 * x) ^ 2 ≤ ((h : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 := up_div (2 * (h + 2) ^ 2) (y := 100000) (by norm_num)
  rw [Nat.cast_sub (by omega)]
  push_cast at h3 ⊢
  linarith
end

/-- The constants of a norm with weights `A`, `B`, from bounds of the weights and the table. -/
def mk (k : ℕ) (H : List ℕ) (A B Bl : ℕ) : Cst where
  k := k
  A := A
  B := B
  Bl := Bl
  b0 := B * 1000000 / (k * H.getD 2 0) + 1
  al := up k H (k - 1) * 1000000 / (H.getD 2 0 * (2 * k)) + 1
  kt := k * (H.getD 2 0 + 2) * (10 * D) / dn k H (k - 1) + 1
  st := 10 * H.getD 4 0
  ct := up k H (k - 2) * 1000000 / H.getD 4 0 + 1
  cu := up k H (k - 1)
  S := (List.range k).map fun d => up k H (min (2 * d) (2 * k - 2 * d))
  C := (List.range (2 * k)).map fun y => up k H (max (k - y) (y - k))

/-- What must be positive, checked with the table. -/
def Pos (k : ℕ) (H : List ℕ) : Prop := 0 < H.getD 2 0 ∧ 0 < H.getD 4 0 ∧ 0 < dn k H (k - 1)

section
variable {k : ℕ} {H : List ℕ} {A B : ℝ}

theorem si_eq (k : ℕ) : si k = sin ((2 : ℕ) * (ang k / 4)) := by rw [si]; congr 1; push_cast; ring
theorem sin_ang_eq (k : ℕ) : sin (ang k) = sin ((4 : ℕ) * (ang k / 4)) := by congr 1; push_cast; ring
theorem co_eq (hk : 5 ≤ k) : co k = sin ((k - 1 : ℕ) * (ang k / 2)) := by
  rw [co, ← sin_pi_div_two_sub, ← mul_ang hk]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
theorem cos_ang_eq (hk : 5 ≤ k) : cos (ang k) = sin ((k - 2 : ℕ) * (ang k / 2)) := by
  rw [← sin_pi_div_two_sub, ← mul_ang hk]; congr 1; push_cast [Nat.cast_sub (by omega : 2 ≤ k)]; ring

theorem mk_ok (hk : 5 ≤ k) (ho : Odd k) (hH : Half k H) (hp : Pos k H) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hAB : A * co k ≤ B)
    (hBA : B ≤ A) {Au Bu Bl : ℕ} (hA : A * D ≤ Au) (hB : B * D ≤ Bu) (hBl : Bl ≤ B * D) : (mk k H Au Bu Bl).Ok A B := by
  obtain ⟨p2, p4, pc⟩ := hp
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hs := si_pos hk; have hc := co_pos hk
  have hD := D_pos
  have s2 : (H.getD 2 0 : ℝ) ≤ 1000000 * si k := by rw [si_eq]; exact (hH 2 (by omega)).1
  have s2' : 1000000 * si k ≤ H.getD 2 0 + 2 := by rw [si_eq]; exact (hH 2 (by omega)).2
  have s4 : (H.getD 4 0 : ℝ) ≤ 1000000 * sin (ang k) := by rw [sin_ang_eq]; exact (hH 4 (by omega)).1
  have c1 : co k * D ≤ up k H (k - 1) := by rw [co_eq hk]; exact up_ok hH hk (by omega)
  have c1' : dn k H (k - 1) ≤ co k * D := by rw [co_eq hk]; exact dn_ok hH hk (by omega)
  have c2 : cos (ang k) * D ≤ up k H (k - 2) := by rw [cos_ang_eq hk]; exact up_ok hH hk (by omega)
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have p2' : (0 : ℝ) < H.getD 2 0 := by exact_mod_cast p2
  have p4' : (0 : ℝ) < H.getD 4 0 := by exact_mod_cast p4
  have pc' : (0 : ℝ) < dn k H (k - 1) := by exact_mod_cast pc
  have sines : ∀ j ≤ 2 * k, |sin (j * (ang k / 2))| * D ≤ up k H (min j (2 * k - j)) := fun j hj => by
    have key : ∀ i ≤ k, |sin (i * (ang k / 2))| * D ≤ up k H i := fun i hi => by
      have h0 : 0 ≤ sin (i * (ang k / 2)) := by
        have h2 : (i : ℝ) ≤ k := by exact_mod_cast hi
        have h3 := mul_ang hk; have h4 := ang_pos hk
        refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
        nlinarith [pi_pos]
      rw [abs_of_nonneg h0]; exact up_ok hH hk hi
    rcases le_total j k with h | h
    · rw [min_eq_left (by omega)]; exact key j h
    · rw [min_eq_right (by omega)]
      refine le_trans (le_of_eq (congrArg (fun x : ℝ => x * (D : ℝ)) ?_)) (key (2 * k - j) (by omega))
      rw [← sin_pi_sub, ← mul_ang hk]; congr 2; push_cast [Nat.cast_sub hj]; ring
  have hD' : ((D : ℕ) : ℝ) = 10 * 1000000 := by norm_num
  refine ⟨hk, ho, A0, B0, hAB, hBA, hA, hB, hBl, ?_, ?_, ?_, ?_, ?_, ?_, c1, ?_, ?_, fun d hd => ?_, fun y hy => ?_⟩
  · have h1 := up_div (Bu * 1000000) (y := k * H.getD 2 0) (Nat.mul_pos (by omega) p2)
    refine le_trans ?_ (by exact_mod_cast h1)
    change B / (k * si k) * D ≤ _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.mul_pos (by omega) p2)]
    push_cast
    have := mul_le_mul hB s2 p2'.le (Nat.cast_nonneg Bu)
    have := mul_le_mul_of_nonneg_left this hkR.le
    push_cast at this; linarith
  · have h1 := up_div (up k H (k - 1) * 1000000) (y := H.getD 2 0 * (2 * k)) (Nat.mul_pos p2 (by omega))
    refine le_trans ?_ (by exact_mod_cast h1)
    change co k / si k / (2 * k) * D ≤ _
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.mul_pos p2 (by omega))]
    push_cast
    have := mul_le_mul c1 s2 p2'.le (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * k)
    push_cast at this; linarith
  · have h1 := up_div (k * (H.getD 2 0 + 2) * (10 * D)) (y := dn k H (k - 1)) pc
    refine le_trans ?_ (by exact_mod_cast h1)
    change k * tan (ang k / 2) * D ≤ _
    rw [tan_eq_sin_div_cos]; change k * (si k / co k) * D ≤ _
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hc (by exact_mod_cast pc)]
    have h2 := mul_le_mul s2' c1' pc'.le (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k * 10)
    push_cast at h3 ⊢
    linarith
  · change 0 < 10 * H.getD 4 0; omega
  · change ((10 * H.getD 4 0 : ℕ) : ℝ) ≤ sin (ang k) * D
    push_cast; linarith
  · have h1 := up_div (up k H (k - 2) * 1000000) (y := H.getD 4 0) p4
    refine le_trans ?_ (by exact_mod_cast h1)
    change cos (ang k) / sin (ang k) * D ≤ _
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hst p4']
    push_cast
    have := mul_le_mul c2 s4 p4'.le (Nat.cast_nonneg _)
    push_cast at this; linarith
  · simp [mk]
  · simp [mk]
  · have hd' : d < k := hd
    have : (mk k H Au Bu Bl).S.getD d 0 = up k H (min (2 * d) (2 * k - 2 * d)) := by
      simp [mk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd']
    rw [this]
    refine le_trans (le_of_eq (congrArg (fun x : ℝ => x * (D : ℝ)) ?_)) (sines (2 * d) (by omega))
    congr 2; push_cast; change (d : ℝ) * ang k = _; ring
  · have hy' : y < 2 * k := hy
    have : (mk k H Au Bu Bl).C.getD y 0 = up k H (max (k - y) (y - k)) := by
      simp [mk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy']
    rw [this]
    change |cos (y * (ang k / 2))| * D ≤ _
    have h3 := mul_ang hk
    rcases le_total y k with h | h
    · rw [max_eq_left (by omega)]
      refine le_trans (le_of_eq (congrArg (fun x : ℝ => x * (D : ℝ)) ?_)) ((sines (k - y) (by omega)).trans (le_of_eq ?_))
      · rw [← sin_pi_div_two_sub, ← h3]; congr 2; push_cast [Nat.cast_sub h]; ring
      · rw [min_eq_left (by omega)]
    · rw [max_eq_right (by omega)]
      refine le_trans (le_of_eq (congrArg (fun x : ℝ => x * (D : ℝ)) ?_)) ((sines (y - k) (by omega)).trans (le_of_eq ?_))
      · rw [← sin_pi_div_two_sub, ← abs_neg, ← sin_neg, ← h3]; congr 2; push_cast [Nat.cast_sub h]; ring
      · rw [min_eq_left (by omega)]
end

/-- Bounds of the weights of the contact norm. -/
def ContactOk (k : ℕ) (H : List ℕ) (Au Bu Al Bl : ℕ) : Prop :=
  Pos k H ∧ D * D ≤ Au * dn k H (k - 2) ∧ Al * up k H (k - 2) ≤ D * D ∧
    2 * 10 ^ 18 * (Au * up k H (k - 1)) + Au ^ 2 * (H.getD 2 0 + 2) ^ 2 * (H.getD 4 0 + 2) ≤ 2 * 10 ^ 18 * D * Bu ∧
    2 * 10 ^ 18 * D * Bl ≤ 2 * 10 ^ 18 * (Al * dn k H (k - 1)) + Al ^ 2 * H.getD 2 0 ^ 2 * H.getD 4 0
instance {k : ℕ} {H : List ℕ} {Au Bu Al Bl : ℕ} : Decidable (ContactOk k H Au Bu Al Bl) := by
  unfold ContactOk Pos; infer_instance

theorem cos_ang_pos {k : ℕ} (hk : 5 ≤ k) : 0 < cos (ang k) :=
  cos_pos_of_mem_Ioo ⟨by linarith [ang_pos hk, pi_pos], by linarith [ang_le hk, pi_pos]⟩

theorem contactOne_eq {k : ℕ} (hk : 5 ≤ k) :
    contactOne k = 2 * rad k * co k + (2 * rad k) ^ 2 * si k ^ 2 * sin (ang k) / 2 := by
  have : cos (ang k) = 1 - 2 * si k ^ 2 := by
    rw [show ang k = 2 * (ang k / 2) by ring, cos_two_mul, cos_sq']; unfold si; ring
  unfold contactOne; rw [show 1 - cos (ang k) = 2 * si k ^ 2 by rw [this]; ring]; ring

theorem contact_weights {k : ℕ} (hk : 5 ≤ k) :
    0 ≤ 2 * rad k ∧ 0 ≤ contactOne k ∧ 2 * rad k * co k ≤ contactOne k ∧ contactOne k ≤ 2 * rad k := by
  have hc := co_pos hk; have hs := si_pos hk; have h1 := cos_ang_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have hr : 0 < rad k := by unfold rad; positivity
  have e := contactOne_eq hk
  have p : 0 ≤ (2 * rad k) ^ 2 * si k ^ 2 * sin (ang k) / 2 := by positivity
  refine ⟨by positivity, by rw [e]; positivity, by linarith, ?_⟩
  have h2 : rad k * sin (ang k) ≤ 1 / 2 := by
    have h3 : sin (ang k) ≤ cos (ang k) := by
      rw [← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (ang_pos hk).le (by linarith [ang_pos hk, pi_pos]) (by linarith [ang_le hk, pi_pos])
    unfold rad; rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have h4 := si_co (k := k)
  have h5 : co k ≤ 1 := cos_le_one _
  have h6 : si k ^ 2 ≤ 2 * (1 - co k) := by nlinarith
  have h7 : (2 * rad k) ^ 2 * si k ^ 2 * sin (ang k) / 2 = 2 * rad k * (rad k * sin (ang k) * si k ^ 2) := by ring
  have h8 : rad k * sin (ang k) * si k ^ 2 ≤ 1 - co k := by
    calc _ ≤ 1 / 2 * si k ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ _ := by linarith
  rw [e, h7]
  nlinarith

theorem contact_bounds {k : ℕ} {H : List ℕ} (hk : 5 ≤ k) (hH : Half k H) {Au Bu Al Bl : ℕ} (h : ContactOk k H Au Bu Al Bl) :
    2 * rad k * D ≤ Au ∧ Al ≤ 2 * rad k * D ∧ Bl ≤ contactOne k * D ∧ contactOne k * D ≤ Bu := by
  obtain ⟨hp, a1, a2, b1, b2⟩ := h
  obtain ⟨w1, w2, w3, w4⟩ := contact_weights hk
  have hct := cos_ang_pos hk
  have hA : 2 * rad k * cos (ang k) = 1 := by unfold rad; field_simp
  have hs := si_pos hk; have hc := co_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have s2 : (H.getD 2 0 : ℝ) ≤ 1000000 * si k := by rw [si_eq]; exact (hH 2 (by omega)).1
  have s2' : 1000000 * si k ≤ H.getD 2 0 + 2 := by rw [si_eq]; exact (hH 2 (by omega)).2
  have s4 : (H.getD 4 0 : ℝ) ≤ 1000000 * sin (ang k) := by rw [sin_ang_eq]; exact (hH 4 (by omega)).1
  have s4' : 1000000 * sin (ang k) ≤ H.getD 4 0 + 2 := by rw [sin_ang_eq]; exact (hH 4 (by omega)).2
  have c1 : co k * D ≤ up k H (k - 1) := by rw [co_eq hk]; exact up_ok hH hk (by omega)
  have c1' : dn k H (k - 1) ≤ co k * D := by rw [co_eq hk]; exact dn_ok hH hk (by omega)
  have c2 : cos (ang k) * D ≤ up k H (k - 2) := by rw [cos_ang_eq hk]; exact up_ok hH hk (by omega)
  have c2' : dn k H (k - 2) ≤ cos (ang k) * D := by rw [cos_ang_eq hk]; exact dn_ok hH hk (by omega)
  have hD := D_pos
  have a1' : (D : ℝ) * D ≤ Au * dn k H (k - 2) := by exact_mod_cast a1
  have a2' : (Al : ℝ) * up k H (k - 2) ≤ D * D := by exact_mod_cast a2
  have A1 : 2 * rad k * D ≤ Au := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hct hD)
    calc 2 * rad k * D * (cos (ang k) * D) = (2 * rad k * cos (ang k)) * (D * D) := by ring
      _ ≤ Au * dn k H (k - 2) := by rw [hA, one_mul]; exact a1'
      _ ≤ _ := mul_le_mul_of_nonneg_left c2' (Nat.cast_nonneg _)
  have A2 : Al ≤ 2 * rad k * D := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hct hD)
    calc (Al : ℝ) * (cos (ang k) * D) ≤ Al * up k H (k - 2) := mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg _)
      _ ≤ D * D := a2'
      _ = (2 * rad k * cos (ang k)) * (D * D) := by rw [hA, one_mul]
      _ = _ := by ring
  have e := contactOne_eq hk
  have E : 2 * 10 ^ 18 * D * (contactOne k * D) = 2 * 10 ^ 18 * ((2 * rad k * D) * (co k * D)) +
      (2 * rad k * D) ^ 2 * (1000000 * si k) ^ 2 * (1000000 * sin (ang k)) := by rw [e]; ring
  have D2 : (0 : ℝ) < 2 * 10 ^ 18 * D := by positivity
  refine ⟨A1, A2, and_comm.1 ⟨?_, ?_⟩⟩
  · refine le_of_mul_le_mul_left ?_ D2
    rw [E]
    refine le_trans ?_ (show (2 * 10 ^ 18 * ((Au : ℝ) * up k H (k - 1)) + (Au : ℝ) ^ 2 * ((H.getD 2 0 : ℕ) + 2) ^ 2 * ((H.getD 4 0 : ℕ) + 2) ≤
      2 * 10 ^ 18 * D * Bu) by exact_mod_cast b1)
    gcongr
  · refine le_of_mul_le_mul_left ?_ D2
    rw [E]
    refine le_trans (show (2 * 10 ^ 18 * (D : ℝ) * Bl ≤ 2 * 10 ^ 18 * ((Al : ℝ) * dn k H (k - 1)) + (Al : ℝ) ^ 2 * (H.getD 2 0 : ℕ) ^ 2 *
      (H.getD 4 0 : ℕ)) by exact_mod_cast b2) ?_
    gcongr

theorem contact_mk {k : ℕ} {H : List ℕ} (hk : 5 ≤ k) (ho : Odd k) (hH : Half k H) {Au Bu Al Bl : ℕ}
    (h : ContactOk k H Au Bu Al Bl) : (mk k H Au Bu Bl).Ok (2 * rad k) (contactOne k) := by
  obtain ⟨w1, w2, w3, w4⟩ := contact_weights hk
  obtain ⟨h1, -, h2, h3⟩ := contact_bounds hk hH h
  exact mk_ok hk ho hH h.1 w1 w2 w3 w4 h1 h3 h2

end OddHulls.C.Check
