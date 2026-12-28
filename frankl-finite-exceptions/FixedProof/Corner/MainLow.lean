module

public import FixedProof.Corner.MainBd
public import FixedProof.LargeT.Rows

@[expose] public section

/-! Lemma 5: approximate values of the parameters, one-row moments, and the lower bound for `Ω`. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

set_option maxHeartbeats 800000 in
/-- approximate values with relative error `δ` -/
theorem near_vals (r : ℕ) {δ : ℝ} (hδ : 0 < δ) : Ev r fun P =>
    ((1 - δ) * P.h ≤ 1 / r - P.a ∧ 1 / r - P.a ≤ (1 + δ) * P.h) ∧
    ((1 - δ) * P.h ≤ P.b - 1 / r ∧ P.b - 1 / r ≤ (1 + δ) * P.h) ∧
    ((1 - δ) * (2 * P.h / P.v) ≤ P.L ∧ P.L ≤ (1 + δ) * (2 * P.h / P.v)) ∧
    P.h ≤ δ ∧ ((1 - δ) * (P.w * P.h) ≤ P.t / r ∧ P.t / r ≤ (1 + δ) * (P.w * P.h)) ∧
    P.w ≤ (1 / 2 + δ) * P.n ∧ (1 - δ) * P.w ≤ P.n - P.w ∧
    Real.log P.w ≤ δ * (P.w * P.h ^ 2) ∧ 1 ≤ δ * (P.w * P.h) ∧ 1 ≤ δ * P.w := by
  obtain ⟨C, hC, h⟩ := dat_bounds r
  refine ((h.and (ev_sg r (show 0 < min δ 1 / (4 * C) by positivity))).and (ev_t r (1 / δ))).imp fun P ⟨⟨h, hs⟩, ht⟩ => ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hs0 := P.sg0
  have w0 := P.w0
  have n0 := P.n0
  have hr0 := P.r0
  have hr3 := P.r3'
  rw [le_div_iff₀ (by positivity)] at hs
  have hC0 : 0 < C := by linarith
  have m1 : min δ 1 ≤ δ := min_le_left _ _
  have m2 : min δ 1 ≤ 1 := min_le_right _ _
  have CS : C * P.sg ≤ δ / 4 ∧ C * P.sg ≤ 1 / 4 := by constructor <;> linarith
  have sC : P.sg ≤ C * P.sg := le_mul_of_one_le_left hs0.le hC
  have Ch : C * P.h ≤ C * P.sg := by gcongr
  have s1 : P.sg ≤ 1 := by linarith
  have hh2 : C * P.h ^ 2 ≤ δ / 4 * P.h := by
    have := mul_le_mul_of_nonneg_right (Ch.trans CS.1) h0.le
    linarith
  have hδh : 0 < δ * P.h := by positivity
  obtain ⟨a1, a2⟩ := abs_le.mp h2
  obtain ⟨a3, a4⟩ := abs_le.mp h3
  obtain ⟨a5, a6⟩ := abs_le.mp h4
  obtain ⟨a7, a8⟩ := abs_le.mp h5
  have v1 : 0 < P.v ∧ P.v ≤ 1 := by
    unfold Dat.v
    have h1 : 1 / (r:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr3
    have h2 : 0 < 1 / (r:ℝ) := by positivity
    generalize 1 / (r:ℝ) = q at h1 h2
    constructor <;> nlinarith only [h1, h2]
  have hv : P.h ≤ 2 * P.h / P.v := by
    rw [le_div_iff₀ v1.1]
    have := mul_le_mul_of_nonneg_left v1.2 h0.le
    linarith only [this, h0]
  have hv2 := mul_le_mul_of_nonneg_left hv hδ.le
  have hwC : C * P.h * P.w ≤ δ / 4 * P.w := by
    exact mul_le_mul_of_nonneg_right (Ch.trans CS.1) w0.le
  have e1 : P.t / (r * P.h) * P.h = P.t / r := by field_simp
  have b1 := mul_le_mul_of_nonneg_right a7 h0.le
  have b2 := mul_le_mul_of_nonneg_right a8 h0.le
  have b3 := mul_le_mul_of_nonneg_right hwC h0.le
  have hwh : 0 < δ * (P.w * P.h) := by positivity
  have hσ2 : C * P.sg ^ 2 ≤ δ / 4 := by
    have : P.sg ^ 2 ≤ P.sg := by rw [sq]; exact mul_le_of_le_one_left hs0.le s1
    have := mul_le_mul_of_nonneg_left this hC0.le
    linarith only [this, CS.1]
  refine ⟨⟨by linarith only [a1, a2, hh2, hδh], by linarith only [a1, a2, hh2, hδh]⟩,
    ⟨by linarith only [a3, a4, hh2, hδh], by linarith only [a3, a4, hh2, hδh]⟩,
    ⟨by linarith only [a5, a6, hh2, hδh, hv2], by linarith only [a5, a6, hh2, hδh, hv2]⟩, by linarith only [h1, sC, CS.1, hδ],
    ⟨by linarith only [b1, b2, b3, e1, hwh], by linarith only [b1, b2, b3, e1, hwh]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine h6.trans (mul_le_mul_of_nonneg_right (by linarith only [Ch, CS.1, hδ]) n0.le)
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ w0.le) h7
    linarith only [Ch, CS.1, hδ]
  · refine h12.trans (mul_le_mul_of_nonneg_right (by linarith only [hσ2, hδ]) (by positivity))
  · have : C * P.sg ^ 3 ≤ δ := by
      have : P.sg ^ 3 ≤ P.sg ^ 2 := pow_le_pow_of_le_one hs0.le s1 (by norm_num)
      have := mul_le_mul_of_nonneg_left this hC0.le
      linarith
    exact h11.trans (mul_le_mul_of_nonneg_right this (by positivity))
  · rw [div_le_iff₀ hδ] at ht
    have := mul_le_mul_of_nonneg_left h8 hδ.le
    linarith

/-- the two rates stay inside `[1/(2r), 1 - 1/(2r)]` -/
theorem ab_box (r : ℕ) : Ev r fun P => 1 / (2 * r) ≤ P.a ∧ P.a ≤ 1 / r ∧ 1 / r ≤ P.b ∧ P.b ≤ 1 / 2 ∧ P.a ≤ P.b ∧
    P.b ≤ 1 - 1 / (2 * r) ∧ P.a ≤ 1 - 1 / (2 * r) ∧ 1 / (2 * r) ≤ P.b ∧ 0 < 1 / (2 * r : ℝ) := by
  by_cases hr : 3 ≤ r
  swap
  · exact Ev.of fun P => absurd P.r3 hr
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  refine (near_vals r (show 0 < 1 / (4 * (r:ℝ)) by positivity)).imp fun P h => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, a5, -⟩ := h
  have h0 := P.h0
  have e1 : 1 / (4 * (r:ℝ)) = 1 / r / 4 := by field_simp
  have e2 : 1 / (2 * (r:ℝ)) = 1 / r / 2 := by field_simp
  have q1 : 1 / (r:ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr'
  have q0 : 0 < 1 / (r:ℝ) := by positivity
  rw [e1] at a1 a2 a3 a4 a5; rw [e2]
  generalize 1 / (r:ℝ) = q at *
  have k1 : q / 4 * P.h ≤ 1 / 12 * P.h := mul_le_mul_of_nonneg_right (by linarith) h0.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- exponential moments of `s_v` and `s_j - s_v`, with the size fixed (`LargeT.row_bound` with uniform constants) -/
theorem row_bound (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P =>
    ∀ v j : ℕ, v ≤ j → j ≤ P.n → ∀ l m : ℝ, |l| ≤ 1 → |m| ≤ 1 → ∀ q : ℝ, (P.n:ℝ) + 1 ≤ q * (P.n - j + 1) →
    rowE P.n P.d P.a P.b v (fun A => Real.exp (l * sz v A + m * ((sz j A : ℝ) - sz v A))) ≤
      C * √q * Real.exp (v * (P.a * l + l ^ 2) + (j - v) * (P.b * m + m ^ 2)) := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, Ev.of fun P => absurd P.r3 hr⟩
  have hc : 0 < 1 / (2 * (r:ℝ)) := by have : (3:ℝ) ≤ r := by exact_mod_cast hr
                                      positivity
  obtain ⟨C, hC, hb⟩ := bin_upper hc
  refine ⟨max C 1, le_max_right _ _, (ab_box r).imp fun P hab v j hvj hjn l m hl hm q hq => ?_⟩
  obtain ⟨c, Q⟩ := P.toPar
  obtain ⟨-, -, -, -, -, b2, -, b1, -⟩ := hab
  unfold rowE
  have hM0 : (0:ℝ) ≤ C / √(((P.n - j : ℕ) : ℝ) + 1) := by positivity
  have hM : ∀ i, atom (Ico j P.n) (pv P.a P.b v) i ≤ C / √(((P.n - j : ℕ) : ℝ) + 1) := fun i => by
    rw [atom_const (q := P.b) (fun x hx => by
      have := (mem_Ico.mp hx).1
      simp [pv, show ¬ x < v by omega]), Nat.card_Ico]
    exact hb P.b b1 b2 _ _
  let u : ℕ → ℝ := fun x => if x < v then Real.exp l else Real.exp m
  have hu : ∀ x, 0 < u x := fun x => by simp only [u]; split <;> exact Real.exp_pos _
  have h1 := cond (range_disj j P.n) (fun x _ => Q.pv01 v x) hM hM0 P.d (fun J => ∏ x ∈ J, u x)
    (fun J => prod_nonneg fun x _ => (hu x).le)
  rw [← range_split hjn, sum_pw_mul] at h1
  have h2 : ∀ A, Real.exp (l * sz v A + m * ((sz j A : ℝ) - sz v A)) = ∏ x ∈ A ∩ range j, u x := by
    intro A
    rw [range_split hvj, inter_union_distrib_left, prod_union
      ((range_disj v j).mono inter_subset_right inter_subset_right),
      prod_congr (s₁ := A ∩ range v) (g := fun _ => Real.exp l) rfl
        (fun x hx => by simp [u, mem_range.mp (mem_inter.mp hx).2]),
      prod_congr (s₁ := A ∩ Ico v j) (g := fun _ => Real.exp m) rfl
        (fun x hx => by simp [u, not_lt.mpr (mem_Ico.mp (mem_inter.mp hx).2).1]),
      prod_const, prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [sz_add hvj]; push_cast; unfold sz; ring
  have h3 : ∏ x ∈ range j, (1 - pv P.a P.b v x + pv P.a P.b v x * u x) ≤
      Real.exp (v * (P.a * l + l ^ 2) + (j - v) * (P.b * m + m ^ 2)) := by
    rw [range_split hvj, prod_union (range_disj v j),
      prod_congr (s₁ := range v) (g := fun _ => 1 - P.a + P.a * Real.exp l) rfl
        (fun x hx => by simp [u, pv, mem_range.mp hx]),
      prod_congr (s₁ := Ico v j) (g := fun _ => 1 - P.b + P.b * Real.exp m) rfl
        (fun x hx => by simp [u, pv, not_lt.mpr (mem_Ico.mp hx).1]),
      prod_const, prod_const, card_range, Nat.card_Ico, Real.exp_add]
    have a0 := Q.a0; have b0 := Q.b0; have b1 := Q.b1; have ab := Q.ab
    have k1 := one_label a0.le (by linarith) hl
    have k2 := one_label b0.le b1.le hm
    have n1 : 0 ≤ 1 - P.a + P.a * Real.exp l := by have := mul_pos a0 (Real.exp_pos l); linarith
    have n2 : 0 ≤ 1 - P.b + P.b * Real.exp m := by have := mul_pos b0 (Real.exp_pos m); linarith
    rw [show ((j:ℝ) - v) = ((j - v : ℕ) : ℝ) by rw [Nat.cast_sub hvj], Real.exp_nat_mul, Real.exp_nat_mul]
    gcongr
  simp only [h2]
  have hjn' : (((P.n - j : ℕ) : ℝ) + 1) = P.n - j + 1 := by rw [Nat.cast_sub hjn]
  have hp : (0:ℝ) < P.n - j + 1 := by rw [← hjn']; positivity
  have hq0 : 0 < q := by
    by_contra h; push Not at h
    have : q * ((P.n:ℝ) - j + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hp.le
    have : (0:ℝ) ≤ P.n := by positivity
    linarith
  have h4 : √((P.n:ℝ) + 1) * (C / √(((P.n - j : ℕ) : ℝ) + 1)) ≤ max C 1 * √q := by
    rw [hjn', mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr hp), mul_assoc, ← Real.sqrt_mul hq0.le, mul_comm]
    have := Real.sqrt_le_sqrt hq
    gcongr
    exact le_max_left _ _
  have pn : 0 ≤ ∏ x ∈ range j, (1 - pv P.a P.b v x + pv P.a P.b v x * u x) := prod_nonneg fun x _ => by
    have := Q.pv01 v x
    have := mul_nonneg this.1 (hu x).le
    linarith [(Q.pv01 v x).2]
  calc _ ≤ √((P.n:ℝ) + 1) * (C / √(((P.n - j : ℕ) : ℝ) + 1) *
        ∏ x ∈ range j, (1 - pv P.a P.b v x + pv P.a P.b v x * u x)) := by
        gcongr; exact h1
    _ = (√((P.n:ℝ) + 1) * (C / √(((P.n - j : ℕ) : ℝ) + 1))) *
        ∏ x ∈ range j, (1 - pv P.a P.b v x + pv P.a P.b v x * u x) := by ring
    _ ≤ _ := by gcongr

/-- the constant of the tilting identity -/
noncomputable def Dat.un (P : Dat r) : ℝ := unit P.n P.t P.d P.ρ P.b

theorem Dat.un_pos (P : Dat r) : 0 < P.un := by obtain ⟨c, Q⟩ := P.toPar; exact Q.unit_pos

theorem lay_calc {κ u A B M N N' x y : ℝ} (hκ : 0 < κ) (hu : 0 < u) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hN' : 0 < N') (s1 : M ≤ A * B) (s2 : N' ≤ N) (l1 : κ / M ≤ x) (l2 : κ / N' ≤ y) :
    κ ^ 2 / A * u / B ≤ u * N * (x * y) := by
  have h1 : κ / (A * B) ≤ x := (div_le_div_of_nonneg_left hκ.le hM s1).trans l1
  have h2 : κ / N ≤ y := (div_le_div_of_nonneg_left hκ.le hN' s2).trans l2
  have h3 : κ / (A * B) * (κ / N) ≤ x * y := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ u * N by positivity)
  have e : u * N * (κ / (A * B) * (κ / N)) = κ ^ 2 / A * u / B := by field_simp
  linarith

set_option maxHeartbeats 800000 in
/-- a block of width near `w` is feasible and large -/
theorem block_large (r : ℕ) {R : ℝ} (hR : 0 < R) : ∃ κ : ℝ, 0 < κ ∧ Ev r fun P => ∀ m K : ℕ, m = P.t + r * K →
    |(m:ℝ) - P.w| ≤ R → m ≤ P.n ∧ K ≤ P.d ∧ κ * P.un / √(P.w + 1) ≤ (layer P.n P.d m K).card := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, one_pos, Ev.of fun P => absurd P.r3 hr⟩
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hc : 0 < 1 / (2 * (r:ℝ)) := by positivity
  obtain ⟨κ₁, hκ, N₀, hL⟩ := bin_lower hc (show (0:ℝ) < R + R by positivity)
  refine ⟨κ₁ ^ 2 / √(R + 1), by positivity, (((ab_box r).and (near_vals r (show (0:ℝ) < 1 / 4 by norm_num))).and
    (ev_t r (4 * (R + N₀ + 1)))).imp fun P ⟨⟨hab, hv⟩, ht⟩ m K hm hmw => ?_⟩
  obtain ⟨c, Q⟩ := P.toPar
  obtain ⟨a1, a2, b1, b2, -, b3, a3, b4, -⟩ := hab
  obtain ⟨-, -, -, -, -, w1, w2, -⟩ := hv
  obtain ⟨m1, m2⟩ := abs_le.mp hmw
  have w0 := P.w0
  have tw := P.tw
  have N0 : (0:ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hmr : (m:ℝ) = P.t + r * K := by rw [hm]; push_cast; ring
  have hmn' : (m:ℝ) + N₀ + 1 ≤ P.n := by linarith
  have hmn : m + N₀ + 1 ≤ P.n := by exact_mod_cast hmn'
  have hN₀m : N₀ ≤ m := by
    have : (N₀:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have wt := P.wt; have wd := P.wd
  have aw : r * (P.a * P.w) = P.w - P.t := by linarith
  have a0 := P.a0
  have b0 : 0 < P.b := by linarith
  have ab1 : |P.a * (m - P.w)| ≤ R := by
    rw [abs_mul, abs_of_pos a0]
    calc _ ≤ 1 * R := by gcongr; linarith
      _ = R := one_mul R
  have ab2 : |P.b * (m - P.w)| ≤ R := by
    rw [abs_mul, abs_of_pos b0]
    calc _ ≤ 1 * R := by gcongr; linarith
      _ = R := one_mul R
  have ab3 : |((m:ℝ) - P.w) / r| ≤ R := by
    rw [abs_div, abs_of_pos hr0]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hmw
  have eK : (K:ℝ) = P.a * P.w + (m - P.w) / r := by field_simp; linarith
  have q1 : |(K:ℝ) - m * P.a| ≤ R + R := by
    have : (K:ℝ) - m * P.a = (m - P.w) / r - P.a * (m - P.w) := by rw [eK]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have hKd : (K:ℝ) ≤ P.d := by
    have e : (P.d:ℝ) - K = (P.n - P.w) * P.b - (m - P.w) / r := by rw [eK]; linarith
    have h1 : (P.n - P.w) * (1 / r) ≤ (P.n - P.w) * P.b := by gcongr; linarith
    have h2 : R ≤ P.n - P.w := by linarith
    have h3 : ((m:ℝ) - P.w) / r ≤ R / r := by gcongr
    have h4 : R / r ≤ (P.n - P.w) * (1 / r) := by rw [div_eq_mul_one_div]; gcongr
    linarith
  have hKd' : K ≤ P.d := by exact_mod_cast hKd
  have q2 : |((P.d - K : ℕ):ℝ) - (P.n - m : ℕ) * P.b| ≤ R + R := by
    rw [Nat.cast_sub hKd', Nat.cast_sub (by omega)]
    have : (P.d:ℝ) - K - (P.n - m) * P.b = P.b * (m - P.w) - (m - P.w) / r := by rw [eK]; linarith
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have l1 := (hL P.a a1 a3 m K hN₀m q1).2
  have l2 := (hL P.b b4 b3 (P.n - m) (P.d - K) (by omega) q2).2
  refine ⟨by omega, hKd', ?_⟩
  rw [Q.layer_card (by omega) hKd' hm]
  have u0 : 0 < unit P.n P.t P.d P.ρ P.b := P.un_pos
  have b2 := bin_nonneg a0.le (by linarith : P.a ≤ 1) m K
  have s1 : √((m:ℝ) + 1) ≤ √(R + 1) * √(P.w + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ R * P.w := by positivity
    nlinarith
  have s2 : √(((P.n - m : ℕ):ℝ) + 1) ≤ √((P.n:ℝ) + 1) := by
    refine Real.sqrt_le_sqrt ?_
    have : ((P.n - m : ℕ):ℝ) ≤ P.n := by exact_mod_cast Nat.sub_le _ _
    linarith
  unfold Dat.un
  exact lay_calc hκ u0 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) s1 s2 l1 l2

theorem block_rows {n t d m K : ℕ} (hmn : m ≤ n) (hm : m = t + r * K) : Rows n t d fun _ : Fin r => ball n d m K :=
  ball_rows hmn (K := fun _ => K) (by simp; omega)

/-- **Lemma 5** -/
theorem lower_bound (r : ℕ) : ∃ κ : ℝ, 0 < κ ∧ Ev r fun P => (κ * P.un / √(P.w + 1)) ^ r ≤ Om r P.n P.t P.d := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, one_pos, Ev.of fun P => absurd P.r3 hr⟩
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  obtain ⟨κ, hκ, h⟩ := block_large r hr0
  refine ⟨κ, hκ, h.imp fun P h => ?_⟩
  have hwt : 0 ≤ (P.w - P.t) / r := div_nonneg (by linarith [P.tw]) hr0.le
  set K := ⌈(P.w - P.t) / r⌉₊ with hK
  have k1 : (P.w - P.t) / r ≤ K := Nat.le_ceil _
  have k2 : (K:ℝ) < (P.w - P.t) / r + 1 := Nat.ceil_lt_add_one hwt
  have k1' : P.w - P.t ≤ r * K := by rwa [div_le_iff₀ hr0, mul_comm] at k1
  have k2' : r * K < P.w - P.t + r := by
    have : r * (K:ℝ) < r * ((P.w - P.t) / r + 1) := mul_lt_mul_of_pos_left k2 hr0
    have e : r * ((P.w - P.t) / r + 1) = P.w - P.t + r := by field_simp
    linarith
  obtain ⟨h1, h2, h3⟩ := h (P.t + r * K) K rfl (by push_cast; rw [abs_le]; constructor <;> linarith)
  have hB := (block_rows (r := r) (d := P.d) h1 rfl).le'
  simp only [prod_const, card_univ, Fintype.card_fin] at hB
  refine le_trans (pow_le_pow_left₀ ?_ (h3.trans (Nat.cast_le.mpr (card_le_card layer_sub))) r) hB
  have := P.un_pos; have := P.w0
  positivity

end Corner
