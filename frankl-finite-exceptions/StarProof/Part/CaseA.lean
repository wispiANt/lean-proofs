module

public import StarProof.Part.Last

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V U P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w a : ℕ} {F : Finset ℕ → ℝ} {i : ι} {q τ : ℝ}

/-! ### failure probabilities -/
/-- `S / (S + t²)` at most `C` -/
theorem frac_le {S t C : ℝ} (hS : 0 ≤ S) (ht : 0 < t) (h : S * (1 - C) ≤ C * t ^ 2) :
    S / (S + t ^ 2) ≤ C := by
  rw [div_le_iff₀ (by positivity)]; linarith

/-- the last point, with the maximal variance `q²/4` -/
theorem last_quarter (r : Rate l q) (hu : 1 ≤ u) (bounds : UnitBounds F) {x c C : ℝ} (hc : 0 < c)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hC : 0.25 * (1 - C) ≤ C * c ^ 2) {b : ℕ} (hb : b ≤ u) (hV : V.card = l * u + b) (hinc : Inc V F)
    (hx : ld V u F ≤ x) : avg V b (fun P => ind (x + c * q < ld (V \ P) u F)) ≤ C := by
  have hq := r.q0
  refine last_tail r hu bounds (x := x) (by nlinarith [mul_pos hc hq]) (fun m h0 hm h1 => ?_) b hb V hV hinc hx
  have h2 : 0 ≤ m - m ^ 2 := by nlinarith
  have h3 : c * q ≤ x + c * q - m := by linarith
  have h4 := mul_pos hc hq
  refine frac_le (by positivity) (by linarith) ?_
  have h5 := pow_le_pow_left₀ h4.le h3 2
  have h6 : (m - m ^ 2) * (1 - C) ≤ 0.25 * (1 - C) := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (m - 1/2)]) (by linarith)
  calc q ^ 2 * (m - m ^ 2) * (1 - C) = q ^ 2 * ((m - m^2) * (1 - C)) := by ring
    _ ≤ q ^ 2 * (C * c ^ 2) := mul_le_mul_of_nonneg_left (h6.trans hC) (sq_nonneg q)
    _ = C * (c * q) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hC0

section
variable (h : Inv D (l+1) u I V τ) (r : Rate l q) (hi : i ∈ I) (g : Gr V (l+1) u v w)
include h r hi g

/-- the new shares above `.60` -/
theorem Inv.new_shares {y : ℝ} (hx : ∀ j ∈ I, avg V u (ms D j) ≤ y) (hy : y < 0.60)
    (hxi : avg V u (mn D I) ≤ avg V u (ms D i)) :
    avg V u (fun P => ∑ j ∈ I.erase i, ind (0.60 < avg (V \ P) u (ms D j))) ≤ 0.00073 / (0.60 - y) ^ 2 := by
  have hq := r.q0; have hqs := r.q_small
  have hy0 : 0 < 0.60 - y := by linarith
  rw [avg_sum]
  have h1 : ∀ j ∈ I.erase i, avg V u (fun P => ind (0.60 < avg (V \ P) u (ms D j))) ≤
      (q ^ 2 / (0.60 - y) ^ 2) * avg V u (ms D j) := by
    intro j hj
    have hxj := hx j (mem_of_mem_erase hj)
    have hc := cheb (V := V) (A := fun P => 0.60 < avg (V \ P) u (ms D j)) hy0
      (fun P _ _ hA => ?_) (dev0 r g (F := ms D j) (ms_bounds j))
    · refine hc.trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (avg V u (ms D j))]) (sq_nonneg q)
    · refine le_trans ?_ (le_abs_self _)
      linarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_erase_mn r hi h.hI, avg_mn_erase r hi h.hI, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hH := h.mean_lt r
  have hH0 : 0 ≤ avg V u (mn D I) := mn_avg0
  set H := avg V u (mn D I)
  have e : q ^ 2 * (l * (H + q * (H - avg V u (ms D i)))) = q * (H + q * (H - avg V u (ms D i))) := by
    linear_combination q * (H + q * (H - avg V u (ms D i))) * r.lq
  rw [e]
  have : q * (H - avg V u (ms D i)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
  have := mul_le_mul hqs hH hH0 (by norm_num)
  norm_num at *; nlinarith

omit h in
/-- the last-point mean of the family, at least its mean -/
theorem ld_ge (hinc : Inc V (ms D i)) : avg V u (ms D i) ≤ ld V u (ms D i) := by
  have h1 := g.split_v (ms D i)
  have h2 := g.mean_v hinc
  rw [← g.ld_eq] at h1
  have hl := g.lR
  have h3 : 1 / (((l+1:ℕ)):ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [h1]; nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h2)]

/-! ### the mean on an event -/
omit h in
/-- conditional mean of the new average on an event of probability `z` -/
theorem sel_mean (hI : I.card = l + 1) (hH : avg V u (mn D I) ≤ 0.027) {A : Finset ℕ → Prop} {k z : ℝ}
    (hz : z = avg V u (fun P => ind (A P))) (hz0 : 0 ≤ z) (hk0 : 0 ≤ k) (hk : k ^ 2 * z = 1 - z)
    (hxi : avg V u (mn D I) ≤ avg V u (ms D i)) :
    avg V u (fun P => ind (A P) * avg (V \ P) u (mn D (I.erase i))) ≤
      z * (avg V u (mn D I) - q * (avg V u (ms D i) - 0.027 - 0.165 * k)) := by
  have hbig := g.big; have hq := r.q0
  set H := avg V u (mn D I) with hHd
  set x := avg V u (ms D i) with hx
  set S : Finset ℕ → ℝ := fun P => ind (A P) with hS
  set Hi := avg V u (mn D (I.erase i)) with hHi
  have eHi : Hi = H + q * (H - x) := avg_mn_erase r hi hI
  have hHi0 : 0 ≤ Hi := mn_avg0
  have hHi1 : Hi ≤ 0.027 := by
    have : q * (H - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
    linarith
  set X : Finset ℕ → ℝ := fun P => avg (V \ P) u (mn D (I.erase i)) - Hi with hX
  have hXm : avg V u X = 0 := by
    rw [hX, avg_sub, avg_const (by omega), avg_disj (by omega), hHi]; ring
  have hcov := cov (V := V) (by omega) (S := S) (fun P => ind_nonneg _) (fun P => ind_le _) hXm
  have hdev : avg V u (fun P => X P ^ 2) ≤ q ^ 2 * (Hi - Hi ^ 2) := dev0 r g mn_bounds
  rw [← hz] at hcov
  have hc : avg V u (fun P => S P * X P) ≤ 0.165 * k * z * q := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine hcov.trans ?_
    have e : z - z ^ 2 = k ^ 2 * z ^ 2 := by linear_combination -z * hk
    rw [e]
    calc _ ≤ k ^ 2 * z ^ 2 * (q ^ 2 * 0.027) := by
          refine mul_le_mul_of_nonneg_left (hdev.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg q))) (by positivity)
          nlinarith [sq_nonneg Hi]
      _ ≤ _ := by
          have : 0 ≤ k ^ 2 * z ^ 2 * q ^ 2 := by positivity
          norm_num at *; nlinarith
  have e1 : avg V u (fun P => S P * avg (V \ P) u (mn D (I.erase i))) = avg V u (fun P => S P * X P) + z * Hi := by
    rw [hz, ← avg_mul_right, ← avg_add]; exact avg_congr fun P _ _ => by simp only [hX]; ring
  rw [e1, eHi]
  have : z * (q * H) ≤ z * (q * 0.027) := by gcongr
  norm_num at *; nlinarith

/-- a choice from an event, with the barrier reset -/
theorem Inv.pick {A : Finset ℕ → Prop} {k z e : ℝ} (hA : ∀ P, A P → D i P ∧ (∀ j ∈ I.erase i, avg (V \ P) u (ms D j) ≤ 0.60) ∧
      ∀ h' : ℝ, h' ≤ avg V u (mn D I) - e * q → 20 * h' ≤ 1 - ld (V \ P) u (mn D (I.erase i)))
    (hz : z = avg V u (fun P => ind (A P))) (hz0 : 0 < z) (hk0 : 0 ≤ k) (hk : k ^ 2 * z = 1 - z)
    (hxi : avg V u (mn D I) ≤ avg V u (ms D i)) (he0 : 0 ≤ e) (he : e ≤ avg V u (ms D i) - 0.027 - 0.165 * k) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
  have hq := r.q0
  have h1 := sel_mean r hi g h.hI (h.mean_lt r) hz hz0.le hk0 hk hxi
  set H := avg V u (mn D I) with hH
  have h2 : ∃ P ⊆ V, P.card = u ∧ A P ∧ avg (V \ P) u (mn D (I.erase i)) ≤ H - e * q := by
    by_contra hn
    push Not at hn
    have hlt : 0 < avg V u (fun P => ind (A P)) := hz ▸ hz0
    obtain ⟨P0, hP0, hc0, hA0⟩ := exists_pos hlt
    have h3 : avg V u (fun P => ind (A P) * (avg (V \ P) u (mn D (I.erase i)) - (H - e * q))) ≤ 0 := by
      have e1 : ∀ P, ind (A P) * (avg (V \ P) u (mn D (I.erase i)) - (H - e * q)) =
        ind (A P) * avg (V \ P) u (mn D (I.erase i)) - ind (A P) * (H - e * q) := fun P => by ring
      simp only [e1]
      rw [avg_sub, avg_mul_right, ← hz]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hq.le) hz0.le
      linarith
    have h4 : 0 < avg V u (fun P => ind (A P) * (avg (V \ P) u (mn D (I.erase i)) - (H - e * q))) := by
      by_contra h5
      -- a positive function has a positive mean
      have h6 : ∀ P ∈ powersetCard u V, 0 ≤ ind (A P) * (avg (V \ P) u (mn D (I.erase i)) - (H - e * q)) := by
        intro P hP
        rw [mem_powersetCard] at hP
        by_cases h7 : A P
        · rw [ind_of h7, one_mul]; linarith [hn P hP.1 hP.2 h7]
        · rw [ind_not h7, zero_mul]
      have h8 := single_le_sum h6 (mem_powersetCard.mpr ⟨hP0, hc0⟩)
      have hA' := of_ind hA0
      rw [ind_of hA', one_mul] at h8
      have h9 := hn P0 hP0 hc0 hA'
      have h10 : 0 < ((V.card.choose u : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (hc0 ▸ card_le_card hP0)
      exact h5 (div_pos ((sub_pos.mpr h9).trans_le h8) h10)
    linarith
  obtain ⟨P, hP, hPc, hAP, h3⟩ := h2
  obtain ⟨a1, a2, a3⟩ := hA P hAP
  have : 0 ≤ e * q := by positivity
  exact h.reset r hi hP hPc a1 a2 (by nlinarith [sq_nonneg q]) (a3 _ h3)
end

/-! ### scalar estimates -/
theorem amgm {k k0 : ℝ} (h0 : 0 < k0) : k ≤ (k0 + k ^ 2 / k0) / 2 := by
  have : (k0 + k ^ 2 / k0) / 2 - k = (k - k0) ^ 2 / (2 * k0) := by field_simp; ring
  have : 0 ≤ (k - k0) ^ 2 / (2 * k0) := by positivity
  linarith

theorem numA1 {x z k : ℝ} (hx : 0.4 < x) (hx' : x ≤ 0.778) (hz : 0.975 - x ≤ z) (hz1 : z ≤ 1) (hk : k ^ 2 * z = 1 - z) :
    0.1882 ≤ x - 0.027 - 0.165 * k - 0.0243 / z ∧ k / 7.9 ≤ x - 0.027 - 0.165 * k - 0.0243 / z := by
  have hz0 : 0.197 ≤ z := by norm_num at *; linarith
  have hzp : 0 < z := by norm_num at *; linarith
  have e : k ^ 2 = 1 / z - 1 := by field_simp; linarith
  have e2 : 0.0243 / z = 0.0243 * (1 / z) := by ring
  have a1 := amgm (k := k) (k0 := 0.86) (by norm_num)
  have a2 := amgm (k := k) (k0 := 2) (by norm_num)
  have a3 := amgm (k := k) (k0 := 1.5) (by norm_num)
  rw [e] at a1 a2 a3
  rw [e2]
  have hw : 1 / z * z = 1 := by field_simp
  have hw0 : 0 < 1 / z := by positivity
  set w := 1 / z
  have hwz : ∀ c : ℝ, 0 < c → c ≤ z → w ≤ 1 / c := fun c h0 h => one_div_le_one_div_of_le h0 h
  rcases le_total z 0.575 with h1 | h1
  · constructor
    · rcases le_total z 0.21 with h2 | h2
      · have := hwz 0.197 (by norm_num) hz0
        norm_num at *; linarith
      · have q1 : 0.12024 * w ≤ 0.7847 - z := by
          have : 0 ≤ (z - 0.21) * (0.575 - z) := mul_nonneg (by linarith) (by linarith)
          have h3 : 0.12024 ≤ (0.7847 - z) * z := by norm_num at *; nlinarith
          have := mul_le_mul_of_nonneg_left h3 hw0.le
          have e3 : w * ((0.7847 - z) * z) = (0.7847 - z) * (w * z) := by ring
          rw [e3, hw] at this; linarith
        norm_num at *; linarith
    · have q1 : 0.1215 * w ≤ 0.8265 - z := by
        have : 0 ≤ (z - 0.197) * (0.575 - z) := mul_nonneg (by linarith) (by linarith)
        have h3 : 0.1215 ≤ (0.8265 - z) * z := by norm_num at *; nlinarith
        have := mul_le_mul_of_nonneg_left h3 hw0.le
        have e3 : w * ((0.8265 - z) * z) = (0.8265 - z) * (w * z) := by ring
        rw [e3, hw] at this; linarith
      norm_num at *; linarith
  · have := hwz 0.575 (by norm_num) h1
    constructor <;> norm_num at * <;> linarith

theorem numA2 {x z k : ℝ} (hx : 0.30 < x) (hx' : x ≤ 0.4) (hz : 0.85 - x ≤ z) (hz1 : z ≤ 1) (hk : k ^ 2 * z = 1 - z) :
    0.1 ≤ x - 0.027 - 0.165 * k := by
  have hz0 : 0.45 ≤ z := by norm_num at *; linarith
  have hzp : 0 < z := by norm_num at *; linarith
  have e : k ^ 2 = 1 / z - 1 := by field_simp; linarith
  have a1 := amgm (k := k) (k0 := 0.9) (by norm_num)
  rw [e] at a1
  have hw : 1 / z * z = 1 := by field_simp
  have hw0 : 0 < 1 / z := by positivity
  set w := 1 / z
  have hwz : ∀ c : ℝ, 0 < c → c ≤ z → w ≤ 1 / c := fun c h0 h => one_div_le_one_div_of_le h0 h
  rcases le_total z 0.55 with h1 | h1
  · have : 0 ≤ (z - 0.45) * (0.55 - z) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0.09167 ≤ (0.74 - z) * z := by norm_num at *; nlinarith
    have := mul_le_mul_of_nonneg_left h3 hw0.le
    have e3 : w * ((0.74 - z) * z) = (0.74 - z) * (w * z) := by ring
    rw [e3, hw] at this
    norm_num at *; linarith
  · have := hwz 0.55 (by norm_num) h1
    norm_num at *; linarith

theorem numA3 {x z k : ℝ} (hx : 0.145 < x) (hz : 0.68 ≤ z) (hk : k ^ 2 * z = 1 - z) :
    0 ≤ x - 0.027 - 0.165 * k := by
  have hzp : 0 < z := by norm_num at *; linarith
  have e : k ^ 2 = 1 / z - 1 := by field_simp; linarith
  have a1 := amgm (k := k) (k0 := 0.686) (by norm_num)
  rw [e] at a1
  have := one_div_le_one_div_of_le (by norm_num) hz
  set w := 1 / z
  norm_num at *; linarith

theorem exists_k {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : ∃ k, 0 ≤ k ∧ k ^ 2 * z = 1 - z := by
  refine ⟨Real.sqrt ((1 - z)/z), Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt (div_nonneg (by linarith) hz.le)]; field_simp

end Parts
