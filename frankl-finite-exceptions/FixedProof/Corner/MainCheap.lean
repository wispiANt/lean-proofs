module

public import FixedProof.Corner.MainWay
public import FixedProof.Corner.MainStartB

@[expose] public section

/-! Lemma 16: a cheap active node near the turn. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-- the output of Lemma 16 -/
structure Cheap (κ C₁₀ θ : ℝ) (a₀ : ℕ) (P : Dat r) (D : Fin r → Finset (Finset ℕ)) (y : Nd r) : Prop where
  D1 : y.D ≤ P.d + P.h
  p : 1 / 2 ≤ P.pp y
  cost : ∃ k, a₀ ≤ k ∧ P.cost κ k y + P.w ^ 100 * P.bad κ k y ≤ C₁₀ * P.h / P.w
  X : ∀ i, |P.XX y i - P.x y.m| ≤ θ
  hdd : ∀ i, dd (D i) (lift P.n P.d y.m (y.S i)) ≤ θ * P.h * (D i).card
  pos : ∀ i, 0 < (D i).card

theorem Env.win_pp {δ C : ℝ} {P : Dat r} (E : Env δ C P) {x : Nd r} (hx : P.Ok x) (hm : 2 ≤ x.m) : P.Win (x.m - 1 - 1) P.d := by
  refine E.win_d ?_
  have h1 := hx.wm
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  have := E.etw
  rw [Nat.sub_sub, Nat.cast_sub hm]
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pow_le_two {q : ℝ} (hq : 0 ≤ q) {j : ℕ} (h : j * q ≤ 1 / 2) : (1 + q) ^ j ≤ 2 := by
  have h1 : (1 + q) ^ j ≤ Real.exp q ^ j := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) j
  rw [← Real.exp_nat_mul] at h1
  have h2 : Real.exp (j * q) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h
  have h3 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have h4 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
  have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (1 / 2 : ℝ)).le
  linarith

/-- the numbers in the choice of `δ` -/
theorem deltas (l : List ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q ∈ l, q * δ ≤ 1 := by
  induction l with
  | nil => exact ⟨1, one_pos, le_rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨δ, h0, h1, h2⟩ := ih
    refine ⟨min δ (1 / (|a| + 1)), lt_min h0 (by positivity), (min_le_left _ _).trans h1, fun q hq => ?_⟩
    have hm : 0 < min δ (1 / (|a| + 1)) := lt_min h0 (by positivity)
    rcases List.mem_cons.mp hq with rfl | h
    · calc q * min δ (1 / (|q| + 1)) ≤ (|q| + 1) * (1 / (|q| + 1)) := by
            refine mul_le_mul (by linarith [le_abs_self q]) (min_le_right _ _) hm.le (by positivity)
        _ = 1 := by field_simp
    · rcases le_total 0 q with h3 | h3
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) h3).trans (h2 q h)
      · exact (mul_nonpos_of_nonpos_of_nonneg h3 hm.le).trans zero_le_one

set_option maxHeartbeats 1600000 in
theorem cheap (r : ℕ) (hr : 3 ≤ r) : ∃ κ C₁₀ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ 1 ≤ C₁₀ ∧ ∀ θ : ℝ, 0 < θ → ∀ a₀ : ℕ, Ev r fun P =>
    ∀ D : Fin r → Finset (Finset ℕ), Rows P.n P.t P.d D → ∏ i, (D i).card = Om r P.n P.t P.d →
      ∃ y, Cheap κ C₁₀ θ a₀ P D y := by
  obtain ⟨C, hC, henv⟩ := env r hr
  obtain ⟨κb, Cb, hκb, hCb, hbr⟩ := br r
  obtain ⟨κ, hκ, hκκ, C₉, K₁, hC₉, hK₁, hstart⟩ := start r hr (κ₀ := min κb (1 / 2)) (lt_min hκb (by norm_num))
  have hκ2 : κ ≤ 1 / 2 := hκκ.trans (min_le_right _ _)
  have hC0 : 0 < C := by linarith
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  refine ⟨κ, 2 * C₉, hκ, hκ2, by linarith, fun θ hθ a₀ => ?_⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℕ, C ^ 2 ≤ A₂ := ⟨_, Nat.le_ceil _⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℕ, C * (4 * C₉ + C) + 1 ≤ A₁ := ⟨_, Nat.le_ceil _⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = min 1 (θ / (4000 * r * r)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβd ▸ lt_min one_pos (by positivity)
  have hβ1 : β ≤ 1 := hβd ▸ min_le_left _ _
  have hβθ : 4000 * r * r * β ≤ θ := by
    have : β ≤ θ / (4000 * r * r) := hβd ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨A, hA, hA2⟩ : ∃ A : ℕ, 4 * C * C₉ / β ≤ A ∧ 2 ≤ A :=
    ⟨⌈4 * C * C₉ / β⌉₊ + 2, by push_cast; linarith [Nat.le_ceil (4 * C * C₉ / β)], by omega⟩
  have hA0 : (0:ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  obtain ⟨M, hM⟩ : ∃ M, M = K₁ + 2 * C + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * C₉ + 4 * M * C * (A₁ + 1) + 10 * C * M + C * (A + A₂) ^ 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ0, -, hδ⟩ := deltas [1000 * r * C, 2 * C * Cb, 2 * C + 1, A₁ + A₂ + A + a₀ + 5, 2 * M, 8 * C₉ / β, 4 * C * M,
    8 * (C * (M + 1) ^ 2), 2 * Q / θ, 26 * M / θ, θ]
  have hd1 := hδ (1000 * r * C) (by simp)
  have hd2 := hδ (2 * C * Cb) (by simp)
  have hd3 := hδ (2 * C + 1) (by simp)
  have hd4 := hδ (A₁ + A₂ + A + a₀ + 5) (by simp)
  have hd5 := hδ (2 * M) (by simp)
  have hd6 := hδ (8 * C₉ / β) (by simp)
  have hd7 := hδ (4 * C * M) (by simp)
  have hd8 := hδ (8 * (C * (M + 1) ^ 2)) (by simp)
  have hd9 := hδ (2 * Q / θ) (by simp)
  have hd10 := hδ (26 * M / θ) (by simp)
  have hd11 := hδ θ (by simp)
  clear hδ
  refine (((henv δ hδ0 hd1).and (hstart A)).and (hbr κ hκ.le (hκκ.trans (min_le_left _ _)) (by linarith))).imp
    fun P ⟨⟨E, hst⟩, hb⟩ D hD hO => ?_
  obtain ⟨m, S, hS⟩ := hst D hD hO
  have N := E.N
  have w0 := N.w0; have h0 := N.h0; have s0 := N.sg0; have t0 := P.t0; have et0 := N.et0
  have sw : 0 < P.sg * P.w := mul_pos s0 w0
  have hw1 : 1 ≤ P.w := by linarith [N.w100]
  have hδ1 := N.d1
  have hsδ : P.sg ≤ δ := by
    have h1 := N.se
    have : δ * P.et ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith [N.et1, N.d1]) N.d0.le
    linarith
  have h1δ : 1 / P.w ≤ δ := by rw [div_le_iff₀ w0]; exact N.w1
  have hh1 : P.h ≤ 1 := by linarith [N.hle]
  -- integers below `σ w`
  have big : (A₁:ℝ) + A₂ + A + a₀ + 5 ≤ P.sg * P.w := by
    have h4 := N.sw
    have h5 := mul_le_mul_of_nonneg_right hd4 sw.le
    have h6 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ A₁ + A₂ + A + a₀ + 5 by positivity)
    linarith
  have a0 : (0:ℝ) ≤ A₁ := Nat.cast_nonneg _
  have a2 : (0:ℝ) ≤ A₂ := Nat.cast_nonneg _
  have a3 : (0:ℝ) ≤ a₀ := Nat.cast_nonneg _
  obtain ⟨j1, j2⟩ := abs_le.mp E.J_near
  obtain ⟨m1, m2⟩ := abs_le.mp hS.mw
  have hJbig : (A₁:ℝ) + 5 ≤ P.Jd := by
    have : (2 * C + 1) * P.sg ≤ (2 * C + 1) * δ := by gcongr
    have := mul_le_mul_of_nonneg_right (this.trans hd3) w0.le
    linarith
  have hJbig' : A₁ + 5 ≤ P.Jd := by exact_mod_cast hJbig
  -- the path
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊P.ep * P.w⌋₊ := ⟨_, rfl⟩
  have hkw : P.ep * P.w - 1 < k := by rw [hk]; linarith [Nat.lt_floor_add_one (P.ep * P.w)]
  have hMs : 2 * (M * (P.sg * P.w)) ≤ P.ep * P.w := by
    have h1 : 2 * M * P.sg ≤ 2 * M * (δ * P.ep) := by gcongr; exact N.see
    have h2 : 2 * M * (δ * P.ep) = (2 * M * δ) * P.ep := by ring
    have h3 := mul_le_mul_of_nonneg_right hd5 N.ep0.le
    have := mul_le_mul_of_nonneg_right (show 2 * M * P.sg ≤ P.ep by linarith) w0.le
    linarith
  have hMw : P.sg * P.w ≤ M * (P.sg * P.w) := le_mul_of_one_le_left sw.le hM1
  have hMe : M * (P.sg * P.w) = K₁ * P.sg * P.w + 2 * C * (P.sg * P.w) + P.sg * P.w := by rw [hM]; ring
  have hE0 := hS.cost
  have hbad := hS.bad
  rw [← hk] at hE0 hbad
  have w100 : P.w ^ 100 * (P.w ^ 200)⁻¹ ≤ P.h / P.w := by
    have e : P.w ^ 100 * (P.w ^ 200)⁻¹ = (P.w ^ 100)⁻¹ := by field_simp
    rw [e]
    have h1 : (P.w ^ 100)⁻¹ ≤ (P.w ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hw1 (by norm_num))
    refine h1.trans ?_
    have h2 := N.inv_w'
    have h3 : δ * P.h ≤ P.h := mul_le_of_le_one_left h0.le (by linarith [N.d1])
    calc (P.w ^ 2)⁻¹ = 1 / P.w * (1 / P.w) := by field_simp
      _ ≤ P.h * (1 / P.w) := by gcongr; linarith
      _ = _ := by ring
  have hV : 0 < P.w ^ 100 := by positivity
  obtain ⟨Ē, hĒ⟩ : ∃ Ē, Ē = 2 * C₉ * P.h / P.w := ⟨_, rfl⟩
  have hhw : 0 ≤ P.h / P.w := by positivity
  have hstart : P.cost κ k ⟨m, P.d, S⟩ + P.w ^ 100 * P.bad κ k ⟨m, P.d, S⟩ ≤ Ē := by
    have h1 := mul_le_mul_of_nonneg_left hbad hV.le
    have h2 : 1 * (P.h / P.w) ≤ C₉ * (P.h / P.w) := by gcongr
    have h3 : Ē = C₉ * P.h / P.w + C₉ * (P.h / P.w) := by rw [hĒ]; ring
    rw [h3]; linarith
  have hĒ1 : Ē < P.w ^ 100 := by
    have h1 : 2 * C₉ * P.h ≤ 1 := by
      have h2 : 2 * C₉ * P.h ≤ 2 * C₉ * δ := by gcongr; exact N.hle
      have h3 : 2 * C₉ * δ ≤ 8 * C₉ / β * δ := by
        gcongr
        rw [le_div_iff₀ hβ0]
        calc 2 * C₉ * β ≤ 2 * C₉ * 1 := by gcongr
          _ ≤ _ := by linarith
      linarith
    have h2 : Ē ≤ 1 / 100 := by
      rw [hĒ, div_le_iff₀ w0]; linarith [N.w100]
    linarith [one_le_pow₀ hw1 (n := 100)]
  obtain ⟨y, y0, y1, y2⟩ := E.path hV k ⟨m, P.d, S⟩ (by linarith)
  have Y : Way P κ k m Ē (P.w ^ 100) y := ⟨hκ.le, hκ2, hV.le, by rw [y0], by rw [y0], fun j hj => (y1 j hj).1,
    fun j hj => (y1 j hj).2.trans hstart, y2⟩
  -- the active node
  have hβ : (C * P.w / (P.h * A) + 2 / P.h) * Ē ≤ β := by
    have e : (C * P.w / (P.h * A) + 2 / P.h) * Ē = 2 * C * C₉ / A + 4 * C₉ * (1 / P.w) := by rw [hĒ]; field_simp; ring
    rw [e]
    have h1 : 2 * C * C₉ / A ≤ β / 2 := by
      rw [div_le_iff₀ hβ0] at hA
      rw [div_le_iff₀ hA0]; linarith
    have h2 : 4 * C₉ * (1 / P.w) ≤ β / 2 := by
      have h3 : 4 * C₉ * (1 / P.w) ≤ 4 * C₉ * δ := by gcongr
      have h4 : 8 * C₉ / β * δ = 8 * C₉ * δ / β := by ring
      rw [h4, div_le_one hβ0] at hd6
      linarith
    linarith
  have hA₁' : 2 * Ē < (A₁ / C - C) * (P.h / P.w) := by
    have h1 : 4 * C₉ < A₁ / C - C := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hC0]; linarith
    have h2 : 2 * Ē = 4 * C₉ * (P.h / P.w) := by rw [hĒ]; ring
    rw [h2]
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  have hmJ := hS.mJ
  have hmk : (m:ℝ) + A₁ + a₀ + 2 ≤ P.Jd + k := by linarith
  have hmk' : m + A₁ + a₀ + 2 ≤ P.Jd + k := by exact_mod_cast hmk
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := Y.active E hA2 hβ1 hβ hd3 hA₁' (by linarith) (by omega) hmJ (by omega)
  have hjk : j ≤ k := by omega
  have hps := Y.ps_le E hA2 hβ1 hβ hjk hj4
  have hDi : ∀ i < j, (y i).D ≤ P.d + P.h := fun i hi => (Y.ps_le E hA2 hβ1 hβ (j := i) (by omega) fun i' hi' => hj4 i' (by omega)).2
  have hx := Y.ok j hjk
  have hwj := (Y.width hjk).1
  have hjw : (j:ℝ) ≤ M * (P.sg * P.w) := by
    have : (j:ℝ) + P.Jd ≤ m + A₁ := by exact_mod_cast hj2
    linarith
  have ps0 := Y.ps_nonneg E j hjk
  have hχ0 := N.chi0
  have hχw : P.w * P.chi ≤ 1 / P.w := by
    have h1 := N.chi_le 2 (by norm_num)
    calc P.w * P.chi ≤ P.w * (P.w ^ 2)⁻¹ := by gcongr
      _ = 1 / P.w := by field_simp
  have hjχ : (j:ℝ) * P.chi ≤ M * (1 / P.w) := by
    have h1 : P.sg * P.w ≤ 1 * P.w := by gcongr; linarith
    calc (j:ℝ) * P.chi ≤ M * (1 * P.w) * P.chi := by gcongr; exact hjw.trans (by gcongr)
      _ = M * (P.w * P.chi) := by ring
      _ ≤ _ := by gcongr
  refine ⟨y j, hps.2, hj3, ⟨k - j, by omega, ?_⟩, fun l => ?_, fun l => ?_, hS.pos⟩
  · have h1 := Y.sum j hjk
    have h2 : 0 ≤ ∑ i ∈ range j, P.gam (y i) := sum_nonneg fun i hi => (E.gam_ge (Y.ok i (by have := mem_range.mp hi; omega))).2.2.2
    rw [← hĒ]; linarith
  · -- radii
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (A₁ + 1) * (C * P.h / P.w) := ⟨_, rfl⟩
    have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
    have hWd : ∀ i < j, P.Win (m - i - 1) P.d := fun i hi => by
      have h1 := E.win_pred (Y.ok i (by omega))
      rw [(Y.width (j := i) (by omega)).1] at h1
      exact E.win_d h1.1
    have hWd' : ∀ i ≤ j, P.Win (m - i - 1 - 1) P.d := fun i hi => by
      have h1 := (Y.width (j := i) (by omega)).1
      have h2 := E.win_pp (Y.ok i (by omega)) (by omega)
      rwa [h1] at h2
    have hg : ∀ i < j, max 0 (P.g (m - i - 1) P.d) ≤ τ := fun i hi => by
      refine max_le hτ0 ?_
      by_cases hJ : m - i - 1 + 1 ≤ P.Jd
      · obtain ⟨a, ha⟩ : ∃ a, a = P.Jd - 1 - (m - i - 1) := ⟨_, rfl⟩
        have haA : a ≤ A₁ := by omega
        have haA' : (a:ℝ) ≤ A₁ := by exact_mod_cast haA
        have h1 := (E.g_tel hd3 a (by linarith) (by omega)).2
        have e : P.Jd - 1 - a = m - i - 1 := by omega
        rw [e] at h1
        refine h1.trans ?_
        rw [hτ]; gcongr
      · have h1 : ¬ 0 ≤ P.g (m - i - 1) P.d := fun h => hJ ((E.Jfact (hWd i hi)).1.mp h)
        push Not at h1; linarith
    have hBb : ∀ i < j, 3 ≤ m - i ∧ P.Rk (m - i - 1) (P.B (m - i - 1) (y i).D) := fun i hi => by
      refine ⟨by omega, ?_⟩
      have hxi := Y.ok i (by omega)
      obtain ⟨b1, b2, -⟩ := E.B_D hd3 hA₂ (by linarith) hxi.D0 (hDi i hi) (s := m - i - 1) (by omega) (hWd' i hi.le)
      have h1 : max 0 (((m - i - 1 : ℕ):ℝ) - P.Jd) + A₂ ≤ (M + 1) * (P.sg * P.w) := by
        have h2 : ((m - i - 1 : ℕ):ℝ) ≤ m := by exact_mod_cast (by omega : m - i - 1 ≤ m)
        have h3 : max 0 (((m - i - 1 : ℕ):ℝ) - P.Jd) ≤ M * (P.sg * P.w) := max_le (by positivity) (by linarith)
        linarith
      have h1' : 0 ≤ max 0 (((m - i - 1 : ℕ):ℝ) - P.Jd) + A₂ := add_nonneg (le_max_left _ _) a2
      have h2 : C * P.h * (max 0 (((m - i - 1 : ℕ):ℝ) - P.Jd) + A₂) ^ 2 / P.w ≤ C * P.h * ((M + 1) * (P.sg * P.w)) ^ 2 / P.w := by gcongr
      have h3 : C * P.h * ((M + 1) * (P.sg * P.w)) ^ 2 / P.w = C * (M + 1) ^ 2 * P.sg * P.sg * (P.w * P.h) := by field_simp
      have h4 : P.w * P.h ≤ 1.1 * P.t := by
        have h5 := N.t2
        have h6 : P.t / (r:ℝ) ≤ P.t := div_le_self t0.le (by linarith)
        have := mul_le_mul_of_nonneg_right N.d1 (mul_pos w0 h0).le
        linarith
      have h5 : C * (M + 1) ^ 2 * P.sg ≤ 1 / 8 := by
        have : C * (M + 1) ^ 2 * P.sg ≤ C * (M + 1) ^ 2 * δ := by gcongr
        linarith
      have h6 : C * (M + 1) ^ 2 * P.sg * P.sg * (P.w * P.h) ≤ 1 / 8 * P.et * (1.1 * P.t) := by
        gcongr
        exact N.se.trans (mul_le_of_le_one_left et0.le (by linarith))
      have h7 : 0 < P.et * P.t := mul_pos et0 t0
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrad := Y.radii E hb hd2 (by linarith) (e₀ := C₉ * P.h) (by rw [y0]; exact hS.rB) hjk hDi hg hBb l
    have hpow : (1 + 2 * C / P.w) ^ j ≤ 2 := by
      refine pow_le_two (by positivity) ?_
      calc (j:ℝ) * (2 * C / P.w) ≤ M * (P.sg * P.w) * (2 * C / P.w) := by gcongr
        _ = 2 * C * M * P.sg := by field_simp
        _ ≤ 2 * C * M * δ := by gcongr
        _ ≤ _ := by linarith
    -- the envelope at the end
    have hB2 : |P.B (y j).m (y j).D - P.x (y j).m| ≤ C * (A + A₂) ^ 2 * δ := by
      have h1 := hWd' j le_rfl
      have hjk1 := (Y.width hjk).2
      obtain ⟨b1, b2, -⟩ := E.B_D hd3 hA₂ (by linarith) hx.D0 hps.2 (s := (y j).m) hx.m1 (by
        have h1 := E.win_pred hx
        exact E.win_d h1.1)
      rw [abs_of_nonneg b1]
      refine b2.trans ?_
      have h2 : max 0 (((y j).m:ℝ) - P.Jd) ≤ A := max_le hA0.le (by
        have : (y j).m ≤ P.Jd + A := by omega
        have : ((y j).m:ℝ) ≤ P.Jd + A := by exact_mod_cast this
        linarith)
      have h3 : 0 ≤ max 0 (((y j).m:ℝ) - P.Jd) := le_max_left _ _
      calc C * P.h * (max 0 (((y j).m:ℝ) - P.Jd) + A₂) ^ 2 / P.w ≤ C * 1 * (A + A₂) ^ 2 / P.w := by gcongr
        _ = C * (A + A₂) ^ 2 * (1 / P.w) := by ring
        _ ≤ _ := by gcongr
    have hsum : C₉ * P.h + 5 * r * P.ps y j + j * (2 * τ + 5 * (C * P.chi)) ≤
        C₉ * δ + 5 * r * β + (2 * M * C * (A₁ + 1) * δ + 5 * C * M * δ) := by
      have h1 : C₉ * P.h ≤ C₉ * δ := by gcongr; exact N.hle
      have h2 : 5 * r * P.ps y j ≤ 5 * r * β := by gcongr; exact hps.1
      have h3 : (j:ℝ) * (2 * τ) ≤ 2 * M * C * (A₁ + 1) * δ := by
        calc (j:ℝ) * (2 * τ) ≤ M * (P.sg * P.w) * (2 * τ) := by gcongr
          _ = 2 * M * C * (A₁ + 1) * (P.h * P.sg) := by rw [hτ]; field_simp
          _ ≤ 2 * M * C * (A₁ + 1) * (1 * δ) := by gcongr
          _ = _ := by ring
      have h4 : (j:ℝ) * (5 * (C * P.chi)) ≤ 5 * C * M * δ := by
        calc (j:ℝ) * (5 * (C * P.chi)) = 5 * C * (j * P.chi) := by ring
          _ ≤ 5 * C * (M * δ) := mul_le_mul_of_nonneg_left (hjχ.trans (by gcongr)) (by positivity)
          _ = _ := by ring
      linarith
    have hsum0 : 0 ≤ C₉ * P.h + 5 * r * P.ps y j + j * (2 * τ + 5 * (C * P.chi)) := by positivity
    have hfin := hrad.trans (mul_le_mul hpow hsum hsum0 (by norm_num))
    have h1 := abs_sub_le (P.XX (y j) l) (P.B (y j).m (y j).D) (P.x (y j).m)
    have h2 : Q * δ ≤ θ / 2 := by
      have h3 : 2 * Q / θ * δ = 2 * (Q * δ) / θ := by ring
      rw [h3, div_le_one hθ] at hd9; linarith
    have h3 : 10 * r * β ≤ θ / 2 := by
      have : 10 * r * β ≤ 2000 * r * (r * β) := by
        have h4 : r * β * 1 ≤ r * β * r := by gcongr; linarith
        have h5 : 0 ≤ r * β := by positivity
        linarith
      linarith
    rw [hQ] at h2
    linarith
  · -- lifts
    have hlt : P.chi + 432 * r * r * P.h * P.ps y j + 12 * P.chi * j ≤ θ * P.h := by
      have h1 : 432 * r * r * P.h * P.ps y j ≤ 432 * r * r * P.h * β := by gcongr; exact hps.1
      have h2 := mul_le_mul_of_nonneg_right hβθ h0.le
      have h3 : 1 / P.w ≤ δ * P.h := N.inv_w'
      have h4 : P.chi ≤ 1 / P.w := by
        have : 1 * P.chi ≤ P.w * P.chi := by gcongr
        linarith
      have h5 : 13 * M * (1 / P.w) ≤ θ * P.h / 2 := by
        have h6 : 26 * M / θ * δ = 26 * M * δ / θ := by ring
        rw [h6, div_le_one hθ] at hd10
        have := mul_le_mul_of_nonneg_right hd10 h0.le
        have : 13 * M * (1 / P.w) ≤ 13 * M * (δ * P.h) := by gcongr
        linarith
      have h7 : 1 * (1 / P.w) ≤ M * (1 / P.w) := by gcongr
      have h8 : 0 < θ * P.h := by positivity
      linarith
    have hle1 : θ * P.h ≤ 1 := by
      have : θ * P.h ≤ θ * δ := by gcongr; exact N.hle
      linarith
    have h1 := Y.lifts E l hjk (by rw [y0]; exact hS.hdd l) hDi (hlt.trans hle1)
    exact h1.trans (mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg _))

end Corner
