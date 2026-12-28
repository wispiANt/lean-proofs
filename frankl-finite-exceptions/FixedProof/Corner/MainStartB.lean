module

public import FixedProof.Corner.MainStart
public import FixedProof.Corner.DescBMain

@[expose] public section

/-! Lemma 15, put together: a maximal tuple gives a template whose descent is cheap. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-- the output of Lemmas 7 and 15 -/
structure Start (κ C₉ K₁ : ℝ) (A : ℕ) (P : Dat r) (D : Fin r → Finset (Finset ℕ)) (m : ℕ) (S : Fin r → Finset (Finset ℕ)) : Prop where
  mn : m ≤ P.n
  mw : |(m : ℝ) - P.w| ≤ K₁ * P.sg * P.w
  mJ : P.Jd + A ≤ m
  tm : Tm P.t m S
  size : ∀ i, ∀ I ∈ S i, (I.card : ℝ) ≤ P.x m + K₁ * P.sg * P.t
  hdd : ∀ i, dd (D i) (lift P.n P.d m (S i)) ≤ P.chi * (D i).card
  pos : ∀ i, 0 < (D i).card
  rx : ∀ i, |P.XX ⟨m, P.d, S⟩ i - P.x m| ≤ K₁ * P.sg * P.t
  rB : ∀ i, |P.XX ⟨m, P.d, S⟩ i - P.B m P.d| ≤ C₉ * P.h
  cost : P.cost κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ C₉ * P.h / P.w
  bad : P.bad κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ (P.w ^ 200)⁻¹

theorem start (r : ℕ) (hr : 3 ≤ r) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ ∃ C₉ K₁ : ℝ, 1 ≤ C₉ ∧ 1 ≤ K₁ ∧ ∀ A : ℕ,
    Ev r fun P => ∀ D : Fin r → Finset (Finset ℕ), Rows P.n P.t P.d D → ∏ i, (D i).card = Om r P.n P.t P.d →
      ∃ m S, Start κ C₉ K₁ A P D m S := by
  obtain ⟨κ, hκ, hκκ, hdes⟩ := descent r hκ₀
  obtain ⟨C, hC, henv⟩ := env r hr
  obtain ⟨K, hK0, hK1, hcut⟩ := cut r (2 * C + 2)
  have hC0 : 0 < C := by linarith
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 4 * r * (5 * K + 1) + 2 := ⟨_, rfl⟩
  have hKK : 5 * K + 2 ≤ K₁ := by
    have : 1 * (5 * K + 1) ≤ 4 * r * (5 * K + 1) := by gcongr; linarith
    linarith
  have hK₁0 : 0 < K₁ := by linarith
  obtain ⟨c, hc, hdes⟩ := hdes K₁ hK₁0
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 18 * r * r * (r + 1) * C + 1 := ⟨_, rfl⟩
  have hC₁1 : 1 ≤ C₁ := by have : 0 ≤ 18 * r * r * (r + 1) * C := by positivity
                           linarith
  obtain ⟨C₉, hC₉⟩ : ∃ C₉, C₉ = max (2 * C * (C₁ + 18 * r)) ((1 + C₁) / c) := ⟨_, rfl⟩
  have hC₉1 : 1 ≤ C₉ := by
    refine le_trans ?_ (hC₉ ▸ le_max_left _ _)
    calc (1:ℝ) = 1 * 1 := (one_mul _).symm
      _ ≤ 2 * C * (C₁ + 18 * r) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  refine ⟨κ, hκ, hκκ, C₉, K₁, hC₉1, by linarith, fun A => ?_⟩
  -- the smallness
  obtain ⟨M, hM⟩ : ∃ M, M = 1000 * r * C + 10 * C * K₁ ^ 2 + 2 * K₁ + 2 * (2 * C + r + 2) + (A + 1) := ⟨_, rfl⟩
  have s1 : 0 ≤ 1000 * r * C := by positivity
  have s2 : 0 ≤ 10 * C * K₁ ^ 2 := by positivity
  have s3 : 0 ≤ (A:ℝ) := by positivity
  have hM0 : 0 < M := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / M := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδM : M * δ = 1 := by rw [hδ]; field_simp
  have hle : ∀ q, q ≤ M → q * δ ≤ 1 := fun q hq => by rw [← hδM]; gcongr
  have hd1 := hle (1000 * r * C) (by linarith)
  have hd2 := hle (10 * C * K₁ ^ 2) (by linarith)
  have hd3 := hle (2 * K₁) (by linarith)
  have hd4 := hle (2 * (2 * C + r + 2)) (by linarith)
  have hd5 := hle (A + 1) (by linarith)
  refine (((henv δ hδ0 hd1).and hcut).and (hdes.and (ev_w r C₁))).imp fun P ⟨⟨E, hcut⟩, hdes, hwC⟩ D hD hO => ?_
  obtain ⟨m, hmn, m1, m2, S, hS, hsz, hdd, hpos⟩ := hcut D hD hO
  have N := E.N
  have w0 := N.w0
  have h0 := N.h0
  have s0 := N.sg0
  have t0 := P.t0
  have et0 := N.et0
  have sw : 0 < P.sg * P.w := mul_pos s0 w0
  have st : 0 < P.sg * P.t := mul_pos s0 t0
  have st1 : 1 ≤ P.sg * P.t := by
    have h1 := N.st; have := mul_le_mul_of_nonneg_right N.d1 st.le; linarith
  have mw' : |(m : ℝ) - P.w| ≤ K₁ * (P.sg * P.w) := by
    have h1 : 2 * K * (P.sg * P.w) ≤ K₁ * (P.sg * P.w) := by gcongr; linarith
    have h2 : 0 ≤ K * (P.sg * P.w) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw : P.Win m P.d := E.win_M' (M := K₁) (by linarith) hK₁0.le mw'
  have hmJ : P.Jd + A ≤ m := by
    have h1 := (abs_le.mp E.J_near).2
    have h2 : (2 * C + 2) * (P.sg * P.w) ≤ K * (P.sg * P.w) := by gcongr
    have h3 : (A:ℝ) ≤ P.sg * P.w := by
      have h4 := N.sw
      have h5 := mul_le_mul_of_nonneg_right hd5 sw.le
      have h6 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ A + 1 by positivity)
      linarith
    have : ((P.Jd + A : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨b1, b2, b3⟩ := E.env_B (M := K₁) (by linarith) hd2 (by linarith) (by omega) mw'
  -- the masses
  have small : ∀ q : ℝ, q ≤ K₁ → q * (P.sg * P.t) ≤ P.et * P.t / 2 := fun q hq => by
    have h1 : q * P.sg ≤ P.et / 2 := by
      calc q * P.sg ≤ K₁ * P.sg := by gcongr
        _ ≤ K₁ * (δ * P.et) := by gcongr; exact N.se
        _ = (K₁ * δ) * P.et := by ring
        _ ≤ (1 / 2) * P.et := by gcongr; linarith
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_right h1 t0.le
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = P.x m + 5 * K * (P.sg * P.t) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = P.x m + (5 * K + 1) * (P.sg * P.t) := ⟨_, rfl⟩
  have k5 : 0 ≤ 5 * K * (P.sg * P.t) := by positivity
  have hs5 := small (5 * K + 1) (by linarith)
  have ett := E.ett
  have hyR : P.Rk m y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hyR' : P.Rk m (y - 1) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hUR : P.Rk m U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hBR : P.Rk m (P.B m P.d) := by
    have := small 1 (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hBU : P.B m P.d ≤ U := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P.B m P.d - (4 * r * (U - P.B m P.d) + 1) := ⟨_, rfl⟩
  have hYx : P.x m - K₁ * (P.sg * P.t) ≤ Y := by
    have h1 : 4 * r * (U - P.B m P.d) ≤ 4 * r * ((5 * K + 1) * (P.sg * P.t)) := by gcongr; linarith
    have h2 : K₁ * (P.sg * P.t) = 4 * r * ((5 * K + 1) * (P.sg * P.t)) + 2 * (P.sg * P.t) := by rw [hK₁]; ring
    linarith
  have hYR : P.Rk m Y := by
    have h1 := small K₁ le_rfl
    have h2 : 0 ≤ 4 * r * (U - P.B m P.d) := by have := sub_nonneg.mpr hBU; positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcd : ∀ i, ∀ I ∈ S i, I.card ≤ P.d := fun i I hI => by
    have h1 := hsz i I hI
    have h2 := (E.x_le hw).1
    have h3 := (E.room hw).2.1
    have : (I.card : ℝ) ≤ P.d := by linarith
    exact_mod_cast this
  have hmass : ∀ i, P.mass m P.d (S i) = ((lift P.n P.d m (S i)).card : ℝ) := fun i => mass_card P hmn (hS.sub i) (hcd i)
  have hlow : ∀ i, (1 - P.chi) * (D i).card ≤ P.mass m P.d (S i) := fun i => by
    rw [hmass]
    have h1 := hdd i
    unfold dd at h1
    have h2 : (D i).card ≤ (D i \ lift P.n P.d m (S i)).card + (lift P.n P.d m (S i)).card := by
      have := card_le_card_sdiff_add_card (s := D i) (t := lift P.n P.d m (S i)); omega
    have h2 : ((D i).card : ℝ) ≤ (D i \ lift P.n P.d m (S i)).card + (lift P.n P.d m (S i)).card := by exact_mod_cast h2
    have h3 : (0:ℝ) ≤ (lift P.n P.d m (S i) \ D i).card := by positivity
    linarith
  have hN0 : ∀ i, 0 < P.mass m P.d (S i) := fun i => lt_of_lt_of_le (mul_pos (by linarith [N.chi1]) (Nat.cast_pos.mpr (hpos i))) (hlow i)
  have hNU : ∀ i, P.mass m P.d (S i) ≤ P.F m P.d U := fun i => by
    refine (E.mass_up hw hyR hyR' (hS.sub i) (fun I hI => by have := hsz i I hI; linarith)).2.trans ?_
    have h1 := (E.growth hw hyR hUR (by linarith)).1
    have h2 : 2 ≤ Real.exp (P.L / 2 * (U - y)) := by
      have h3 := Real.add_one_le_exp (P.L / 2 * (U - y))
      have h4 : 1 ≤ P.L / 2 * (U - y) := by
        have h5 : U - y = P.sg * P.t := by rw [hU, hy]; ring
        have h6 := N.L_ge
        have h7 : P.h * (P.sg * P.t) ≤ P.L / 2 * (P.sg * P.t) := by gcongr; linarith
        have h8 := N.hst
        have h9 : 0 < P.h * P.sg * P.t := by positivity
        have h10 := mul_le_mul_of_nonneg_right N.d1 h9.le
        rw [h5]; linarith
      linarith
    have h3 := E.Fpos hw hyR
    calc _ = P.F m P.d y * 2 := mul_comm _ _
      _ ≤ _ := by gcongr
      _ ≤ _ := h1
  have hprod := E.prod_low (by linarith) hO hlow hpos
  rw [← hC₁, ← b3] at hprod
  obtain ⟨r1, r2, r3⟩ := E.start_an hC₁1 hwC hw hBR hUR hYR hBU hY hN0 hNU hprod
  have hrx : ∀ i, |P.XX ⟨m, P.d, S⟩ i - P.x m| ≤ K₁ * P.sg * P.t := fun i => by
    obtain ⟨h1, h2⟩ := r1 i
    have h3 : (5 * K + 1) * (P.sg * P.t) ≤ K₁ * (P.sg * P.t) := by gcongr; linarith
    exact abs_le.mpr ⟨by change _ ≤ P.rad m P.d _ - _; linarith, by change P.rad m P.d _ - _ ≤ _; linarith⟩
  have hsize : ∀ i, ∀ I ∈ S i, (I.card : ℝ) ≤ P.x m + K₁ * P.sg * P.t := fun i I hI => by
    have h3 : 5 * K * (P.sg * P.t) ≤ K₁ * (P.sg * P.t) := by gcongr; linarith
    have := hsz i I hI
    linarith
  obtain ⟨d1, d2⟩ := hdes m S (by linarith) hS hsize hrx
  have hSS : P.SS ⟨m, P.d, S⟩ = ∑ i, P.rad m P.d (P.mass m P.d (S i)) - r * P.B m P.d := rfl
  rw [hSS] at d1
  have hcost := E.cost_nonneg κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩
  have hc0 := mul_nonneg hc.le hcost
  have w15 : (P.w ^ 15)⁻¹ ≤ P.h / P.w := by
    have h1 : (P.w ^ 15)⁻¹ ≤ (P.w ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [N.w100]) (by norm_num))
    refine h1.trans ?_
    have h2 := N.inv_w'
    have h3 : δ * P.h ≤ P.h := mul_le_of_le_one_left h0.le (by linarith [N.d1])
    calc (P.w ^ 2)⁻¹ = 1 / P.w * (1 / P.w) := by field_simp
      _ ≤ P.h * (1 / P.w) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨m, S, hmn, by linarith, hmJ, hS, hsize, hdd, hpos, hrx, fun i => ?_, ?_, d2⟩
  · refine (r3 _ (by positivity) w15 (by linarith) i).trans ?_
    gcongr
    rw [hC₉]; exact le_max_left _ _
  · have h1 : c * P.cost κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ (1 + C₁) * (P.h / P.w) := by
      have : C₁ * P.h / P.w = C₁ * (P.h / P.w) := by ring
      linarith
    have h2 : P.cost κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ (1 + C₁) / c * (P.h / P.w) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    refine h2.trans ?_
    rw [mul_div_assoc]
    gcongr
    rw [hC₉]; exact le_max_right _ _

end Corner
