module

public import FixedProof.Locate.Pack
public import FixedProof.Locate.Loc3

@[expose] public section

/-! # Theorem 56: the tilt bound in the regime of `Pack`, with the layer defect retained. -/

open Finset LastTools
open scoped BigOperators

namespace Locate

set_option maxHeartbeats 2000000 in
theorem tilt_apply_gen {r : ℕ} (hr : 3 ≤ r) {Cs A : ℝ} (Cs1 : 1 ≤ Cs) (A0 : 0 ≤ A) :
    ∃ Cb εb Cerr c₀ : ℝ, 0 ≤ Cb ∧ 0 < εb ∧ 0 ≤ Cerr ∧ 0 < c₀ ∧ ∀ (x : Last.Data r) (s : ℕ) (F₁ : Finset (Finset (Fin x.n))) (c₁ : Fin x.n → ℝ) (τ₁ l : ℝ),
      8 * (r : ℝ) + 8 ≤ x.t → (x.t : ℝ) ^ 64 ≤ x.w → (Cs + A + 2) * (x.t * (1 / √x.w)) ≤ εb / 4 →
      x.t - r ≤ s → s ≤ x.t → Last.Shifted F₁ → Last.Feasible r s F₁ →
      0 ≤ l → l ≤ 3 * (x.t * (1 / √x.w)) →
      (∑ y, mpart x.n x.u l (dir x.d (Last.ind F₁)) y) ≤ (s - 1 : ℕ) →
      Dir c₁ (Cs * (1 / √x.w)) → ∑ y, (c₁ y - dir x.d (Last.ind F₁) y) ^ 2 ≤ Cs * (1 / √x.w) →
      Dir (dir x.d (Last.ind F₁)) τ₁ → τ₁ ≤ Cs * (x.t * (1 / √x.w)) →
      (E x.d fun X => |Last.ind F₁ X - half c₁ X|) ≤ εb →
      (E x.d fun X => |Last.ind F₁ X - half (dir x.d (Last.ind F₁)) X|) ≤ εb →
      1 / 2 - A * (x.t * (1 / √x.w)) ≤ E x.d (Last.ind F₁) →
      E x.d (Last.ind F₁) + c₀ * E x.d (famD F₁ c₁) ≤ 1 / 2 - phi 0 / (r * LastClose.sig x) * l +
        Cb * (Cerr * (1 / √x.w)) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set p₀ : ℝ := 1 / r with hp₀
  have hp : 0 < p₀ := by positivity
  have ph := phi_zero_bounds
  obtain ⟨Cb, εb', c₀, Cb1, εb0, hc₀, HT⟩ := best_tilt_gen hr hp
  set Kb : ℝ := 6 + 3 * Cs with hKb
  have K0 : 0 ≤ Kb := by positivity
  set Cerr : ℝ := 2 * Cs + 2 + 384 * Kb ^ 2 + Kb ^ 2 + pw Kb + pw (2 * Cs + 1 + A) + (2 * Cs + 1 + A) ^ 2 + 3 * (Cs + 1) +
    3 * √(pw (Cs + 1 + A)) with hCerr
  have Cerr0 : 0 ≤ Cerr := by
    have := pw_nonneg K0; have := pw_nonneg (by positivity : (0 : ℝ) ≤ 2 * Cs + 1 + A); positivity
  set εb : ℝ := min εb' (1 / (768 * r * Kb ^ 2)) with hεb
  have εpos : 0 < εb := by positivity
  refine ⟨Cb, εb, Cerr, c₀, by linarith, εpos, Cerr0, hc₀, fun x s F₁ c₁ τ₁ l₁ t8 h64 zε hs₁ hs₂ s1 f1 l0 l2 hfit Dc1 cd1 Dd1 τ1le Ec1 Ed1 lowF' => ?_⟩
  have eb : εb ≤ εb' := min_le_left _ _
  have eK : εb ≤ 1 / (768 * r * Kb ^ 2) := min_le_right _ _
  set ε := εb with hε
  obtain ⟨hn0, hd0, hdn, hn, hw0, w1, hw8, hwr, hw3, hθ2, θ0, θz, z1, R32, Rz2, Rpz, Rlog, Rz, R, hq, nθ, tw, tθz, pg, pl, a1⟩ :=
    regime_pack hr x t8 h64
  set θ : ℝ := 1 / √x.w with hθ
  set z : ℝ := x.t * θ with hz
  have z0 : 0 ≤ z := θ0.le.trans θz
  have ht1 : (1 : ℝ) ≤ x.t := by linarith
  have tp : (0 : ℝ) < x.t := by linarith
  have zε' : (Cs + A + 2) * z ≤ ε / 4 := zε
  have hwn := LastClose.data_w_le_half_n x
  have sb := sig_bounds hr x hw8
  have Az : A * z ≤ ε / 4 := by
    have : A * z ≤ (Cs + A + 2) * z := mul_le_mul_of_nonneg_right (by linarith) z0
    linarith
  have zle : z ≤ ε / 4 := by
    have : z ≤ (Cs + A + 2) * z := le_mul_of_one_le_left z0 (by linarith)
    linarith
  have N := R.num (s := s) hs₂
  have t8n : 8 * r + 8 ≤ x.t := by exact_mod_cast t8
  have hhR : ((s - 1 : ℕ) : ℝ) ≤ x.t := by exact_mod_cast (Nat.sub_le s 1 |>.trans hs₂)
  have gR : (((x.u + (s - 1) : ℕ) : ℝ) - ((s - 1 : ℕ) : ℝ)) = x.u := by push_cast; ring
  have gn : ((x.u + (s - 1) : ℕ) : ℝ) / x.n ≤ z ^ 2 := by
    refine le_trans ?_ (tw.trans_le tθz)
    apply div_le_div_of_nonneg_right _ hn.le
    push_cast; linarith
  have hn' : ((s - 1 : ℕ) : ℝ) ≤ x.t := hhR
  have hgn : ((s - 1 : ℕ) : ℝ) * ((x.u + (s - 1) : ℕ) : ℝ) / x.n ≤ z ^ 2 := by
    have g0 : (0 : ℝ) ≤ ((x.u + (s - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have : ((s - 1 : ℕ) : ℝ) * ((x.u + (s - 1) : ℕ) : ℝ) / x.n ≤ x.t * (((x.u + (s - 1) : ℕ) : ℝ) / x.n) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hn' (by positivity)
    have h2 : (x.t : ℝ) * (((x.u + (s - 1) : ℕ) : ℝ) / x.n) ≤ x.t * (x.t * θ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [← tw]; apply div_le_div_of_nonneg_right _ hn.le; push_cast; linarith
    have : (x.t : ℝ) * (x.t * θ ^ 2) = z ^ 2 := by rw [hz]; ring
    linarith
  -- `b = K z`, `Λ = log w`, `β = 384 (1+Λ)² b²`
  have zpos : 0 < z := by rw [hz]; positivity
  set Λ := Real.log x.w with hΛ
  have Λ0 : 0 ≤ Λ := Real.log_nonneg w1
  set b := Kb * z with hb
  set β := 384 * (1 + Λ) ^ 2 * b ^ 2 with hβ
  have K4 : 4 ≤ Kb := by rw [hKb]; linarith
  have Kθ : 384 * Kb ^ 2 * θ ≤ 1 / (8 * r) := by
    have h1 : θ ≤ ε / 4 := by
      have : z ≤ (Cs + A + 2) * z := le_mul_of_one_le_left z0 (by linarith)
      linarith
    have h2 : 384 * Kb ^ 2 * θ ≤ 384 * Kb ^ 2 * (1 / (768 * r * Kb ^ 2) / 4) :=
      mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
    have : 384 * Kb ^ 2 * (1 / (768 * r * Kb ^ 2) / 4) = 1 / (8 * r) := by
      have : 0 < Kb := by linarith
      field_simp; ring
    linarith
  have βle : β ≤ 384 * Kb ^ 2 * θ := by
    have : β = 384 * Kb ^ 2 * ((1 + Λ) ^ 2 * z ^ 2) := by rw [hβ, hb]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left Rlog (by positivity)
  have b2 : 384 * b ^ 2 ≤ 384 * Kb ^ 2 * θ := by
    rw [hb, mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left Rz2 (by positivity)
  have r8 : 1 / (8 * (r : ℝ)) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have βb : 384 * b ^ 2 ≤ β := by
    have h1 : 1 ≤ (1 + Λ) ^ 2 := one_le_pow₀ (by linarith)
    have : 1 * (384 * b ^ 2) ≤ (1 + Λ) ^ 2 * (384 * b ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have e : β = (1 + Λ) ^ 2 * (384 * b ^ 2) := by rw [hβ]; ring
    linarith
  have nz : 1 ≤ (x.n : ℝ) * z ^ 2 := by
    have : (x.n : ℝ) * θ ^ 2 ≤ x.n * z ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hn.le; exact pow_le_pow_left₀ θ0.le θz 2
    linarith
  have hb1 : 1 ≤ b ^ 2 * x.n := by
    have : z ^ 2 ≤ b ^ 2 := by
      have e : b ^ 2 = Kb ^ 2 * z ^ 2 := by rw [hb]; ring
      have : (1 : ℝ) ≤ Kb ^ 2 := one_le_pow₀ (by linarith)
      rw [e]; exact le_mul_of_one_le_left (pow_two_nonneg z) this
    have := mul_le_mul_of_nonneg_left this hn.le
    linarith
  have rn : (r : ℝ) ≤ x.n / 8 := by linarith
  have r1 : 1 / (8 * (r : ℝ)) ≤ p₀ := by rw [hp₀]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have Csz : Cs * z ≤ ε / 4 := by
    have : Cs * z ≤ (Cs + A + 2) * z := mul_le_mul_of_nonneg_right (by linarith) z0
    linarith
  have Csθ : Cs * θ ≤ Cs * z := mul_le_mul_of_nonneg_left θz (by linarith)
  have cd1' : ∑ y, (dir x.d (Last.ind F₁) y - c₁ y) ^ 2 ≤ Cs * θ := by
    have : ∑ y, (dir x.d (Last.ind F₁) y - c₁ y) ^ 2 = ∑ y, (c₁ y - dir x.d (Last.ind F₁) y) ^ 2 :=
      Finset.sum_congr rfl fun y _ => by ring
    rw [this]; exact cd1
  have b2z : b ^ 2 = Kb ^ 2 * z ^ 2 := by rw [hb]; ring
  have Kb2 : 36 + 6 * Cs ≤ Kb ^ 2 := by
    have : (6 + 3 * Cs) ^ 2 = 36 + 36 * Cs + 9 * Cs ^ 2 := by ring
    rw [hKb, this]; have := pow_two_nonneg Cs; linarith
  have z2 : 0 ≤ z ^ 2 := pow_two_nonneg z
  have lt1 : l₁ * τ₁ ≤ 3 * z * (Cs * z) := mul_le_mul l2 τ1le ((abs_nonneg _).trans (Dd1.le ⟨0, hn0⟩)) (by linarith)
  have bn : 1 ≤ β * x.n := by
    have := mul_le_mul_of_nonneg_right βb hn.le
    have e : 384 * b ^ 2 * x.n = 384 * (b ^ 2 * x.n) := by ring
    linarith
  have rβ : r * β ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (βle.trans Kθ) (by linarith : (0 : ℝ) ≤ r)
    have e : (r : ℝ) * (1 / (8 * r)) = 1 / 8 := by field_simp
    linarith
  have rβn : r * (β * x.n + 1) ≤ x.n / 8 + r := by
    have := mul_le_mul_of_nonneg_right rβ hn.le
    have e : (r : ℝ) * (β * x.n + 1) = r * β * x.n + r := by ring
    linarith
  have l8 : 4 * l₁ ^ 2 ≤ Kb ^ 2 * z ^ 2 := by
    have h1 : l₁ ^ 2 ≤ (3 * z) ^ 2 := pow_le_pow_left₀ l0 l2 2
    have h2 : 36 * z ^ 2 ≤ Kb ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right (by linarith) z2
    have e : (3 * z) ^ 2 = 9 * z ^ 2 := by ring
    linarith
  have l9 : 2 * (l₁ * τ₁) + ((x.u + (s - 1) : ℕ) : ℝ) / x.n ≤ Kb ^ 2 * z ^ 2 := by
    have h2 : (6 * Cs + 1) * z ^ 2 ≤ Kb ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right (by linarith) z2
    have e : 2 * (3 * z * (Cs * z)) = 6 * Cs * z ^ 2 := by ring
    linarith
  have l10 : ((s - 1 : ℕ) : ℝ) * ((x.u + (s - 1) : ℕ) : ℝ) / x.n ≤ Kb ^ 2 * z ^ 2 := by
    have : z ^ 2 ≤ Kb ^ 2 * z ^ 2 := le_mul_of_one_le_left z2 (by linarith)
    linarith
  have hgsum : ((s - 1 : ℕ) : ℝ) + ((x.u + (s - 1) : ℕ) : ℝ) ≤ x.n / 8 := by
    push_cast; linarith
  have γb : Cs * θ ≤ b := by
    have : Cs * z ≤ Kb * z := mul_le_mul_of_nonneg_right (by linarith) z0
    linarith
  obtain HT' := HT N F₁ c₁ (γ := Cs * θ) (η := Cs * θ) (B := A * z) (τ := τ₁) (b := b) (β := β) (Λ := Λ) s1 f1
    (by omega) (by omega) (by omega) (by omega) Dc1 (by positivity) (by linarith) (by linarith) (by linarith) cd1'
    Dd1 (by linarith) l0 (by rw [gR]; exact hfit) (by linarith) (by positivity) (by linarith) (by positivity) γb
    (by rw [b2z]; exact l8)
    (by rw [b2z]; exact l9)
    (by rw [b2z]; exact l10)
    (by positivity) (by linarith) bn
    (by linarith) Λ0 le_rfl (by linarith)
  rw [gR] at HT'
  -- the error term is `O(θ)`
  have heΛ : Real.exp (-Λ / 2) = θ := by
    rw [hθ, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw0, show -Λ / 2 = -(Real.log x.w * (1 / 2)) by rw [hΛ]; ring,
      Real.exp_neg, one_div]
    exact (one_div _).symm
  have uz : (x.u : ℝ) / x.n ≤ z := by
    have : (x.u : ℝ) / x.n ≤ (2 * x.t + x.u) / x.n := div_le_div_of_nonneg_right (by linarith) hn.le
    have : z ^ 2 ≤ z := by have := mul_le_mul_of_nonneg_left z1 z0; rw [sq]; linarith
    linarith [tw, tθz]
  have herr := err_le (A := A) (K := Kb) (γ := Cs * θ) (η := Cs * θ) (B := A * z) (τ := τ₁) (b := b) (β := β)
    (e := Real.exp (-Λ / 2)) (l := l₁) (v := (x.u : ℝ) / x.n) θ0.le θz z1 Rz2 Rpz (by linarith) A0 K0 rfl rfl rfl
    ((abs_nonneg _).trans (Dd1.le ⟨0, hn0⟩)) τ1le rfl βle heΛ l0 l2 (by positivity) uz
  rw [← hCerr] at herr
  -- the coefficient
  have sigE : LastClose.sig x = √((x.d : ℝ) / x.n * (1 - x.d / x.n)) := by
    rw [← sb.2.2.2, Real.sqrt_sq sb.1.le]
  set κ := phi 0 / (r * LastClose.sig x) with hκ
  have κ0 : 0 ≤ κ := by have := sb.1; have := ph.1; positivity
  have κ1 : κ ≤ 1 / 2 := by
    have : κ = phi 0 * (1 / (r * LastClose.sig x)) := by rw [hκ]; ring
    rw [this]; have := mul_le_mul ph.2 sb.2.1 (by have := sb.1; positivity) (by norm_num); linarith
  have cg := coef_ge (n := x.n) (d := x.d) (r := r) (by omega) hd0 hdn
  rw [← sigE, ← hκ] at cg
  have cgl : κ * l₁ ≤ kap x.n x.d * ((x.n : ℝ) ^ 2 * l₁ / (r * x.d * (x.n - x.d))) := by
    have := mul_le_mul_of_nonneg_right cg l0
    have e : kap x.n x.d * ((x.n : ℝ) ^ 2 / (r * x.d * (x.n - x.d))) * l₁ = kap x.n x.d * ((x.n : ℝ) ^ 2 * l₁ / (r * x.d * (x.n - x.d))) := by ring
    linarith
  have upF1 : E x.d (Last.ind F₁) + c₀ * E x.d (famD F₁ c₁) ≤ 1 / 2 - κ * l₁ + Cb * (Cerr * θ) := by
    have := mul_le_mul_of_nonneg_left herr (by linarith : (0 : ℝ) ≤ Cb)
    linarith
  exact upF1

set_option maxHeartbeats 2000000 in
theorem tilt_apply {r : ℕ} (hr : 3 ≤ r) {Cs A : ℝ} (Cs1 : 1 ≤ Cs) (A0 : 0 ≤ A) :
    ∃ Cb εb Cerr : ℝ, 0 ≤ Cb ∧ 0 < εb ∧ 0 ≤ Cerr ∧ ∀ (x : Last.Data r) (F₁ : Finset (Finset (Fin x.n))) (c₁ : Fin x.n → ℝ) (τ₁ : ℝ),
      8 * (r : ℝ) + 8 ≤ x.t → (x.t : ℝ) ^ 64 ≤ x.w → (Cs + A + 2) * (x.t * (1 / √x.w)) ≤ εb / 4 →
      Last.Shifted F₁ → Last.Feasible r (x.t - r) F₁ →
      Dir c₁ (Cs * (1 / √x.w)) → ∑ y, (c₁ y - dir x.d (Last.ind F₁) y) ^ 2 ≤ Cs * (1 / √x.w) →
      Dir (dir x.d (Last.ind F₁)) τ₁ → τ₁ ≤ Cs * (x.t * (1 / √x.w)) →
      (E x.d fun X => |Last.ind F₁ X - half c₁ X|) ≤ εb →
      (E x.d fun X => |Last.ind F₁ X - half (dir x.d (Last.ind F₁)) X|) ≤ εb →
      1 / 2 - A * (x.t * (1 / √x.w)) ≤ E x.d (Last.ind F₁) →
      E x.d (Last.ind F₁) ≤ 1 / 2 - phi 0 / (r * LastClose.sig x) * lamT x.n ((x.t - r - 1 : ℕ) : ℝ) x.u +
        Cb * (Cerr * (1 / √x.w)) := by
  obtain ⟨Cb, εb, Cerr, c₀, hCb, hε, hErr, hc₀, H⟩ := tilt_apply_gen hr Cs1 A0
  refine ⟨Cb, εb, Cerr, hCb, hε, hErr, fun x F₁ c₁ τ₁ ht h64 hε' hsh hf hc hc' ha hτ hEc hEa hlow => ?_⟩
  let l := lamT x.n ((x.t - r - 1 : ℕ) : ℝ) x.u
  have lt_le : l ≤ lamT x.n x.t x.u := by
    unfold l lamT
    have h : ((x.t - r - 1 : ℕ) : ℝ) ≤ x.t := by exact_mod_cast (Nat.sub_le (x.t - r) 1 |>.trans (Nat.sub_le _ _))
    gcongr
  have l0 : 0 ≤ l := lamT_nonneg
  have w0 := LastClose.data_w_pos x
  have l2 : lamT x.n x.t x.u ≤ 2 * ((x.t : ℝ) / √x.w) := by rw [← mul_div_assoc]; exact lamT_le x
  have l3 : l ≤ 3 * (x.t * (1 / √x.w)) := by
    have hz : 0 ≤ (x.t : ℝ) / √x.w := by positivity
    rw [mul_one_div]
    linarith
  have hfit := tilt_sum_le (n := x.n) (T := ((x.t - r - 1 : ℕ) : ℝ)) (u := (x.u : ℝ))
    (LastClose.data_n_pos x) ha.sum ha.norm (by positivity) (by positivity)
  have B := H x (x.t - r) F₁ c₁ τ₁ l ht h64 hε' le_rfl (Nat.sub_le _ _) hsh hf l0 l3 hfit hc hc' ha hτ hEc hEa hlow
  have hD : 0 ≤ E x.d (famD F₁ c₁) := E_nonneg fun X _ => by unfold famD; positivity
  linarith [mul_nonneg hc₀.le hD]

end Locate
