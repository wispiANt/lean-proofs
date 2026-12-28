module

public import FixedProof.Corner.MainDescB

@[expose] public section

/-! The second half of `descent`: the bad paths of `⌊εw⌋` steps weigh at most `w^-200`. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

set_option maxHeartbeats 1000000 in
theorem descent_bad (r : ℕ) (K : ℝ) (hK : 0 < K) : Ev r fun P => ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 / 2 →
    ∀ (m : ℕ) (S : Fin r → Finset (Finset ℕ)), |(m : ℝ) - P.w| ≤ K * P.sg * P.w → Tm P.t m S →
    (∀ i, ∀ I ∈ S i, (I.card : ℝ) ≤ P.x m + K * P.sg * P.t) →
    (∀ i, |P.XX ⟨m, P.d, S⟩ i - P.x m| ≤ K * P.sg * P.t) →
    P.bad κ ⌊P.ep * P.w⌋₊ ⟨m, P.d, S⟩ ≤ (P.w ^ 200)⁻¹ := by
  by_cases hr : 3 ≤ r
  swap
  · exact Ev.of fun P => absurd P.r3 hr
  obtain ⟨C, hC, henv⟩ := env r hr
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have C0 : 0 < C := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (1000 * r * C * (K + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have rC : (3:ℝ) ≤ r * C := by nlinarith only [hr3, hC]
  have hδ1 : 1000 * r * C * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one (by positivity)]
    have : 1000 * r * C * 1 ≤ 1000 * r * C * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hKδ : K * δ ≤ 1 / 1000 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [rC, hK]
  have rδ : r * δ ≤ 1 / 1000 := by
    have : r * δ * 1 ≤ r * δ * C := mul_le_mul_of_nonneg_left hC (by positivity)
    linarith
  refine ((henv δ hδ0 hδ1).and (near_vals r (δ := 1 / 3232) (by norm_num))).imp fun P ⟨E, hv⟩ => ?_
  obtain ⟨-, -, -, -, -, -, -, hlog, -, -⟩ := hv
  intro κ hκ hκ1 m S hm htm hsz hrx
  have N := E.N
  have h0 := N.h0; have w0 := N.w0; have t0 := P.t0; have s0 := N.sg0; have e0 := N.et0; have ep0 := N.ep0
  have d0 := N.d0; have d1 := N.d1
  have Cd := E.Cd
  -- the scales
  have ee : P.et ^ 2 = P.ep := Real.sq_sqrt ep0.le
  have epw : 1 ≤ P.ep * P.w := by
    have a := N.sw
    have b : P.sg ≤ P.ep := N.see.trans (mul_le_of_le_one_left ep0.le (by linarith))
    have c : δ * (P.sg * P.w) ≤ P.sg * P.w := mul_le_of_le_one_left (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_right b w0.le
    linarith
  set k₀ := ⌊P.ep * P.w⌋₊ with hk₀
  have k1 : (k₀ : ℝ) ≤ P.ep * P.w := Nat.floor_le (by positivity)
  have k2 : P.ep * P.w < k₀ + 1 := Nat.lt_floor_add_one _
  have k3 : (1:ℝ) ≤ k₀ := by
    have : 1 ≤ k₀ := Nat.le_floor (by simpa using epw)
    exact_mod_cast this
  have k4 : P.ep * P.w ≤ 2 * k₀ := by linarith
  have wh0 : 0 < P.w * P.h := mul_pos w0 h0
  have tge : 2 * (P.w * P.h) ≤ P.t := by
    have a := N.t2
    rw [le_div_iff₀ P.r0] at a
    have b : 2 ≤ (1 - δ) * r := by nlinarith only [hr3, d1]
    have := mul_le_mul_of_nonneg_left b wh0.le
    linarith
  have whth : P.w * P.h ≤ P.t := by linarith
  have tle : (P.t : ℝ) ≤ 2 * r * (P.w * P.h) := by
    have a := N.t3
    rw [div_le_iff₀ P.r0] at a
    have b : (1 + δ) * (P.w * P.h) * r ≤ 2 * r * (P.w * P.h) := by
      have := mul_le_mul_of_nonneg_left (show 1 + δ ≤ 2 by linarith) (mul_nonneg wh0.le (Nat.cast_nonneg r))
      linarith
    linarith
  set T := P.et * P.t with hT
  have T0 : 0 < T := by positivity
  set θ := T / (16 * k₀) with hθ
  have θ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    have hd : P.h ≤ δ * P.ep := N.hs.trans N.see
    have e1 : P.et ≤ 1 := by linarith [N.et1]
    calc T ≤ 1 * (2 * r * (P.w * P.h)) := mul_le_mul e1 tle (Nat.cast_nonneg _) zero_le_one
      _ ≤ 1 * (2 * r * (P.w * (δ * P.ep))) := by gcongr
      _ = (2 * (r * δ)) * (P.ep * P.w) := by ring
      _ ≤ 1 * (2 * k₀) := mul_le_mul (by linarith) k4 (by positivity) zero_le_one
      _ ≤ 1 / 2 * (16 * k₀) := by linarith
  -- the start satisfies `Pre`
  have Ks : K * P.sg ≤ P.et / 1000 := by
    have : K * P.sg ≤ K * (δ * P.et) := mul_le_mul_of_nonneg_left N.se hK.le
    have : K * (δ * P.et) = (K * δ) * P.et := by ring
    have := mul_le_mul_of_nonneg_right hKδ e0.le
    linarith
  have Ksw : K * P.sg * P.w ≤ P.et / 1000 * P.w := mul_le_mul_of_nonneg_right Ks w0.le
  have Kst : K * P.sg * P.t ≤ P.et / 1000 * P.t := mul_le_mul_of_nonneg_right Ks t0.le
  have ett : 0 ≤ P.et * P.t := by positivity
  have etw : 0 ≤ P.et * P.w := by positivity
  have hwin : P.Win m P.d := by
    refine ⟨hm.trans ?_, le_rfl, by linarith⟩
    linarith
  have x10 := (E.x_le hwin).2.1
  have epet : P.ep ≤ P.et / 100 := by
    have := N.epe
    have := mul_le_mul_of_nonneg_right N.d1 e0.le
    linarith
  have epw' : P.ep * P.w ≤ P.et / 100 * P.w := mul_le_mul_of_nonneg_right epet w0.le
  have ept : P.ep * P.t ≤ P.et / 100 * P.t := mul_le_mul_of_nonneg_right epet t0.le
  have hpre : Pre P κ k₀ ⟨m, P.d, S⟩ := by
    have hm' := abs_le.mp hm
    have e1 : P.et ≤ 1 / 100 := N.et1.trans d1
    have w100 : 100 ≤ P.w := by have := N.w1; nlinarith only [this, d1, d0]
    have : P.et / 100 * P.w ≤ P.w / 10000 := by nlinarith only [e1, w0]
    have : P.et / 1000 * P.w ≤ P.w / 100000 := by nlinarith only [e1, w0]
    refine ⟨?_, ?_, le_rfl, ?_, htm⟩
    · have : (k₀ : ℝ) + 1 ≤ m := by linarith
      exact_mod_cast this
    · change |(m:ℝ) - P.w| + k₀ ≤ _
      linarith
    · change (P.d : ℝ) + 2 * κ * P.h * k₀ ≤ _
      have a : 2 * κ * P.h * k₀ ≤ P.h * (P.ep * P.w) := by
        have : 2 * κ ≤ 1 := by linarith
        calc 2 * κ * P.h * k₀ = (2 * κ) * (P.h * k₀) := by ring
          _ ≤ 1 * (P.h * (P.ep * P.w)) := mul_le_mul this (mul_le_mul_of_nonneg_left k1 h0.le) (by positivity) zero_le_one
          _ = _ := one_mul _
      have b : P.h * (P.ep * P.w) ≤ P.ep * P.t := by
        have := mul_le_mul_of_nonneg_left whth ep0.le
        linarith
      linarith
  -- the potential at the start
  set A := θ * (K * P.sg * P.t) with hA
  have A0 : 0 ≤ A := by positivity
  have hpot : P.pot θ ⟨m, P.d, S⟩ ≤ 3 * r * Real.exp A := by
    unfold Dat.pot
    have e : 3 * (r:ℝ) * Real.exp A = ∑ _l : Fin r, 3 * Real.exp A := by simp; ring
    rw [e]
    refine sum_le_sum fun l _ => ?_
    have d := abs_le.mp (hrx l)
    have c1 : Real.exp (θ * P.dv ⟨m, P.d, S⟩ l) ≤ Real.exp A :=
      Real.exp_le_exp.2 (by rw [hA]; exact mul_le_mul_of_nonneg_left (by unfold Dat.dv; linarith) θ0.le)
    have c2 : Real.exp (-(θ * P.dv ⟨m, P.d, S⟩ l)) ≤ Real.exp A :=
      Real.exp_le_exp.2 (by rw [hA, ← mul_neg]; exact mul_le_mul_of_nonneg_left (by unfold Dat.dv; linarith) θ0.le)
    have hs : ((((S l).sup Finset.card : ℕ)) : ℝ) ≤ P.x m + K * P.sg * P.t := by
      rcases (S l).eq_empty_or_nonempty with h | h
      · rw [h, Finset.sup_empty]; simp
        have : 0 ≤ K * P.sg * P.t := by positivity
        linarith
      · obtain ⟨I, hI, e⟩ := Finset.exists_mem_eq_sup _ h Finset.card
        rw [e]; exact hsz l I hI
    have c3 : Real.exp (θ * P.cap ⟨m, P.d, S⟩ l) ≤ Real.exp A := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le ?_ ?_) θ0.le)
      · change ((((S l).sup Finset.card : ℕ)) : ℝ) - P.x m ≤ _; linarith
      · have : 0 ≤ K * P.sg * P.t := by positivity
        linarith
    linarith
  -- the induction
  have hb := E.bad_pot hκ hκ1 θ0.le hθ1 k₀ ⟨m, P.d, S⟩ hpre
  set β := θ * (4 * C * P.h) + 4 * θ ^ 2 with hβ
  have Cδ4 : 4 * C * δ ≤ 1 / 4 := by linarith
  have hexp : -(θ * T) + β * k₀ + A ≤ -(θ * T / 4) := by
    have a1 : 4 * C * P.h * k₀ ≤ T / 4 := by
      have b1 : P.h * k₀ ≤ P.ep * P.t := by
        have := mul_le_mul_of_nonneg_left k1 h0.le
        have := mul_le_mul_of_nonneg_left whth ep0.le
        linarith
      have b2 : P.ep * P.t ≤ δ * T := by
        rw [hT]; have := mul_le_mul_of_nonneg_right N.epe t0.le; linarith
      have b3 : 4 * C * (P.h * k₀) ≤ 4 * C * (δ * T) := mul_le_mul_of_nonneg_left (b1.trans b2) (by linarith)
      have b4 : 4 * C * (δ * T) ≤ 1 / 4 * T := by
        have := mul_le_mul_of_nonneg_right Cδ4 T0.le; linarith
      linarith
    have a2 : 4 * θ ^ 2 * k₀ = θ * T / 4 := by rw [hθ]; field_simp; ring
    have a3 : K * P.sg * P.t ≤ T / 4 := by rw [hT]; linarith
    have : β * k₀ = θ * (4 * C * P.h * k₀) + 4 * θ ^ 2 * k₀ := by rw [hβ]; ring
    rw [this, a2, hA]
    have := mul_le_mul_of_nonneg_left a1 θ0.le
    have := mul_le_mul_of_nonneg_left a3 θ0.le
    linarith
  have w100 : 100 ≤ P.w := by have := N.w1; nlinarith only [this, d1, d0]
  have hlarge : 202 * Real.log P.w ≤ θ * T / 4 := by
    have e : θ * T / 4 = T ^ 2 / (64 * k₀) := by rw [hθ]; field_simp; ring
    rw [e, hT, mul_pow, ee, le_div_iff₀ (by positivity)]
    have c1 : (2 * (P.w * P.h)) ^ 2 ≤ (P.t:ℝ) ^ 2 := by gcongr
    have c2 : P.ep * (4 * (P.w * (P.w * P.h ^ 2))) ≤ P.ep * (P.t:ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) c1) ep0.le
    have lw : 0 ≤ Real.log P.w := Real.log_nonneg (by linarith)
    have c3 : 202 * Real.log P.w * (64 * k₀) ≤ 202 * Real.log P.w * (64 * (P.ep * P.w)) := by gcongr
    have c4 : 202 * Real.log P.w * (64 * (P.ep * P.w)) ≤ P.ep * (4 * (P.w * (P.w * P.h ^ 2))) := by
      have : 202 * 64 * Real.log P.w ≤ 4 * (P.w * P.h ^ 2) := by linarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg ep0.le w0.le)
      linarith
    linarith
  have hw4 : 4 * r * k₀ ≤ P.w ^ 2 := by
    have a : 4 * r ≤ P.w := by
      have h1 : 1000 * r * C * 1 ≤ 1000 * r * C * (δ * P.w) := mul_le_mul_of_nonneg_left N.w1 (by positivity)
      have h2 : 1000 * r * C * (δ * P.w) = (1000 * r * C * δ) * P.w := by ring
      have h3 := mul_le_mul_of_nonneg_right hδ1 w0.le
      have h4 : 4 * (r:ℝ) ≤ 1000 * r * C := by nlinarith only [hC, hr3]
      linarith
    have b : (k₀ : ℝ) ≤ P.w := by
      have : P.ep ≤ 1 := by linarith [N.et1]
      have := mul_le_mul_of_nonneg_right this w0.le
      linarith
    have := mul_le_mul a b (by positivity) w0.le
    nlinarith only [this]
  calc P.bad κ k₀ ⟨m, P.d, S⟩ ≤ Real.exp (-(θ * T)) * (Real.exp (β * k₀) * (P.pot θ ⟨m, P.d, S⟩ + r * k₀)) := hb
    _ ≤ Real.exp (-(θ * T)) * (Real.exp (β * k₀) * (4 * r * k₀ * Real.exp A)) := by
        have : 1 ≤ Real.exp A := Real.one_le_exp A0
        have : (r:ℝ) * k₀ ≤ r * k₀ * Real.exp A := le_mul_of_one_le_right (by positivity) this
        have : 3 * r * Real.exp A ≤ 3 * r * k₀ * Real.exp A := by
          have := mul_le_mul_of_nonneg_left k3 (by positivity : (0:ℝ) ≤ 3 * r * Real.exp A); linarith
        have : P.pot θ ⟨m, P.d, S⟩ + r * k₀ ≤ 4 * r * k₀ * Real.exp A := by linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = 4 * r * k₀ * Real.exp (-(θ * T) + β * k₀ + A) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ P.w ^ 2 * Real.exp (-(202 * Real.log P.w)) := by
        gcongr
        linarith
    _ = (P.w ^ 200)⁻¹ := by
        rw [Real.exp_neg, ← Real.log_rpow w0, Real.exp_log (by positivity)]
        rw [show (202:ℝ) = ((202:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp

end Corner
