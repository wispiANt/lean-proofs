module

public import FixedProof.Corner.CalcFac

@[expose] public section

/-! Decay of the layer weight over all lower ranks, neighbouring atoms, and `F / W`, `F' / W`, `(log F)''`. -/
open Finset Filter Topology
namespace Corner
variable {r : ℕ} {K : ℝ} {P : Dat r} {m : ℕ} {D : ℝ}

/-- `D ≤ N` with room -/
theorem WF.DN (wf : WF K P m D) : D ≤ 9 / 10 * ((P.n - m : ℕ) : ℝ) := by
  have sm := wf.sm
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
  have e0 := wf.et0
  obtain ⟨-, a, b⟩ := wf.wide (P.x m) (wf.S.mem_z (wf.mem _ (by rw [sub_self, abs_zero]; linarith)))
  have m0 : (0:ℝ) < m := by linarith [wf.m2, sm.w0]
  have N0 : 0 < ((P.n - m : ℕ) : ℝ) := by linarith [wf.N2, sm.w0]
  have a := (abs_le.1 (a.trans sm.Kh)).2; have b := (abs_le.1 (b.trans sm.Kh)).2
  have a1 : P.x m / m ≤ 101 / 300 := by linarith
  have b1 : (D - P.x m) / ((P.n - m : ℕ) : ℝ) ≤ 101 / 300 := by linarith
  rw [div_le_iff₀ m0] at a1; rw [div_le_iff₀ N0] at b1
  have := wf.mN
  linarith

/-- all ranks from `0` on have positive arguments -/
theorem WF.pp (wf : WF K P m D) {y z : ℝ} (h0 : 0 ≤ y) (hyz : y ≤ z) (hz : |z - P.x m| ≤ 6 * P.et * P.t) : Pp m (P.n - m : ℕ) D y := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -, -⟩ := wf.wide z (wf.S.mem_z (wf.mem z hz))
  have N0 : (0:ℝ) ≤ ((P.n - m : ℕ) : ℝ) := Nat.cast_nonneg _
  have := wf.DN
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem f0_anti {M N : ℕ} {D y z : ℝ} (hyz : y ≤ z) (h : ∀ u ∈ Set.Icc y z, Pp M N D u) : f0 M N D z ≤ f0 M N D y := by
  have := antitoneOn_of_deriv_nonpos (convex_Icc y z) (f := f0 M N D) (fun u hu => (df0 (h u hu)).continuousAt.continuousWithinAt)
    (fun u hu => (df0 (h u (interior_subset hu))).differentiableAt.differentiableWithinAt) (fun u hu => by
      obtain ⟨h1, h2, h3, h4⟩ := h u (interior_subset hu)
      rw [(df0 (h u (interior_subset hu))).deriv, f1]
      have := Sk_nonneg 2 h1; have := Sk_nonneg 2 h2; have := Sk_nonneg 2 h3; have := Sk_nonneg 2 h4
      linarith)
  exact this (Set.left_mem_Icc.2 hyz) (Set.right_mem_Icc.2 hyz) hyz

/-- **decay over all lower ranks** -/
theorem WF.decay (wf : WF K P m D) {y z : ℝ} (h0 : 0 ≤ y) (hyz : y ≤ z) (hz : |z - P.x m| ≤ 6 * P.et * P.t) :
    0 < P.W m D y ∧ P.W m D y ≤ P.W m D z * Real.exp (-(P.h / K * (z - y))) := by
  have pp : ∀ u ∈ Set.Icc y z, Pp m (P.n - m : ℕ) D u := fun u hu => wf.pp (h0.trans hu.1) hu.2 hz
  have ly := pp y (Set.left_mem_Icc.2 hyz); have lz := pp z (Set.right_mem_Icc.2 hyz)
  have py : 0 < P.W m D y := (dWgb ly).1
  have pz : 0 < P.W m D z := (dWgb lz).1
  refine ⟨py, ?_⟩
  have dl : ∀ u ∈ Set.Icc y z, HasDerivAt (fun u => Real.log (P.W m D u)) (f0 m (P.n - m : ℕ) D u) u := fun u hu => by
    have a := dWgb (pp u hu)
    have := a.2.log a.1.ne'
    rwa [mul_div_assoc, div_self a.1.ne', mul_one] at this
  have lo : P.h / K ≤ f0 m (P.n - m : ℕ) D z := wf.S.lo _ (wf.S.mem_z (wf.mem z hz))
  have key := (convex_Icc y z).mul_sub_le_image_sub_of_le_deriv (f := fun u => Real.log (P.W m D u)) (C := P.h / K)
    (fun u hu => (dl u hu).continuousAt.continuousWithinAt)
    (fun u hu => (dl u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu := interior_subset hu
      rw [(dl u hu).deriv]
      exact lo.trans (f0_anti hu.2 fun v hv => pp v ⟨hu.1.trans hv.1, hv.2⟩)) y (Set.left_mem_Icc.2 hyz) z (Set.right_mem_Icc.2 hyz) hyz
  have key : P.h / K * (z - y) ≤ Real.log (P.W m D z) - Real.log (P.W m D y) := key
  rw [← Real.log_le_log_iff py (by positivity), Real.log_mul pz.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- the constants for the rank window: `e^{-hηt/K}` beats any fixed power -/
theorem rank_small {C₀ E δ : ℝ} (F : Fac C₀ K E δ P) (hδ : 200 * C₀ * K * δ ≤ 1) :
    2 * P.w * Real.exp (-(P.h / K * (P.et * P.t))) ≤ (P.w ^ 98)⁻¹ ∧ (P.w ^ 98)⁻¹ ≤ P.chi := by
  have B := F.B
  have h0 := B.h0; have w0 := B.w0; have e0 := B.t0; have r3 := B.r3; have C0 := B.C0
  have K0 : 0 < K := by linarith [F.K1]
  have l0 := B.log1; have lw := B.lw
  have et : P.et ≤ 1 := by
    have := F.Ke; have := F.K1; nlinarith
  have wf := F.wf (m := ⌊P.w⌋₊) (D := P.d) ⟨by
    have a := Nat.floor_le w0.le; have b := Nat.lt_floor_add_one P.w
    have h4 := B.st
    have h5 : P.sg ^ 3 ≤ P.et := (pow_le_of_le_one B.s0.le ((B.se.trans B.ee).trans et) (by norm_num)).trans (B.se.trans B.ee)
    have : 1 ≤ P.et * P.t := h4.trans (by gcongr)
    have : P.et * P.t ≤ P.et * P.w := by gcongr; exact B.tw
    rw [abs_le]; constructor <;> linarith, le_rfl, by have : (0:ℝ) ≤ P.t := Nat.cast_nonneg _
                                                      have : 0 ≤ 3 * P.et * P.t := by positivity
                                                      linarith⟩
  have tlo := wf.tlo
  have key : 100 * Real.log P.w ≤ P.h / K * (P.et * P.t) := by
    have s2 : P.sg ^ 2 ≤ P.et * P.et := by
      have a1 : P.sg ≤ P.et := B.se.trans B.ee
      calc P.sg ^ 2 = P.sg * P.sg := sq _
        _ ≤ P.et * P.et := by have := B.s0; gcongr
    have C1 : 200 * C₀ * K * P.et ≤ 1 := le_trans (by gcongr; exact B.ed) hδ
    have wh : 0 < P.w * P.h ^ 2 := by positivity
    have a2 : P.h * P.w ≤ P.t := by
      have : 0 < P.h * P.w := by positivity
      nlinarith
    calc 100 * Real.log P.w ≤ 100 * (C₀ * P.sg ^ 2 * (P.w * P.h ^ 2)) := by gcongr
      _ ≤ 100 * (C₀ * (P.et * P.et) * (P.w * P.h ^ 2)) := by gcongr
      _ = (200 * C₀ * K * P.et) * (1 / 2 * (P.h / K * (P.et * (P.h * P.w)))) := by field_simp; ring
      _ ≤ 1 * (1 * (P.h / K * (P.et * P.t))) := by gcongr; norm_num
      _ = _ := by ring
  have w2 : 2 ≤ P.w := by linarith [B.w3]
  have ew : Real.exp (-(100 * Real.log P.w)) = (P.w ^ 100)⁻¹ := by
    have := Real.exp_nat_mul 100 (Real.log P.w)
    rw [Real.exp_log w0, Nat.cast_ofNat] at this
    rw [Real.exp_neg, this]
  constructor
  · calc 2 * P.w * Real.exp (-(P.h / K * (P.et * P.t))) ≤ P.w * P.w * (P.w ^ 100)⁻¹ := by
          rw [← ew]; gcongr
      _ = (P.w ^ 98)⁻¹ := by field_simp
  · rw [Dat.chi]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))

/-- sums over the backward lattice -/
theorem Sys.sums (C : ℝ) (hC : 1 ≤ C) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (h w : ℝ) (t : ℕ) (A B : ℝ) (W Φ Φ1 Φ2 Φ3 : ℝ → ℝ),
    Sys C h w t A B W Φ Φ1 Φ2 Φ3 → 4 * C * h ≤ 1 → ∀ z ∈ Set.Ioo (A + t + 1) B,
    1 ≤ ∑ l ∈ range (t + 1), om W z l ∧ ∑ l ∈ range (t + 1), om W z l ≤ M / h ∧
    |pf t W Φ z - 1| ≤ M * h ∧ |Φ z * ∑ l ∈ range (t + 1), om W z l - 1| ≤ M * er h w ∧
    ∑ l ∈ range (t + 1), om W z l * (Φ (z - l) - Φ z) ^ 2 ≤ M * er h w * (1 / w) / h := by
  obtain ⟨K, hK, H⟩ := Sys.pf_bounds C hC
  obtain ⟨M, hM, HM⟩ := moments C hC
  have C0 : 0 < C := by linarith
  refine ⟨K + M * C ^ 2, by nlinarith [mul_pos (by linarith : 0 < M) (pow_pos C0 2)], fun h w t A B W Φ Φ1 Φ2 Φ3 S hs z hz => ?_⟩
  have h0 := S.h0; have w0 := S.w0; have h1 := S.h1
  have er0 : 0 < er h w := by rw [er]; positivity
  have er1 : 1 / (w * h ^ 2) ≤ er h w := by rw [er]; linarith
  have M0 : 0 < M * C ^ 2 := by positivity
  have MC : M * C ≤ M * C ^ 2 := by gcongr; nlinarith
  have MC1 : M ≤ M * C ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hC)
  have dd : ∀ l ≤ t, |Φ (z - l) - Φ z| ≤ C / w * l := fun l hl => by
    have := S.dPhi (S.mem_l hz (by omega : l ≤ t + 1)) (S.mem_z hz) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    rw [sub_sub_cancel] at this
    rwa [abs_sub_comm]
  have p := (H h w t A B W Φ Φ1 Φ2 Φ3 S hs z hz).1
  have a0 := HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun _ => 1) 1 0 0 (by norm_num) le_rfl le_rfl (fun l _ => by simp)
  have a1 := HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun l => Φ (z - l) - Φ z) 0 (C / w) 0 le_rfl (by positivity) le_rfl
    (fun l hl => by simpa using dd l hl)
  have a2 := HM h w t A B W Φ Φ1 Φ2 Φ3 S z hz (fun l => (Φ (z - l) - Φ z) ^ 2) 0 0 ((C / w) ^ 2) le_rfl le_rfl (by positivity)
    (fun l hl => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (dd l hl) 2
      rw [mul_pow] at this; simpa using this)
  simp only [mul_one, zero_div, add_zero, zero_add] at a0 a1 a2
  have pos : ∀ l ∈ range (t + 1), 0 < om W z l := fun l hl => S.om_pos hz (Nat.le_of_lt (mem_range.1 hl))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := single_le_sum (f := fun l => om W z l) (fun l hl => (pos l hl).le) (mem_range.2 (Nat.succ_pos t))
    rwa [S.om_zero hz] at this
  · refine (le_abs_self _).trans (a0.trans ?_)
    rw [mul_one_div]; gcongr; linarith
  · refine p.trans ?_
    gcongr; linarith
  · have e : Φ z * ∑ l ∈ range (t + 1), om W z l - 1 = (pf t W Φ z - 1) - ∑ l ∈ range (t + 1), om W z l * (Φ (z - l) - Φ z) := by
      rw [pf, mul_sum]; simp only [mul_sub, sum_sub_distrib]
      have : ∑ l ∈ range (t + 1), Φ z * om W z l = ∑ l ∈ range (t + 1), om W z l * Φ z := sum_congr rfl fun l _ => mul_comm _ _
      rw [this]; ring
    rw [e]; refine (abs_sub _ _).trans ?_
    have x1 : K * h ≤ K * er h w := by gcongr; rw [er]; have : 0 < 1 / (w * h ^ 2) := by positivity
                                       linarith
    have x2 : M * (C / w / h ^ 2) ≤ M * C ^ 2 * er h w := by
      calc _ = M * C * (1 / (w * h ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  · refine (le_abs_self _).trans (a2.trans ?_)
    calc M * ((C / w) ^ 2 / h ^ 3) = M * C ^ 2 * (1 / (w * h ^ 2)) * (1 / w) / h := by field_simp
      _ ≤ (K + M * C ^ 2) * er h w * (1 / w) / h := by gcongr; linarith

/-- `F` and its derivatives as lattice sums -/
theorem Sys.dlog_lat {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z : ℝ}
    (hz : z ∈ Set.Ioo (A + t + 1) B) : 0 < lat t W z ∧
    HasDerivAt (fun y => Real.log (lat t W y)) ((∑ l ∈ range (t + 1), Φ (z - l) * W (z - l)) / lat t W z) z ∧
    HasDerivAt (deriv fun y => Real.log (lat t W y)) ((∑ l ∈ range (t + 1), (Φ1 (z - l) + Φ (z - l) ^ 2) * W (z - l)) / lat t W z
      - ((∑ l ∈ range (t + 1), Φ (z - l) * W (z - l)) / lat t W z) ^ 2) z := by
  have ll : ∀ {y}, y ∈ Set.Ioo (A + t + 1) B → ∀ l ∈ range (t + 1), y - l ∈ Set.Ioo A B := fun hy l hl =>
    S.mem_l hy (Nat.le_of_lt (mem_range.1 hl))
  have pos : ∀ {y}, y ∈ Set.Ioo (A + t + 1) B → 0 < lat t W y := fun hy =>
    sum_pos (fun l hl => S.pos _ (ll hy l hl)) ⟨0, by simp⟩
  have d0 : ∀ {y}, y ∈ Set.Ioo (A + t + 1) B → HasDerivAt (lat t W) (∑ l ∈ range (t + 1), Φ (y - l) * W (y - l)) y := fun hy =>
    HasDerivAt.fun_sum fun l hl => Sys.shift l (S.dW _ (ll hy l hl))
  have d1 : HasDerivAt (fun y => ∑ l ∈ range (t + 1), Φ (y - l) * W (y - l)) (∑ l ∈ range (t + 1), (Φ1 (z - l) + Φ (z - l) ^ 2) * W (z - l)) z :=
    HasDerivAt.fun_sum fun l hl => by
      have := (Sys.shift l (S.d1 _ (ll hz l hl))).fun_mul (Sys.shift l (S.dW _ (ll hz l hl)))
      refine this.congr_deriv (by ring)
  have dl : ∀ {y}, y ∈ Set.Ioo (A + t + 1) B → HasDerivAt (fun y => Real.log (lat t W y)) ((∑ l ∈ range (t + 1), Φ (y - l) * W (y - l)) / lat t W y) y :=
    fun hy => (d0 hy).log (pos hy).ne'
  refine ⟨pos hz, dl hz, ?_⟩
  have ev : (deriv fun y => Real.log (lat t W y)) =ᶠ[𝓝 z] fun y => (∑ l ∈ range (t + 1), Φ (y - l) * W (y - l)) / lat t W y := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy using (dl hy).deriv
  refine ((d1.fun_div (d0 hz) (pos hz).ne').congr_of_eventuallyEq ev).congr_deriv ?_
  have := (pos hz).ne'
  field_simp

/-- variance form of `(log F)''` -/
theorem Sys.log_conc {C h w : ℝ} {t : ℕ} {A B : ℝ} {W Φ Φ1 Φ2 Φ3 : ℝ → ℝ} (S : Sys C h w t A B W Φ Φ1 Φ2 Φ3) {z V : ℝ}
    (hz : z ∈ Set.Ioo (A + t + 1) B) (hV0 : 0 ≤ V)
    (hV : ∑ l ∈ range (t + 1), om W z l * (Φ (z - l) - Φ z) ^ 2 ≤ V * ∑ l ∈ range (t + 1), om W z l) :
    1 / (C * w) - V ≤ -((∑ l ∈ range (t + 1), (Φ1 (z - l) + Φ (z - l) ^ 2) * W (z - l)) / lat t W z
      - ((∑ l ∈ range (t + 1), Φ (z - l) * W (z - l)) / lat t W z) ^ 2) ∧
    -((∑ l ∈ range (t + 1), (Φ1 (z - l) + Φ (z - l) ^ 2) * W (z - l)) / lat t W z
      - ((∑ l ∈ range (t + 1), Φ (z - l) * W (z - l)) / lat t W z) ^ 2) ≤ C / w := by
  have W0 := S.pos _ (S.mem_z hz)
  have C0 := S.C0; have w0 := S.w0
  have ll : ∀ l ∈ range (t + 1), z - l ∈ Set.Ioo A B := fun l hl => S.mem_l hz (Nat.le_of_lt (mem_range.1 hl))
  have pos : ∀ l ∈ range (t + 1), 0 < om W z l := fun l hl => S.om_pos hz (Nat.le_of_lt (mem_range.1 hl))
  set S0 := ∑ l ∈ range (t + 1), om W z l with hS0
  have S0p : 0 < S0 := sum_pos pos ⟨0, by simp⟩
  have conv : ∀ G : ℕ → ℝ, (∑ l ∈ range (t + 1), G l * W (z - l)) / lat t W z = (∑ l ∈ range (t + 1), om W z l * G l) / S0 := fun G => by
    rw [S.lat_eq z hz, ← hS0]
    have : ∑ l ∈ range (t + 1), G l * W (z - l) = W z * ∑ l ∈ range (t + 1), om W z l * G l := by
      rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
      rw [om]; field_simp
    rw [this, mul_div_mul_left _ _ W0.ne']
  rw [conv (fun l => Φ1 (z - l) + Φ (z - l) ^ 2), conv (fun l => Φ (z - l))]
  set S1 := ∑ l ∈ range (t + 1), om W z l * Φ1 (z - l) with hS1
  set T1 := ∑ l ∈ range (t + 1), om W z l * Φ (z - l) with hT1
  set T2 := ∑ l ∈ range (t + 1), om W z l * Φ (z - l) ^ 2 with hT2
  have e1 : ∑ l ∈ range (t + 1), om W z l * (Φ1 (z - l) + Φ (z - l) ^ 2) = S1 + T2 := by
    rw [hS1, hT2, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  have var : ∀ c : ℝ, ∑ l ∈ range (t + 1), om W z l * (Φ (z - l) - c) ^ 2 = T2 - 2 * c * T1 + c ^ 2 * S0 := fun c => by
    rw [hT2, hT1, hS0, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  rw [e1]
  have a1 : S1 ≤ -(1 / (C * w)) * S0 := by
    rw [hS1, hS0, mul_sum]; refine sum_le_sum fun l hl => ?_
    have := mul_le_mul_of_nonneg_left (S.neg _ (ll l hl)) (pos l hl).le
    linarith
  have a2 : -(C / w) * S0 ≤ S1 := by
    rw [hS1, hS0, mul_sum]; refine sum_le_sum fun l hl => ?_
    have := mul_le_mul_of_nonneg_left (abs_le.1 (S.b1 _ (ll l hl))).1 (pos l hl).le
    linarith
  have b1 : 0 ≤ T2 / S0 - (T1 / S0) ^ 2 := by
    have := sum_nonneg (s := range (t + 1)) (f := fun l => om W z l * (Φ (z - l) - T1 / S0) ^ 2) fun l hl => mul_nonneg (pos l hl).le (sq_nonneg _)
    rw [var] at this
    have e : T2 / S0 - (T1 / S0) ^ 2 = (T2 - 2 * (T1 / S0) * T1 + (T1 / S0) ^ 2 * S0) / S0 := by field_simp; ring
    rw [e]; positivity
  have b2 : T2 / S0 - (T1 / S0) ^ 2 ≤ V := by
    rw [var] at hV
    have e : T2 / S0 - (T1 / S0) ^ 2 = (T2 - 2 * Φ z * T1 + Φ z ^ 2 * S0) / S0 - (T1 / S0 - Φ z) ^ 2 := by field_simp; ring
    have : (T2 - 2 * Φ z * T1 + Φ z ^ 2 * S0) / S0 ≤ V := by rw [div_le_iff₀ S0p]; exact hV
    rw [e]; linarith [sq_nonneg (T1 / S0 - Φ z)]
  have c1 : S1 / S0 ≤ -(1 / (C * w)) := by rw [div_le_iff₀ S0p]; exact a1
  have c2 : -(C / w) ≤ S1 / S0 := by rw [le_div_iff₀ S0p]; exact a2
  rw [add_div]
  constructor <;> linarith
end Corner
