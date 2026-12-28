module

public import FixedProof.Corner.CalcLat
public import FixedProof.Corner.CalcG

@[expose] public section

/-! `W_facts` and `W_near`. -/
open Finset
namespace Corner

set_option maxHeartbeats 1000000 in
theorem W_facts (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ m D, P.Win m D → ∀ z, P.Rk m z →
    0 < P.W m D z ∧
    |P.F m D z - P.F m D (z - 1) - P.W m D z| ≤ P.chi * P.W m D z ∧
    ∑ j ∈ (range (m + 1)).filter (fun j : ℕ => (j : ℝ) < z - P.et * P.t), P.W m D j ≤ P.chi * P.W m D z ∧
    DifferentiableAt ℝ (P.F m D) z ∧ |deriv (P.F m D) z / P.W m D z - 1| ≤ C * P.et ∧
    |P.L * P.F m D z / P.W m D z - 1| ≤ C * P.et ∧
    DifferentiableAt ℝ (deriv fun y => Real.log (P.F m D y)) z ∧
    1 / (C * P.w) ≤ -deriv (deriv fun y => Real.log (P.F m D y)) z ∧
    -deriv (deriv fun y => Real.log (P.F m D y)) z ≤ C / P.w := by
  obtain ⟨C₀, K, E, hC₀, hK, hE, HF⟩ := fac_ev r
  obtain ⟨C₁, hC₁, HD⟩ := dat_bounds r
  obtain ⟨M, hM, HM⟩ := Sys.sums K hK
  have K0 : 0 < K := by linarith
  have M0 : 0 < M := by linarith
  have C0 : 0 < C₀ := by linarith
  obtain ⟨C, c1, c2, c3, c4⟩ : ∃ C : ℝ, 1 ≤ C ∧ M ≤ C ∧ M * K + (C₁ + K) * M ≤ C ∧ 2 * K ≤ C := by
    refine ⟨1 + M + (M * K + (C₁ + K) * M) + 2 * K, ?_, ?_, ?_, ?_⟩ <;>
      have : 0 < M * K + (C₁ + K) * M := (by positivity) <;> linarith
  have Cp : 0 < C := by linarith
  set δ := min (1 / 2000) (min (1 / (200 * C₀ * K)) (1 / (4 * K ^ 3 * M))) with hδ
  have δ0 : 0 < δ := by simp only [hδ, lt_min_iff]; refine ⟨by norm_num, by positivity, by positivity⟩
  have d1 : δ ≤ 1 / 2000 := min_le_left _ _
  have d2 : 200 * C₀ * K * δ ≤ 1 := by
    calc _ ≤ 200 * C₀ * K * (1 / (200 * C₀ * K)) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = 1 := by field_simp
  have d3 : 4 * K ^ 3 * M * δ ≤ 1 := by
    calc _ ≤ 4 * K ^ 3 * M * (1 / (4 * K ^ 3 * M)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = 1 := by field_simp
  refine ⟨C, c1, ((HF δ δ0).and HD).imp fun P hP => ?_⟩
  obtain ⟨F, -, -, -, -, hL, -⟩ := hP
  intro m D hW z hz
  have wf := F.wf (F.win0 d1 hW)
  have sm := wf.sm
  have h0 := sm.h0; have w0 := sm.w0; have e0 := sm.e0; have he := sm.he
  have eb := wf.et0
  have hz : |z - P.x m| ≤ 2 * P.et * P.t := hz
  have hz6 : |z - P.x m| ≤ 6 * P.et * P.t := hz.trans (by linarith)
  have mz := wf.mem z hz6
  have mz' := wf.S.mem_z mz
  have W0 := wf.S.pos _ mz'
  obtain ⟨s1, s2, s3, s4, s5⟩ := HM _ _ _ _ _ _ _ _ _ _ wf.S wf.small z mz
  have er1 := wf.er1
  have er0 : 0 < er P.h P.w := h0.trans_le (by rw [er]; have : 0 < 1 / (P.w * P.h ^ 2) := by positivity
                                               linarith)
  have pfe := wf.dF hz6
  have FW : P.F m D z = P.W m D z * ∑ l ∈ range (P.t + 1), om (P.W m D) z l := wf.S.lat_eq z mz
  set SS0 := ∑ l ∈ range (P.t + 1), om (P.W m D) z l with hS0
  set Φ := f0 m (P.n - m : ℕ) D z with hΦ
  have w1 := sm.w1
  refine ⟨W0, ?_, ?_, pfe.differentiableAt, ?_, ?_, ?_⟩
  · have tl := wf.S.om_tail mz; have tp := wf.S.om_pos mz (le_refl (P.t + 1))
    have e : P.F m D z - P.F m D (z - 1) - P.W m D z = -(om (P.W m D) z (P.t + 1) * P.W m D z) := by
      have a : P.F m D (z - 1) = ∑ l ∈ range (P.t + 1), P.W m D (z - (l + 1 : ℕ)) := sum_congr rfl fun l _ => by
        congr 1; push_cast; ring
      have b := Finset.sum_range_sub' (fun l : ℕ => P.W m D (z - l)) (P.t + 1)
      rw [sum_sub_distrib] at b
      rw [a, Dat.F, b, om]; have := W0.ne'; field_simp; simp
    rw [e, abs_neg, abs_mul, abs_of_pos tp, abs_of_pos W0]
    gcongr; refine tl.trans ?_
    rw [Dat.chi, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w1 (by norm_num))
  · have key : ∀ j ∈ (range (m + 1)).filter (fun j : ℕ => (j : ℝ) < z - P.et * P.t),
        P.W m D j ≤ P.W m D z * Real.exp (-(P.h / K * (P.et * P.t))) := fun j hj => by
      have hj := (mem_filter.1 hj).2
      refine (wf.decay (Nat.cast_nonneg j) (by linarith) hz6).2.trans ?_
      gcongr; linarith
    refine (sum_le_card_nsmul _ _ _ key).trans ?_
    rw [nsmul_eq_mul]
    have c : (((range (m + 1)).filter (fun j : ℕ => (j : ℝ) < z - P.et * P.t)).card : ℝ) ≤ 2 * P.w := by
      by_cases hc : ((range (m + 1)).filter (fun j : ℕ => (j : ℝ) < z - P.et * P.t)) = ∅
      · rw [hc]; simp; positivity
      · have : ((range (m + 1)).filter (fun j : ℕ => (j : ℝ) < z - P.et * P.t)).card ≤ m := by
          have sub : ((range (m + 1)).filter (fun j : ℕ => (j : ℝ) < z - P.et * P.t)) ⊆ range m := fun j hj => by
            obtain ⟨a, b⟩ := mem_filter.1 hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 a) with h | h
            · exact mem_range.2 h
            · exfalso
              have va := (abs_le.1 (wf.va z hz6).1).2
              have m0 : (0:ℝ) < m := by linarith [wf.m2]
              have kk : K * (P.et * P.h) ≤ P.h := by
                calc _ = K * P.et * P.h := by ring
                  _ ≤ 1 * P.h := by gcongr; exact sm.Ke
                  _ = _ := one_mul _
              have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
              have : z / m ≤ 1 := by linarith
              rw [div_le_one m0] at this
              rw [h] at b; linarith
          simpa using card_le_card sub
        exact le_trans (by exact_mod_cast this) wf.m3
    have rs := (rank_small F d2).1.trans (rank_small F d2).2
    calc _ ≤ 2 * P.w * (P.W m D z * Real.exp (-(P.h / K * (P.et * P.t)))) := by gcongr
      _ = 2 * P.w * Real.exp (-(P.h / K * (P.et * P.t))) * P.W m D z := by ring
      _ ≤ _ := by gcongr
  · rw [pfe.deriv, mul_div_assoc, div_self W0.ne', mul_one]
    refine s3.trans (by gcongr)
  · have e : P.L * P.F m D z / P.W m D z - 1 = (Φ * SS0 - 1) + (P.L - Φ) * SS0 := by rw [FW]; field_simp; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have v0 := wf.v0 z hz6
    have x1 : |P.L - Φ| ≤ (C₁ + K) * (P.et * P.h) := by
      have e : P.L - Φ = (P.L - 2 * P.h / P.v) - (Φ - 2 * P.h / (1 / r * (1 - 1 / r))) := by rw [Dat.v]; ring
      rw [e]; refine (abs_sub _ _).trans ?_
      have : P.h ^ 2 ≤ P.et * P.h := by rw [sq]; gcongr
      calc _ ≤ C₁ * P.h ^ 2 + K * (P.et * P.h) := add_le_add hL v0
        _ ≤ C₁ * (P.et * P.h) + K * (P.et * P.h) := by gcongr
        _ = _ := by ring
    have S0 : 0 < SS0 := by linarith
    rw [abs_mul, abs_of_pos S0]
    calc _ ≤ M * (K * P.et) + (C₁ + K) * (P.et * P.h) * (M / P.h) := by
          refine add_le_add (s4.trans (by gcongr)) (by gcongr)
      _ = (M * K + (C₁ + K) * M) * P.et := by field_simp
      _ ≤ _ := by gcongr
  · obtain ⟨p0, -, d2'⟩ := wf.S.dlog_lat mz
    have fl : (fun y => Real.log (P.F m D y)) = fun y => Real.log (lat P.t (P.W m D) y) := rfl
    rw [fl, d2'.deriv]
    have S0 : 1 / (2 * K * P.h) ≤ SS0 := by
      have hi := wf.S.hi _ mz'
      have lo := wf.S.lo _ mz'
      have s4 := (abs_le.1 s4).1
      have : M * er P.h P.w ≤ 1 / 2 := by
        calc M * er P.h P.w ≤ M * (K * P.et) := by gcongr
          _ ≤ M * (K * δ) := by gcongr; exact F.B.ed
          _ = 1 / (4 * K ^ 2) * (4 * K ^ 3 * M * δ) := by field_simp
          _ ≤ 1 / (4 * K ^ 2) * 1 := by gcongr
          _ ≤ 1 / 2 := by
            rw [mul_one]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      rw [div_le_iff₀ (by positivity)]
      have : Φ * SS0 ≤ K * P.h * SS0 := by gcongr
      linarith
    obtain ⟨g1, g2⟩ := wf.S.log_conc mz (V := 1 / (2 * K * P.w)) (by positivity) (s5.trans (by
      calc _ ≤ M * (K * P.et) * (1 / P.w) / P.h := by gcongr
        _ ≤ M * (K * δ) * (1 / P.w) / P.h := by gcongr; exact F.B.ed
        _ = (4 * K ^ 3 * M * δ) * (1 / (2 * K * P.w) * (1 / (2 * K * P.h))) := by field_simp; ring
        _ ≤ 1 * (1 / (2 * K * P.w) * (1 / (2 * K * P.h))) := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr))
    refine ⟨d2'.differentiableAt, le_trans ?_ g1, g2.trans (by gcongr; linarith)⟩
    have e : 1 / (K * P.w) - 1 / (2 * K * P.w) = 1 / (2 * K * P.w) := by field_simp; ring
    rw [e]; gcongr

/-- logarithms close -/
theorem log_close {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) : |Real.log x - Real.log y| ≤ |x - y| / c := by
  have key : ∀ u v : ℝ, c ≤ u → c ≤ v → u ≤ v → Real.log v - Real.log u ≤ (v - u) / c := fun u v hu hv h => by
    have u0 : 0 < u := by linarith
    have v0 : 0 < v := by linarith
    rw [← Real.log_div v0.ne' u0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : v / u - 1 = (v - u) / u := by field_simp
    rw [this]; gcongr
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.log_le_log (by linarith) h]), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key _ _ hx hy h
  · rw [abs_of_nonneg (by linarith [Real.log_le_log (by linarith) h]), abs_of_nonneg (by linarith)]
    exact key _ _ hy hx h

section
variable {r : ℕ} {K : ℝ} {P : Dat r}

/-- one label more, same rank -/
theorem near_m {m : ℕ} {D z : ℝ} (wf : WF K P m D) (wf' : WF K P (m + 1) D) (hz : |z - P.x m| ≤ 5 * P.et * P.t) :
    |Real.log (P.W (m + 1) D z) - Real.log (P.W m D z)| ≤ (4 * K + 4) * P.h := by
  have sm := wf.sm
  have h0 := sm.h0; have w0 := sm.w0
  have eb := wf.eb
  have q0 : (0:ℝ) < 1 / r := by have := sm.r3; positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
  have hz6 : |z - P.x m| ≤ 6 * P.et * P.t := hz.trans (by linarith)
  have hz6' : |z - P.x (m + 1)| ≤ 6 * P.et * P.t := by
    have := abs_le.1 hz; rw [x_succ, abs_le]; constructor <;> linarith
  have W0 := wf.S.pos _ (wf.S.mem_z (wf.mem z hz6))
  have W1 := wf'.S.pos _ (wf'.S.mem_z (wf'.mem z hz6'))
  obtain ⟨-, a, b⟩ := wf.wide z (wf.S.mem_z (wf.mem z hz6))
  obtain ⟨-, a', -⟩ := wf'.wide z (wf'.S.mem_z (wf'.mem z hz6'))
  have hd := W_down P wf.mn D z
  rw [← wf.cN] at hd
  have ea : z / ((m:ℝ) + 1) = z / (m + 1 : ℕ) := by push_cast; rfl
  rw [ea] at hd
  have a' := abs_le.1 a'; have b := abs_le.1 b
  have Kh := sm.Kh
  set u := 1 - (D - z) / ((P.n - m : ℕ) : ℝ) with hu
  set v := 1 - z / (m + 1 : ℕ) with hv
  have u1 : 1 / 2 ≤ u := by linarith
  have v1 : 1 / 2 ≤ v := by linarith
  have l := congrArg Real.log hd
  rw [Real.log_mul W0.ne' (by linarith), Real.log_mul W1.ne' (by linarith)] at l
  have e : Real.log (P.W (m + 1) D z) - Real.log (P.W m D z) = Real.log u - Real.log v := by linarith
  rw [e]; refine (log_close (by norm_num : (0:ℝ) < 1 / 2) u1 v1).trans ?_
  have : |u - v| ≤ 2 * K * P.h := by rw [abs_le]; constructor <;> linarith
  rw [div_le_iff₀ (by norm_num)]; linarith

/-- `D` raised by at most `h`, same width and rank -/
theorem near_D {m : ℕ} {D D' z : ℝ} (wf : WF K P m D) (wf' : WF K P m D') (hD : D ≤ D') (hz : |z - P.x m| ≤ 6 * P.et * P.t) :
    |Real.log (P.W m D' z) - Real.log (P.W m D z)| ≤ (6 * r + 2) * (D' - D) := by
  have sm := wf.sm
  have h0 := sm.h0; have w0 := sm.w0
  have r3 := sm.r3
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
  obtain ⟨⟨p1, p2, -, -⟩, -, b⟩ := wf.wide z (wf.S.mem_z (wf.mem z hz))
  obtain ⟨-, -, b'⟩ := wf'.wide z (wf'.S.mem_z (wf'.mem z hz))
  have N2 := wf.N2
  set N : ℕ := P.n - m
  have w6 := sm.w6
  have N3 : 3 * r ≤ (N:ℝ) := by
    have : 6 * r ≤ P.w := by
      have := mul_le_mul_of_nonneg_left w6 (by positivity : (0:ℝ) ≤ r)
      have e : (r:ℝ) * (1 / r * P.w) = P.w := by field_simp
      linarith
    linarith
  have N0 : (0:ℝ) < N := by linarith
  have b := (abs_le.1 (b.trans sm.Kh)).1; have b' := (abs_le.1 (b'.trans sm.Kh)).2
  have x1 : (1 / (2 * r)) * N ≤ D - z := by
    have : 1 / (2 * (r:ℝ)) ≤ (D - z) / N := by
      have : 1 / (2 * (r:ℝ)) = 1 / r / 2 := by field_simp
      linarith
    rwa [le_div_iff₀ N0] at this
  have x2 : D' - z ≤ 1 / 2 * N := by
    have : (D' - z) / N ≤ 1 / 2 := by linarith
    rwa [div_le_iff₀ N0] at this
  set a := 1 / (2 * (r:ℝ)) * N with ha
  have a1 : 1 ≤ a := by rw [ha, one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have bd : ∀ x ∈ Set.Icc (D - z) (D' - z), 0 < x + 1 ∧ 0 < (N:ℝ) - x + 1 ∧ |psi (N - x + 1) - psi (x + 1)| ≤ 6 * r + 2 := fun x hx => by
    have aN : a ≤ 1 / 2 * N := by linarith
    have u1 : a ≤ x + 1 := by linarith [hx.1]
    have u2 : a ≤ N - x + 1 := by linarith [hx.2]
    have u3 : x + 1 ≤ N + 1 := by linarith [hx.2]
    have u4 : N - x + 1 ≤ N + 1 := by linarith [hx.1]
    refine ⟨by linarith, by linarith, ?_⟩
    have g : ∀ u v : ℝ, a ≤ u → u ≤ N + 1 → a ≤ v → psi u - psi v ≤ 6 * r + 2 := fun u v hu hu' hv => by
      have u0 : 0 < u := by linarith
      have v0 : 0 < v := by linarith
      have a0 : 0 < a := by linarith
      have l1 := psi_le_log u0; have l2 := log_le_psi v0
      have l3 : Real.log u - Real.log v ≤ u / v := by
        rw [← Real.log_div u0.ne' v0.ne']
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have l4 : u / v ≤ (N + 1) / a := by gcongr
      have l5 : (N + 1) / a ≤ 6 * r := by
        rw [div_le_iff₀ a0, ha]
        have : 6 * r * (1 / (2 * r) * N) = 3 * (N:ℝ) := by field_simp; norm_num
        rw [this]; linarith
      have l6 : 1 / v ≤ 1 := by rw [div_le_one v0]; linarith
      linarith
    rw [abs_le]
    constructor
    · linarith [g _ _ u1 u3 u2]
    · exact g _ _ u2 u4 u1
  have dl : ∀ x ∈ Set.Icc (D - z) (D' - z), HasDerivWithinAt (fun x => Real.log (gb N x)) (psi (N - x + 1) - psi (x + 1)) (Set.Icc (D - z) (D' - z)) x :=
    fun x hx => by
      obtain ⟨u1, u2, -⟩ := bd x hx
      have := (dgb u1 u2).log (gb_pos u1 u2).ne'
      rw [mul_div_cancel_left₀ _ (gb_pos u1 u2).ne'] at this
      exact this.hasDerivWithinAt
  have key := (convex_Icc (D - z) (D' - z)).norm_image_sub_le_of_norm_hasDerivWithin_le dl (C := 6 * r + 2)
    (fun x hx => by rw [Real.norm_eq_abs]; exact (bd x hx).2.2) (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show D' - z - (D - z) = D' - D by ring, abs_of_nonneg (by linarith : 0 ≤ D' - D)] at key
  have g0 : 0 < gb m z := gb_pos p1 p2
  obtain ⟨u1, u2, -⟩ := bd _ (Set.left_mem_Icc.2 (by linarith)); obtain ⟨u3, u4, -⟩ := bd _ (Set.right_mem_Icc.2 (by linarith))
  rw [Dat.W, Dat.W, Real.log_mul g0.ne' (gb_pos u3 u4).ne', Real.log_mul g0.ne' (gb_pos u1 u2).ne', add_sub_add_left_eq_sub]
  exact key
end

theorem W_near (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ m m' D D', P.Win m D → P.Win m' D' →
    (m' = m ∨ m' = m + 1 ∨ m = m' + 1) → D ≤ D' → D' ≤ D + P.h → ∀ z z', P.Rk m z → |z' - z| ≤ 3 →
    |P.W m' D' z' / P.W m D z - 1| ≤ C * P.et := by
  obtain ⟨C₀, K, E, hC₀, hK, hE, HF⟩ := fac_ev r
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * K + (6 * r + 2) + (4 * K + 4) := ⟨_, rfl⟩
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have A1 : 1 ≤ A := by rw [hA]; linarith
  have A0 : 0 < A := by linarith
  refine ⟨2 * A, by linarith, (HF (min (1 / 2000) (1 / A)) (by simp only [lt_min_iff]; exact ⟨by norm_num, by positivity⟩)).imp fun P F => ?_⟩
  intro m m' D D' hW hW' hm hD hD' z z' hz hzz
  have hδ : min (1 / 2000) (1 / A) ≤ 1 / 2000 := min_le_left _ _
  have wf := F.wf (F.win0 hδ hW)
  have wf' := F.wf (F.win0 hδ hW')
  have sm := wf.sm
  have h0 := sm.h0; have e0 := sm.e0; have he := sm.he
  have eb := wf.eb
  have hWm : P.Win m' D := ⟨hW'.1, hW.2⟩
  have wfm := F.wf (F.win0 hδ hWm)
  have hz : |z - P.x m| ≤ 2 * P.et * P.t := hz
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) sm.r3
  have q0 : (0:ℝ) < 1 / r := by have := sm.r3; positivity
  have hzm : |z - P.x m'| ≤ 3 * P.et * P.t := by
    have a := abs_le.1 hz
    rcases hm with rfl | rfl | rfl
    · linarith
    · rw [x_succ, abs_le]; constructor <;> linarith
    · rw [x_succ] at a; rw [abs_le]; constructor <;> linarith
  have hz' : |z' - P.x m'| ≤ 5 * P.et * P.t := by
    have a := abs_le.1 hzm; have b := abs_le.1 hzz
    rw [abs_le]; constructor <;> linarith
  have a1 := near_D wfm wf' hD (hzm.trans (by linarith))
  have a1 : |Real.log (P.W m' D' z) - Real.log (P.W m' D z)| ≤ (6 * r + 2) * P.h := a1.trans (by gcongr; linarith)
  have a2 : |Real.log (P.W m' D z) - Real.log (P.W m D z)| ≤ (4 * K + 4) * P.h := by
    rcases hm with rfl | rfl | rfl
    · rw [sub_self, abs_zero]; positivity
    · exact near_m wf wfm (hz.trans (by linarith))
    · rw [abs_sub_comm]; exact near_m wfm wf (hzm.trans (by linarith))
  have i1 := wf'.S.mem_z (wf'.mem z (hzm.trans (by linarith))); have i2 := wf'.S.mem_z (wf'.mem z' (hz'.trans (by linarith)))
  have a3 : |Real.log (P.W m' D' z') - Real.log (P.W m' D' z)| ≤ 3 * K * P.h := by
    have g : ∀ x y, x ∈ Set.Ioo (P.x m' - 3 * P.t) (P.x m' + P.t / (16 * r)) → y ∈ Set.Ioo (P.x m' - 3 * P.t) (P.x m' + P.t / (16 * r)) → x ≤ y →
        |Real.log (P.W m' D' y) - Real.log (P.W m' D' x)| ≤ K * P.h * (y - x) := fun x y hx hy hxy =>
      wf'.S.mvt (fun u hu => wf'.S.dlog hu) hx hy (fun u hu => by
        have hu : u ∈ Set.Ioo (P.x m' - 3 * P.t) (P.x m' + P.t / (16 * r)) := ⟨by linarith [hx.1, hu.1], by linarith [hy.2, hu.2]⟩
        have l := wf'.S.lo u hu; have : 0 ≤ P.h / K := by positivity
        rw [abs_of_nonneg (by linarith)]; exact wf'.S.hi u hu) hxy
    have b := abs_le.1 hzz
    have Kh : 0 ≤ K * P.h := by positivity
    rcases le_total z z' with h | h
    · refine (g z z' i1 i2 h).trans ?_
      have := mul_le_mul_of_nonneg_left (by linarith : z' - z ≤ 3) Kh; linarith
    · rw [abs_sub_comm]; refine (g z' z i2 i1 h).trans ?_
      have := mul_le_mul_of_nonneg_left (by linarith : z - z' ≤ 3) Kh; linarith
  have W0 := wf.S.pos _ (wf.S.mem_z (wf.mem z (hz.trans (by linarith))))
  have W1 := wf'.S.pos _ i2
  set u := Real.log (P.W m' D' z') - Real.log (P.W m D z) with hu
  have ub : |u| ≤ A * P.h := by
    have e : u = (Real.log (P.W m' D' z') - Real.log (P.W m' D' z)) + (Real.log (P.W m' D' z) - Real.log (P.W m' D z))
      + (Real.log (P.W m' D z) - Real.log (P.W m D z)) := by rw [hu]; ring
    rw [e]; refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [hA]; linarith
  have Ae : A * P.h ≤ 1 := by
    calc A * P.h ≤ A * (1 / A) := by gcongr; exact he.trans (F.B.ed.trans (min_le_right _ _))
      _ = 1 := by field_simp
  have eq : P.W m' D' z' / P.W m D z = Real.exp u := by rw [hu, Real.exp_sub, Real.exp_log W1, Real.exp_log W0]
  rw [eq]
  have := Real.abs_exp_sub_one_le (x := u) (ub.trans Ae)
  calc _ ≤ 2 * |u| := this
    _ ≤ 2 * (A * P.et) := by gcongr; exact ub.trans (by gcongr)
    _ = _ := by ring
end Corner
