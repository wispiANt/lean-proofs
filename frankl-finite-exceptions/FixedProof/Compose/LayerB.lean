module

public import FixedProof.Compose.Layer

@[expose] public section

/-! One layer of a row with a fixed start, final form. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N N' r : ℕ}

/-- the mean of `H` given the score `y` of row `i`, the other scores normal with the prescribed total: iterated one-dimensional means -/
noncomputable def bar (hr : 0 < r) (i : Fin r) (Q : ℝ) (H : (Fin r → ℝ) → ℝ) (y : ℝ) : ℝ :=
  GG (wo i hr) r Q H (r - 2) (y • dirr (wo i hr) r 0)

theorem bar_le {hr : 0 < r} {i : Fin r} {Q C : ℝ} {H : (Fin r → ℝ) → ℝ} {n : ℕ} (hH : Bw n H C) (y : ℝ) : |bar hr i Q H y| ≤ C := (GG_bw hH _).le _

/-- a row and its positions `D` for one layer, `Ds` at the centre: `n` positions differ -/
structure Lay (ρ : Fin N → Fin r) (i : Fin r) (D Ds : Finset (Fin N)) (p e₀ n : ℝ) : Prop where
  fib : ∀ j, |((univ.filter fun q => ρ q = j).card : ℝ) - N / r| ≤ e₀ * N
  e1 : 1 ≤ e₀ * N
  h1 : p * N ≤ D.card
  h2 : p * N ≤ Dᶜ.card
  W : ∃ W : Finset (Fin N), (W.card : ℝ) ≤ n ∧ (∀ q ∉ W, (q ∈ D ↔ ρ q = i)) ∧ ∀ q ∉ W, (q ∈ D ↔ q ∈ Ds)

/-- the constant of a layer -/
noncomputable def kl (r : ℕ) (A s p : ℝ) : ℝ := 11000 * r ^ 4 * (1 + A) ^ 2 * (1 + s) / p

set_option maxHeartbeats 1000000 in
/-- one layer of a row -/
theorem layer {d : Fin N → ℝ} {d' : Fin N' → ℝ} {A s Q R p e₀ n C : ℝ} (L : Lab d d' A s Q R) (hr3 : 3 ≤ r) (hr : 0 < r) {i : Fin r} {ρ : Fin N → Fin r} {ρ' : Fin N' → Fin r}
    (hp : 0 < p) (hp1 : p ≤ 1) (he : e₀ ≤ 1 / (16 * r ^ 2)) {D Ds : Finset (Fin N)} {D' Ds' : Finset (Fin N')} (l : Lay ρ i D Ds p e₀ n) (l' : Lay ρ' i D' Ds' p e₀ n)
    {H : (Fin r → ℝ) → ℝ} (hH : Bw 3 H C) (V : Finset (Fin N) → Finset (Fin N') → ℝ) :
    |Av fun π π' => V (π • D) (π' • D') * (H (x2 d d' (fun q => ev (ρ q)) (fun q => ev (ρ' q)) π π') - bar hr i Q H (sc d (π • Ds) + sc d' (π' • Ds')))| ≤
      C * kl r A s p * (n * (2 / R ^ 2) + (2 / R + e₀) * (√Q + Q)) * m4 fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') := by
  classical
  have C0 := hH.C0
  have A0 := L.A0; have s0 := L.s0; have Q0 := L.Q0; have Q1 := L.q1
  have R0 := L.R0
  have N0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) L.hN
  have N0' : (0 : ℝ) < N' := lt_of_lt_of_le (by positivity) L.hN'
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have r0 : (0 : ℝ) < r := by linarith
  have e00 : 0 ≤ e₀ := by by_contra h; push Not at h; have := l.e1; nlinarith
  obtain ⟨W, cW, W1, W2⟩ := l.W
  obtain ⟨W', cW', W1', W2'⟩ := l'.W
  have n0 : 0 ≤ n := le_trans (by positivity) cW
  set T := m4 fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') with hT
  have T0 : 0 ≤ T := m4_nonneg _
  set y : ℝ := n * (2 / R ^ 2) with hy
  have y0 : 0 ≤ y := by positivity
  set k := (1 + A) ^ 2 * (1 + s) / p with hk
  have k1 : 1 ≤ k := by
    rw [hk, one_le_div hp]
    have : (1 : ℝ) ≤ (1 + A) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hkl : kl r A s p = 11000 * r ^ 4 * k := by unfold kl; rw [hk]; ring
  have r4 : (r : ℝ) ^ 2 * 9 ≤ r ^ 4 := by nlinarith [mul_nonneg (sq_nonneg (r : ℝ)) (show (0 : ℝ) ≤ r ^ 2 - 9 by nlinarith)]
  have r44 : (81 : ℝ) ≤ r ^ 4 := by nlinarith
  set z := √Q + Q with hz
  have z0 : 0 ≤ z := by have := Real.sqrt_nonneg Q; positivity
  have z2 : z ≤ (1 + A) ^ 2 := by have : √Q ≤ A := Real.sqrt_le_iff.mpr ⟨A0, Q1⟩
                                  nlinarith
  set g := 2 / R + e₀ with hg
  have g0 : 0 ≤ g := by positivity
  have yN : n / N + n / N' ≤ y := by
    have i1 : n / N ≤ n / R ^ 2 := div_le_div_of_nonneg_left n0 (by positivity) L.hN
    have i2 : n / N' ≤ n / R ^ 2 := div_le_div_of_nonneg_left n0 (by positivity) L.hN'
    rw [hy, show n * (2 / R ^ 2) = n / R ^ 2 + n / R ^ 2 by ring]; linarith
  set e := r * (e₀ + y) with hed
  have ey : e = r * e₀ + r * y := by rw [hed]; ring
  by_cases hbig : 1 / (8 * r) < e
  · -- few layers are so far from the centre
    have h1 : 1 / (16 * r) ≤ r * y := by
      have : r * e₀ ≤ 1 / (16 * r) := by
        calc r * e₀ ≤ r * (1 / (16 * r ^ 2)) := by gcongr
          _ = 1 / (16 * r) := by field_simp
      have h2 : 1 / (8 * (r : ℝ)) = 1 / (16 * r) + 1 / (16 * r) := by field_simp; norm_num
      linarith
    have h2 : 1 ≤ 16 * r ^ 2 * y := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    refine (Av_abs _).trans ((Av_mono (g := fun π π' => 2 * C * |V (π • D) (π' • D')|) fun π π' => ?_).trans ?_)
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((asl (hH.le _) (bar_le hH _)).trans_eq (by ring)) (abs_nonneg _)
    · rw [Av_mul]
      refine (mul_le_mul_of_nonneg_left (Av_one _) (by positivity)).trans ?_
      rw [← hT]
      refine mul_le_mul_of_nonneg_right ?_ T0
      rw [hkl]
      calc 2 * C ≤ 2 * C * (16 * r ^ 2 * y) := le_mul_of_one_le_right (by positivity) h2
        _ = C * (32 * r ^ 2) * y := by ring
        _ ≤ C * (11000 * r ^ 4 * k) * (y + g * z) := by
            have : 32 * (r : ℝ) ^ 2 ≤ 11000 * r ^ 4 * k := by
              have : (11000 : ℝ) * r ^ 4 * 1 ≤ 11000 * r ^ 4 * k := by gcongr
              linarith
            gcongr
            exact le_add_of_nonneg_right (by positivity)
  push Not at hbig
  set lab := lb i hr ρ D with hlab
  set lab' := lb i hr ρ' D' with hlab'
  have hl : ∀ q, lab q < r := lb_lt hr3 i hr ρ D
  have hl' : ∀ q, lab' q < r := lb_lt hr3 i hr ρ' D'
  set w := wo i hr with hw
  have wn : ∀ j, ‖w j‖ ≤ 1 := fun j => by rw [hw]; unfold wo; split
                                          · exact ev_norm _
                                          · simp
  have cA : ∀ k < r, |((Ak lab k).card : ℝ) - N / r| ≤ (e₀ + n / N) * N := fun k hk => by
    refine (lb_card i hr ρ D W1 l.fib hk).trans ?_
    rw [add_mul, div_mul_cancel₀ _ N0.ne']; linarith
  have cA' : ∀ k < r, |((Ak lab' k).card : ℝ) - N' / r| ≤ (e₀ + n / N') * N' := fun k hk => by
    refine (lb_card i hr ρ' D' W1' l'.fib hk).trans ?_
    rw [add_mul, div_mul_cancel₀ _ N0'.ne']; linarith
  have w1 : 0 ≤ n / N := by positivity
  have w2 : 0 ≤ n / N' := by positivity
  have ee : e₀ + n / N + n / N' ≤ e := le_trans (by linarith) (le_mul_of_one_le_left (show (0 : ℝ) ≤ e₀ + y by positivity) (by linarith))
  have e0 : 0 ≤ e := by positivity
  -- the other rows
  have a0 : 0 ≤ A / R := by positivity
  have H1 := hyb (d := d) (d' := d') (lab := lab) (lab' := lab') hr3 L.c L.c' a0 L.b L.b' L.q e0 hbig (l.e1.trans (mul_le_mul_of_nonneg_right (by linarith) N0.le))
    (l'.e1.trans (mul_le_mul_of_nonneg_right (by linarith) N0'.le)) hl hl'
    (fun k hk => (Uk_card hr cA hk).trans (by rw [← mul_assoc, hed]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) r0.le) N0.le)) (fun k hk => (cA k hk).trans (mul_le_mul_of_nonneg_right (by linarith) N0.le))
    (fun k hk => (Uk_card hr cA' hk).trans (by rw [← mul_assoc, hed]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) r0.le) N0'.le)) (fun k hk => (cA' k hk).trans (mul_le_mul_of_nonneg_right (by linarith) N0'.le))
    (fun k hk => wo_dir hr3 i hr hk) hH V
  rw [Ak_zero, Ak_zero] at H1
  -- positions given to other rows
  have H2 := reas2 (κ := fun q => ev (ρ q)) (κ₁ := fun q => w (lab q)) (κ' := fun q => ev (ρ' q)) (κ₁' := fun q => w (lab' q)) L hp hp1 (fun q => ev_norm _) (fun q => wn _)
    (fun q => ev_norm _) (fun q => wn _) hH l.h1 l.h2 l'.h1 l'.h2 (W := W) (W' := W') (fun q hq => (lb_dir i hr ρ D (W1 q hq)).symm) (fun q hq => (lb_dir i hr ρ' D' (W1' q hq)).symm) cW cW' V
  -- the score of the row
  have n1 : ‖dirr w r 0‖ ≤ 1 := wo_dir hr3 i hr (by omega)
  have nd : ∀ (P : Prop) [Decidable P], ‖(if P then dirr w r 0 else 0 : Fin r → ℝ)‖ ≤ 1 := by
    intro P _
    split
    · exact n1
    · simp
  have ey2 : ∀ (E : Finset (Fin N)) (E' : Finset (Fin N')) (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')),
      x2 d d' (fun q => if q ∈ E then dirr w r 0 else 0) (fun q => if q ∈ E' then dirr w r 0 else 0) π π' = (sc d (π • E) + sc d' (π' • E')) • dirr w r 0 := fun E E' π π' => by
    unfold x2 xs
    simp only [smul_ite, smul_zero, sum_ite_mem, univ_inter]
    rw [← sum_smul, ← sum_smul, ← sc_smul, ← sc_smul, zero_add, ← add_smul, add_comm]
  have H3 := reas2 (κ := fun q => if q ∈ Ds then dirr w r 0 else 0) (κ₁ := fun q => if q ∈ D then dirr w r 0 else 0) (κ' := fun q => if q ∈ Ds' then dirr w r 0 else 0)
    (κ₁' := fun q => if q ∈ D' then dirr w r 0 else 0) L hp hp1 (fun q => nd _) (fun q => nd _) (fun q => nd _) (fun q => nd _) (GG_bw (w := w) (r := r) (Q := Q) hH (r - 2)) l.h1 l.h2 l'.h1 l'.h2
    (W := W) (W' := W') (fun q hq => if_congr (W2 q hq).symm rfl rfl) (fun q hq => if_congr (W2' q hq).symm rfl rfl) cW cW' V
  simp only [ey2] at H3
  have split : (Av fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') * (H (x2 d d' (fun q => ev (ρ q)) (fun q => ev (ρ' q)) π π') - bar hr i Q H (sc d (π • Ds) + sc d' (π' • Ds')))) =
      -(Av fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') * (H (x2 d d' (fun q => w (lab q)) (fun q => w (lab' q)) π π') - H (x2 d d' (fun q => ev (ρ q)) (fun q => ev (ρ' q)) π π'))) +
      (Av fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') * (H (∑ j ∈ range r, yk d d' lab lab' π π' j • w j) - GG w r Q H (r - 2) (yk d d' lab lab' π π' 0 • dirr w r 0))) +
      Av fun (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) => V (π • D) (π' • D') * (GG w r Q H (r - 2) ((sc d (π • D) + sc d' (π' • D')) • dirr w r 0) - GG w r Q H (r - 2) ((sc d (π • Ds) + sc d' (π' • Ds')) • dirr w r 0)) := by
    rw [← neg_one_mul, ← Av_mul, ← Av_add, ← Av_add]
    congr 1; funext π π'
    rw [x2_lab d d' w hl hl']
    have : yk d d' lab lab' π π' 0 = sc d (π • D) + sc d' (π' • D') := by unfold yk; rw [Ak_zero, Ak_zero]
    rw [this]; unfold bar; ring
  rw [split]
  have H1' := H1.trans (mul_le_mul_of_nonneg_left (Av_sq _) (by positivity))
  rw [← hT] at H1' H2 H3
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le H2) H1')) H3).trans ?_)
  have p2 : n * (60 * (1 + A) ^ 2 * (1 + s) * C * (2 / (p * R ^ 2))) = 60 * C * k * y := by rw [hk, hy]; field_simp
  rw [p2, hkl]
  have b1 : A / R + 16 * r * e ≤ k * (16 * r ^ 2 * g) + 16 * r ^ 2 * y := by
    have x1 : A ≤ k := by
      have : A ≤ (1 + A) ^ 2 * (1 + s) := by nlinarith [mul_nonneg (sq_nonneg (1 + A)) s0]
      rw [hk]; exact this.trans (le_div_self (by positivity) hp hp1)
    have x2 : A / R ≤ k * (2 / R) := by
      rw [show k * (2 / R) = (2 * k) / R by ring]; gcongr; linarith
    have x3 : e₀ ≤ k * e₀ := le_mul_of_one_le_left e00 k1
    have x4 : (1 : ℝ) ≤ 16 * r ^ 2 := by nlinarith
    have x5 : k * (2 / R) ≤ 16 * r ^ 2 * (k * (2 / R)) := le_mul_of_one_le_left (by positivity) x4
    have x6 : 16 * r ^ 2 * e₀ ≤ 16 * r ^ 2 * (k * e₀) := by gcongr
    rw [ey, hg]; linarith
  have b2 : 200 * (r : ℝ) ^ 2 * (A / R + 16 * r * e) * z ≤ k * (3200 * r ^ 4) * (g * z) + 3200 * r ^ 4 * y * (1 + A) ^ 2 := by
    calc _ ≤ 200 * (r : ℝ) ^ 2 * (k * (16 * r ^ 2 * g) + 16 * r ^ 2 * y) * z := by gcongr
      _ = k * (3200 * r ^ 4) * (g * z) + 3200 * r ^ 4 * y * z := by ring
      _ ≤ _ := by gcongr
  have b3 : 3200 * (r : ℝ) ^ 4 * y * (1 + A) ^ 2 ≤ k * (3200 * r ^ 4 * y) := by
    have : (1 + A) ^ 2 ≤ k := by
      rw [hk, le_div_iff₀ hp]
      have : (1 + A) ^ 2 * p ≤ (1 + A) ^ 2 * 1 := by gcongr
      nlinarith [mul_nonneg (sq_nonneg (1 + A)) s0]
    rw [mul_comm k]; gcongr
  have b4 : 120 * (k * y) ≤ 600 * r ^ 4 * (k * y) := by gcongr; linarith
  have b5 : 0 ≤ k * r ^ 4 * (g * z) := by positivity
  have tot : 120 * (k * y) + 200 * (r : ℝ) ^ 2 * (A / R + 16 * r * e) * z ≤ 11000 * r ^ 4 * k * (y + g * z) := by
    have b6 : 0 ≤ k * r ^ 4 * y := by positivity
    linarith
  calc _ = C * T * (120 * (k * y) + 200 * (r : ℝ) ^ 2 * (A / R + 16 * r * e) * z) := by ring
    _ ≤ C * T * (11000 * r ^ 4 * k * (y + g * z)) := mul_le_mul_of_nonneg_left tot (by positivity)
    _ = _ := by ring

end Last.Comp
