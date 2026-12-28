module

public import BoundProof.First45.Window

@[expose] public section

open Finset
namespace First45

/-- the numerical conditions -/
structure Nm (γ a B e δ w ℓ Λ : ℝ) (H M I I₁ l₀ Y Q s r : ℕ) : Prop where
  g0 : 0 < γ
  a0 : 0 < a
  B1 : 1 ≤ B
  rB : 2*B+1 ≤ r
  s0 : 0 < s
  hw : 2*(3*(H:ℝ)/γ+1)*r ≤ Q*s
  hY : (Q:ℝ)*s ≤ (Y:ℝ)*r
  se : (s:ℝ) ≤ r*e/2
  M1 : 1 ≤ M
  hM : 2*(Y:ℝ)*(4*(3*(H:ℝ)/γ+1)^2*(2*B+1))/M ≤ w
  l0 : l₀ ≤ I
  hI₁ : 3*(H:ℝ)/γ + M + Y + H ≤ I₁
  hI : I₁ + M ≤ I
  hI2 : 2*(3*(H:ℝ)/γ) ≤ I
  YI : Y ≤ I
  du : 2*(((2*Q+1:ℕ):ℝ)+1)*(3*H/γ + M + Y + H) < r*e/2
  el : Real.exp (-(ℓ*l₀)) ≤ w/2
  eΛ : Λ*e ≤ w
  dw : (6+2*(I:ℝ))*δ ≤ w
  d0 : 0 ≤ δ
  e0 : 0 ≤ e
  w1 : w ≤ 1/7
  l1 : 0 < ℓ

variable {γ a B e δ w ℓ Λ : ℝ} {H M I I₁ l₀ Y Q s r t n N d J : ℕ} {D Kf : Finset (Finset ℕ)}

set_option maxHeartbeats 1000000 in
theorem located (h : Nm γ a B e δ w ℓ Λ H M I I₁ l₀ Y Q s r) (R : Rt a B I δ I r t N d J) (hn : N + t = n) (F : Fam r t n d D)
    (hD : (model n d (N-r*J) J).card ≤ D.card) (hWD : Wt r t N d J ≤ D.card) (hK : Kf ⊆ D)
    (hcl : ∀ X ∈ Kf, ∃ j : ℕ, |(j:ℝ) - J| ≤ 3*H/γ ∧ Cl γ r n N d H j X)
    (hbad : ((D \ Kf).card : ℝ) ≤ w * Wt r t N d J)
    (hWj : ∀ j, r*j ≤ N → j ≤ d → Wt r t N d j ≤ 2*(3*H/γ+1) * Wt r t N d J)
    (hL1 : ℓ ≤ Real.log (rE r N d J / rA r t J)) (hL2 : Real.log (rE r N d J / rA r t J) ≤ Λ) {y : ℝ} (hy : 0 < y) :
    ∃ G : ℝ, 0 ≤ G ∧ a*ℓ^2/2*G ≤ 7*w ∧ ∃ K : ℕ, (K:ℝ) ≤ J + Y + (e + 2*G + y) ∧ (J:ℝ) - Y - 1 ≤ K ∧
      ((D \ model n d (N-r*K) K).card : ℝ) ≤
        (2*w + 2*G*(4*(3*(H:ℝ)/γ+1)^2*(2*B+1))/y + (e + 2*G + y)*(4*(3*(H:ℝ)/γ+1)^2*(2*B+1))) * Wt r t N d J := by
  classical
  have R0 := R.toRt0
  have hr := R0.r1
  have g0 := h.g0; have a0 := h.a0; have B1 := h.B1; have l1 := h.l1; have d0 := h.d0; have e0 := h.e0
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have hJN : r*J ≤ N := (Nat.mul_le_mul_left r (by omega)).trans R0.JN
  have hJ1 := R0.J1; have hYI := h.YI
  set V := 3*(H:ℝ)/γ+1 with hV
  have V1 : 1 ≤ V := by have : 0 ≤ 3*(H:ℝ)/γ := by positivity
                        linarith
  set W := Wt r t N d J with hWd
  set q := 4*V^2*(2*B+1) with hq
  have q0 : 0 ≤ q := by positivity
  have hQs : Q*s ≤ Y*r := by exact_mod_cast h.hY
  have hYr : Y*r ≤ r*(J+I+1) - r*J := by
    have : r*(J+I+1) = r*J + r*(I+1) := by ring
    rw [this, Nat.add_sub_cancel_left, mul_comm]; exact Nat.mul_le_mul_left r (by omega)
  have hs : Q*s ≤ N - r*J := by have := R0.JN; omega
  have hs' : N - r*J + Q*s ≤ n := by
    have : Y*r ≤ r*J := by rw [mul_comm]; exact Nat.mul_le_mul_left r (by omega)
    omega
  have hW0 : 0 ≤ W := Wt_nonneg
  have nb : ∀ j : ℕ, |(j:ℝ) - J| ≤ 3*H/γ → r*j < N ∧ j ≤ d ∧ d - j ≤ N - r*j ∧ (r:ℝ)*((d:ℝ)-j) ≤ (2*B+1)*(N-r*j) :=
    fun j hj => nbr R0 B1 h.rB h.hI2 hj
  have hWpos : 0 < W := by
    have := nb J (by rw [sub_self, abs_zero]; positivity)
    exact Wt_pos hr this.2.2.1
  -- few members contain a given label
  have hcnt0 : ∀ i, ((Kf.filter fun X => i ∈ X).card : ℝ) ≤ q*W/r := by
    intro i
    refine (label_count (d := d) (J := J) (ρ := 3*H/γ) (B' := 2*B+1) (S := 2*V*W) hr hn (by positivity) (by linarith) (by positivity) Kf ?_ ?_ i).trans ?_
    · intro X hX
      obtain ⟨j, h1, h2⟩ := hcl X hX
      exact ⟨j, h1, h2.mem⟩
    · intro j hj
      obtain ⟨x1, x2, x3, x4⟩ := nb j hj
      exact ⟨x1, x2, x3, hWj j x1.le x2, x4⟩
    · have e1 : 2*(3*(H:ℝ)/γ)+1 ≤ 2*V := by linarith
      calc _ ≤ 2*V*((2*B+1)/r*(2*V*W)) := mul_le_mul_of_nonneg_right e1 (by positivity)
        _ = _ := by rw [hq]; ring
  -- drop the members with many labels in the window
  set Kg := Kf.filter fun X => ∑ c : Fin (2*Q), (X ∩ cell (N-r*J) s Q c).card ≤ M with hKg
  have hKgK : Kg ⊆ Kf := filter_subset _ _
  have hbad' : ((D \ Kg).card : ℝ) ≤ 2*w*W := by
    have h1 := many_window (Q := Q) (s := s) (P := N-r*J) Kf hr (q := q*W) (by positivity) h.M1 h.hY hcnt0
    have h2 : 2*(Y:ℝ)*(q*W)/M ≤ w*W := by
      have := mul_le_mul_of_nonneg_right h.hM hW0
      refine le_trans (le_of_eq ?_) this; ring
    have h3 : D \ Kg ⊆ (D \ Kf) ∪ (Kf \ Kg) := by
      intro X hX
      obtain ⟨x1, x2⟩ := mem_sdiff.mp hX
      by_cases hXf : X ∈ Kf
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hXf, x2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨x1, hXf⟩)
    have h4 : ((D \ Kg).card : ℝ) ≤ (D \ Kf).card + (Kf \ Kg).card := by exact_mod_cast (card_le_card h3).trans (card_union_le _ _)
    linarith
  have hw1 := h.w1
  have hne : Kg.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, sdiff_empty] at hbad'
    nlinarith
  have hUb : ∀ X ∈ Kg, ∀ a ≤ 2*Q, |U r N X (gp (N-r*J) s Q a)| ≤ 3*H/γ + M + Y + H := by
    intro X hX a ha
    obtain ⟨hXf, hXM⟩ := mem_filter.mp hX
    obtain ⟨j, h1, h2⟩ := hcl X hXf
    exact U_grid g0 hr hJN hs hs' h2 h1 h.hw h.hY hXM ha
  obtain ⟨π, p0, p1, p2⟩ := weights (b := 3*H/γ + M + Y + H) (e := e) F hr hn hs h.s0 (hKgK.trans hK) hne hUb (by
    intro X hX h' hh ho
    obtain ⟨j, h1, h2⟩ := hcl X (hKgK hX)
    exact U_out g0 hr hJN hs h2 h1 h.hw hh ho) h.se h.du
  have hYI' : (Y:ℝ)*r ≤ (I:ℝ)*r := by have : (Y:ℝ) ≤ I := by exact_mod_cast hYI
                                      gcongr
  set L := Real.log (rE r N d J / rA r t J) with hL
  have hL0 : 0 < L := l1.trans_le hL1
  have hexp : Real.exp (-(L*l₀)) ≤ w/2 := (Real.exp_le_exp.mpr (by
    have : (0:ℝ) ≤ l₀ := Nat.cast_nonneg _
    nlinarith)).trans h.el
  have hdw := h.dw
  have hw0 : 0 ≤ w := by have := Real.exp_pos (-(L*l₀)); linarith
  have hI0 : (0:ℝ) ≤ I := Nat.cast_nonneg _
  have hIδ : 0 ≤ (I:ℝ)*δ := mul_nonneg hI0 d0
  have en := energy_small (D := D) (Kf := Kg) (u₁ := 2*w) (ε := e) R hn hs hs' (h.hY.trans hYI') hL hL0 h.hI h.l0 p0 p1 hWpos d0 hI0 hD hbad' (by
    intro X hX
    refine ⟨F.sub X (hK (hKgK hX)), F.card X (hK (hKgK hX)), ?_, (mem_filter.mp hX).2, p2 X hX⟩
    have h1 := hUb X hX Q (by omega)
    rw [gp_mid hs] at h1
    have h2 : U r N X (N-r*J) = ((X \ range (N-r*J)).card:ℝ) - J := by
      unfold U; rw [Nat.cast_sub hJN]; push_cast; field_simp; ring
    rw [h2] at h1
    exact h1.trans h.hI₁) (by positivity) (by nlinarith)
  have hG := gg_nonneg (r := r) (s := s) p0 p1
  obtain ⟨K, K1, K2, K3⟩ := one_model (D := D) (Kf := Kg) (ε := e) (y := y) (q := q*W) (Y := Y) hr hs hJN h.hY
    (by exact_mod_cast (by omega : Y ≤ J)) p0 p1 (by positivity) hy e0 (fun X hX => ⟨F.sub X hX, F.card X hX⟩) p2 (by
      intro i
      refine le_trans ?_ (hcnt0 i)
      exact_mod_cast card_le_card (filter_subset_filter _ hKgK))
  refine ⟨gg r s Q π, hG, ?_, K, K1, K2, K3.trans ?_⟩
  · have aA := R0.aA
    have h0 : a*ℓ^2 ≤ rA r t J*L^2 :=
      mul_le_mul aA (pow_le_pow_left₀ l1.le hL1 2) (by positivity) R0.pos.1.le
    have h1 : a*ℓ^2/2*gg r s Q π ≤ rA r t J*L^2/2*gg r s Q π := mul_le_mul_of_nonneg_right (by linarith) hG
    have h2 : L*e ≤ w := (mul_le_mul_of_nonneg_right hL2 e0).trans h.eΛ
    linarith
  · have h1 : 2*gg r s Q π*(q*W)/y = 2*gg r s Q π*q/y*W := by ring
    rw [h1]; linarith

end First45
