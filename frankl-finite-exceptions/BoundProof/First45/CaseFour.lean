module

public import BoundProof.First45.Finish
public import BoundProof.First45.CaseZ

@[expose] public section

open Finset
namespace First45
variable {τ T₁ : ℝ}

theorem rate_log {a B Y δ : ℝ} {C I r t n N d J : ℕ} (h1 : 1 < τ) (a0 : 0 < a) (Rg : Reg τ T₁ C r t n N d) (hJN : r*J < N)
    (R : Rt a B Y δ I r t N d J) : Real.log τ ≤ Real.log (rE r N d J / rA r t J) ∧ Real.log (rE r N d J / rA r t J) ≤ Real.log (B/a) := by
  obtain ⟨p1, p2⟩ := R.pos
  obtain ⟨r0, J0, -, m0, -⟩ := R.facts
  have hA1 : rA r t J ≤ 1 := by
    unfold rA; rw [div_le_one m0]; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have hE : τ ≤ rE r N d J := (Rg.x_ge h1.le hJN).2
  refine ⟨Real.log_le_log (by linarith) ?_, Real.log_le_log (by positivity) ?_⟩
  · rw [le_div_iff₀ p1]; nlinarith
  · exact div_le_div₀ (p2.le.trans R.EB) R.EB a0 R.aA

set_option maxHeartbeats 2000000 in
/-- **Proposition 7.1** in the mirrored setting -/
theorem case_four (h1 : 1 < τ) (hT : 1 ≤ T₁) : ∃ C : ℕ, ∀ r t n N d : ℕ, ∀ D : Finset (Finset ℕ), Reg τ T₁ C r t n N d → Fam r t n d D →
    (∀ j, r*j ≤ N → (model n d (N-r*j) j).card ≤ D.card) → ∃ K, r*K ≤ N ∧ D = model n d (N-r*K) K := by
  obtain ⟨Z, hZ, γ, g0, g1, g2, g3, HL⟩ := localise h1 (by linarith : 0 < T₁)
  obtain ⟨a, B, a0, B1, HR⟩ := rates h1 hT Z
  set α := min (1/4) (min ((τ-1)/2) (1/(2*((Z:ℝ)+2)))) with hα
  have hτ : 0 < τ - 1 := by linarith
  have α0 : 0 < α := by positivity
  have α1 : α ≤ 1/4 := min_le_left _ _
  have α2 : 2*α ≤ τ - 1 := by have := (min_le_right _ _ : α ≤ _).trans (min_le_left _ _); linarith
  have α3 : 2*α*(Z+2) ≤ 1 := by
    have : α ≤ 1/(2*((Z:ℝ)+2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  clear_value α
  obtain ⟨δ₀, δ₀0, r₀, HT⟩ := theoremR α α0 α1
  set ℓ := Real.log τ with hℓ
  have l0 : 0 < ℓ := Real.log_pos h1
  set Λ := max (Real.log (B/a)) 1 with hΛ
  have Λ1 : 1 ≤ Λ := le_max_right _ _
  have Λ2 : Real.log (B/a) ≤ Λ := le_max_left _ _
  clear_value ℓ Λ
  have B0 : 0 < 2*B+1 := by linarith
  set θ := min 1 (δ₀/(96*(2*B+1))) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := min_le_left _ _
  have θ2 : 4*(2*B+1)*θ ≤ δ₀/24 := by
    have : θ ≤ δ₀/(96*(2*B+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  clear_value θ
  set c₁ := a*ℓ^2/2 with hc₁
  have c0 : 0 < c₁ := by positivity
  set ω := min (1/8) (min (δ₀/48) (min (c₁/14) (c₁*θ*δ₀/(1344*(2*B+1))))) with hω
  have ω0 : 0 < ω := by positivity
  have ω1 : ω ≤ 1/8 := min_le_left _ _
  have ω2 : ω ≤ δ₀/48 := (min_le_right _ _).trans (min_le_left _ _)
  have ω3 : ω ≤ c₁/14 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ω4 : 56*(2*B+1)*ω ≤ c₁*θ*(δ₀/24) := by
    have : ω ≤ c₁*θ*δ₀/(1344*(2*B+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  clear_value ω
  obtain ⟨H, C₁, hH1, HL⟩ := HL ω ω0
  set V := 3*(H:ℝ)/γ+1 with hV
  have V1 : 1 ≤ V := by have : 0 ≤ 3*(H:ℝ)/γ := by positivity
                        linarith
  have V0 : 0 < V := by linarith
  set w := ω/V^6 with hw
  have w0 : 0 < w := by positivity
  have wω : w ≤ ω := div_le_self ω0.le (one_le_pow₀ V1)
  set y := θ/V^2 with hy
  have y0 : 0 < y := by positivity
  have y1 : y ≤ 1 := (div_le_self θ0.le (one_le_pow₀ V1)).trans θ1
  set e := min y (w/Λ) with he
  have e0 : 0 < e := by have : 0 < Λ := by linarith
                        positivity
  have e1 : e ≤ y := min_le_left _ _
  have e2 : Λ*e ≤ w := by
    have : e ≤ w/Λ := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this; linarith
  clear_value e
  obtain ⟨q₀, hq₀⟩ := exists_nat_ge (2/e)
  have q0 : 0 < q₀ := by
    have : (0:ℝ) < q₀ := lt_of_lt_of_le (by positivity) hq₀
    exact_mod_cast this
  obtain ⟨Vn, hVn⟩ := exists_nat_ge V
  have hVnp : (0:ℝ) ≤ Vn := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 4*Vn := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4*Vn*q₀ := ⟨_, rfl⟩
  have hYR : (Y:ℝ) = 4*Vn := by rw [hY]; push_cast; ring
  set qh := 4*V^2*(2*B+1) with hqh
  have qh0 : 0 < qh := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (2*(Y:ℝ)*qh/w))
  have M1 : 1 ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have M0 : (0:ℝ) < M := by exact_mod_cast M1
  have M2 : 2*(Y:ℝ)*qh/M ≤ w := by
    have := (le_max_right _ _).trans hM
    rw [div_le_iff₀ w0] at this; rw [div_le_iff₀ M0]; linarith
  obtain ⟨l₀, hl₀⟩ := exists_pow_lt_of_lt_one (show 0 < w/2 by positivity) (show Real.exp (-ℓ) < 1 by rw [Real.exp_lt_one_iff]; linarith)
  have hl₀' : Real.exp (-(ℓ*l₀)) ≤ w/2 := by
    rw [← Real.exp_nat_mul] at hl₀
    rw [show -(ℓ*l₀) = l₀*(-ℓ) by ring]; exact hl₀.le
  obtain ⟨I₁, hI₁⟩ := exists_nat_ge (3*(H:ℝ)/γ + M + Y + H)
  obtain ⟨I, hI⟩ : ∃ I, I = 2*I₁ + M + l₀ + 2*Y + 8 := ⟨_, rfl⟩
  have hI0 : (0:ℝ) ≤ I := Nat.cast_nonneg _
  set δ := w/(6+2*(I:ℝ)) with hδ
  have d0 : 0 < δ := by positivity
  have d1 : (6+2*(I:ℝ))*δ ≤ w := by rw [hδ, mul_div_cancel₀ _ (by positivity)]
  clear_value δ
  obtain ⟨C₂, HR⟩ := HR (2*V) I δ I hI0 d0
  obtain ⟨C₃, hC₃⟩ := exists_nat_ge (max (2*(2*B+1)) (2*(((2*Q+1:ℕ):ℝ)+1)*(3*H/γ + M + Y + H)*2/e))
  have hC₃1 := (le_max_left _ _).trans hC₃
  have hC₃2 := (le_max_right _ _).trans hC₃
  refine ⟨C₁ + C₂ + (C₃+1) + r₀ + 2*q₀ + (Y+3), fun r t n N d D Rg F hD => ?_⟩
  have hrC := Rg.hr
  have hr : 0 < r := by omega
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have hrC₃ : (C₃:ℝ) + 1 ≤ r := by exact_mod_cast (by omega : C₃ + 1 ≤ r)
  have hWD : ∀ j, r*j ≤ N → j ≤ d → Wt r t N d j ≤ D.card := fun j h2 h3 => by
    rw [← Rg.card_rank h2 h3]
    exact_mod_cast (card_le_card fun X hX => by
      obtain ⟨x1, x2, x3⟩ := mem_rk.mp hX
      exact mem_model.mpr ⟨x1, x2, x3.le⟩).trans (hD j h2)
  obtain ⟨J, Kf, hsub, hJZ, ⟨X₀, hX₀, hcJ⟩, hcl, hbad, hW2⟩ := HL r t n N d (Rg.mono (by omega)) D F hWD
  have R := HR r t n N d J (Rg.mono (by omega)) hJZ hcJ.le hcJ.jd hcJ.dP hW2
  obtain ⟨hL1, hL2⟩ := rate_log h1 a0 Rg hcJ.le R
  -- the grid
  obtain ⟨s, hs⟩ : ∃ s, s = r/q₀ := ⟨_, rfl⟩
  have s1 : q₀*s ≤ r := by rw [hs]; exact Nat.mul_div_le _ _
  have s2 : r < q₀*(s+1) := by rw [hs]; exact Nat.lt_mul_div_succ r q0
  have s0 : 0 < s := by rw [hs]; exact Nat.div_pos (by omega) q0
  have s1R : (q₀:ℝ)*s ≤ r := by exact_mod_cast s1
  have s2R : (r:ℝ) ≤ q₀*s + q₀ := by have : r ≤ q₀*s + q₀ := by rw [← Nat.mul_succ]; exact s2.le
                                     exact_mod_cast this
  have s3R : 2*(q₀:ℝ) ≤ r := by exact_mod_cast (by omega : 2*q₀ ≤ r)
  have s4R : (r:ℝ) ≤ 2*(q₀*s) := by linarith
  have hQs : (Q:ℝ)*s = 4*Vn*(q₀*s) := by rw [hQ]; push_cast; ring
  have sR : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have nm : Nm γ a B e δ w ℓ Λ H M I I₁ l₀ Y Q s r := by
    refine ⟨g0, a0, B1, by linarith, s0, ?_, ?_, ?_, M1, M2, by omega, hI₁, by omega, ?_, by omega, ?_, hl₀', e2, d1, d0.le, e0.le, by linarith, l0⟩
    · rw [hQs]
      calc 2*(3*(H:ℝ)/γ+1)*r ≤ 2*Vn*r := by gcongr
        _ ≤ 2*Vn*(2*(q₀*s)) := by gcongr
        _ = _ := by ring
    · rw [hQs, hYR]; gcongr
    · have h2 : 2/e*s ≤ r := (mul_le_mul_of_nonneg_right hq₀ sR).trans s1R
      rw [div_mul_eq_mul_div, div_le_iff₀ e0] at h2; linarith
    · have h2 : (I₁:ℝ)*2 ≤ I := by exact_mod_cast (by omega : I₁*2 ≤ I)
      have : (0:ℝ) ≤ Y := Nat.cast_nonneg _
      have : (0:ℝ) ≤ H := Nat.cast_nonneg _
      linarith
    · have h2 : 2*(((2*Q+1:ℕ):ℝ)+1)*(3*H/γ + M + Y + H)*2/e < r := by linarith
      rw [div_lt_iff₀ e0] at h2; linarith
  obtain ⟨G, G0, G1, K, K1, K2, K3⟩ := located nm R Rg.hN F (hD J hcJ.le.le) (hWD J hcJ.le.le hcJ.jd) hsub hcl hbad hW2 (hℓ.trans_le hL1) (hL2.trans Λ2) y0
  -- the total loss
  rw [← hc₁] at G1
  have G2 : c₁*(2*G) ≤ c₁*1 := by
    have : 14*ω ≤ c₁ := by linarith
    linarith
  have G2 : 2*G ≤ 1 := le_of_mul_le_mul_left G2 c0
  have yq : y*qh ≤ δ₀/24 := by
    have : y*qh = 4*(2*B+1)*θ := by rw [hy, hqh]; field_simp
    rw [this]; exact θ2
  have G3 : 2*G*qh/y ≤ δ₀/24 := by
    have h2 : c₁*(G*V^6) ≤ 7*ω := by
      have := mul_le_mul_of_nonneg_right G1 (by positivity : 0 ≤ V^6)
      have e3 : 7*w*V^6 = 7*ω := by rw [hw]; field_simp
      linarith
    have h3 : 2*G*qh/y = 8*(2*B+1)*(G*V^4)/θ := by rw [hy, hqh]; field_simp; ring
    rw [h3, div_le_iff₀ θ0]
    have h4 : G*V^4 ≤ G*V^6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ V1 (by norm_num)) G0
    refine le_of_mul_le_mul_left ?_ c0
    calc c₁*(8*(2*B+1)*(G*V^4)) = 8*(2*B+1)*(c₁*(G*V^4)) := by ring
      _ ≤ 8*(2*B+1)*(c₁*(G*V^6)) := by gcongr
      _ ≤ 8*(2*B+1)*(7*ω) := by gcongr
      _ = 56*(2*B+1)*ω := by ring
      _ ≤ c₁*θ*(δ₀/24) := ω4
      _ = _ := by ring
  have G4 : 2*G*qh ≤ δ₀/24 := by
    refine le_trans ?_ G3
    rw [le_div_iff₀ y0]
    exact mul_le_of_le_one_right (by positivity) y1
  have eq : e*qh ≤ δ₀/24 := (mul_le_mul_of_nonneg_right e1 qh0.le).trans yq
  refine ⟨K, finish (w' := 2*w + 2*G*qh/y + (e + 2*G + y)*qh) (Y := Y) (I := I) (Z := Z) HT h1 α0 α2 α3 B1 Rg (by omega) (by omega) (by omega) ?_ (by omega)
    R d0.le ?_ F hD hJZ (by linarith) K2 ?_ (by positivity) K3⟩
  · have : (0:ℝ) ≤ C₁ := Nat.cast_nonneg _
    push_cast
    have : (0:ℝ) ≤ C₂ := Nat.cast_nonneg _
    have : (0:ℝ) ≤ r₀ := Nat.cast_nonneg _
    have : (0:ℝ) ≤ q₀ := Nat.cast_nonneg _
    have : (0:ℝ) ≤ Y := Nat.cast_nonneg _
    linarith
  · have h2 : ((I:ℝ)+2)*δ ≤ (6+2*(I:ℝ))*δ := mul_le_mul_of_nonneg_right (by linarith) d0.le
    linarith
  · have : (e + 2*G + y)*qh = e*qh + 2*G*qh + y*qh := by ring
    rw [this]; linarith

end First45
