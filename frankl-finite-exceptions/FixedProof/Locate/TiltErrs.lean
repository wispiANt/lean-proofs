module

public import FixedProof.Locate.TiltBounds
public import FixedProof.Locate.Reveal
public import FixedProof.Locate.Master

@[expose] public section

/-!
# The error terms of the master inequality in a tilted design
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- `pw` of the error of the word averages -/
lemma pw_Q {P y e : ℝ} (P0 : 0 ≤ P) (y0 : 0 ≤ y) (e0 : 0 ≤ e) (e1 : e ≤ 1) {Q : ℝ} (hQ : Q = 2 * √(P ^ 2 + y * P + e)) :
    pw Q ≤ 18 * pw P + 9 * pw y + 27 * √e := by
  have s1 : √(P ^ 2 + y * P + e) ≤ P + (y + P) / 2 + √e := by
    rw [Real.sqrt_le_left (by positivity)]
    have : √e ^ 2 = e := Real.sq_sqrt e0
    nlinarith [Real.sqrt_nonneg e, sq_nonneg (y - P)]
  have q0 : 0 ≤ Q := by rw [hQ]; positivity
  have s2 : Q ≤ 3 * P + y + 2 * √e := by rw [hQ]; linarith
  have se : √e ≤ 1 := Real.sqrt_le_one.2 e1
  have p2 : pw 2 ≤ 3 := by
    unfold pw
    have : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have p3 : pw 3 ≤ 6 := by
    unfold pw
    have : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  calc pw Q ≤ pw (3 * P + (y + 2 * √e)) := pw_mono q0 (by linarith)
    _ ≤ 3 * pw (3 * P) + 3 * pw (y + 2 * √e) := pw_add_le (by positivity) (by positivity)
    _ ≤ 3 * pw (3 * P) + 3 * (3 * pw y + 3 * pw (2 * √e)) := by gcongr; exact pw_add_le y0 (by positivity)
    _ = 3 * (pw 3 * pw P) + 3 * (3 * pw y + 3 * (pw 2 * pw √e)) := by rw [pw_mul (by norm_num), pw_mul (by norm_num)]
    _ ≤ 3 * (6 * pw P) + 3 * (3 * pw y + 3 * (3 * √e)) := by
        gcongr
        · exact pw_nonneg P0
        · exact pw_nonneg (Real.sqrt_nonneg e)
        · exact pw_le_self (Real.sqrt_nonneg e) se
    _ = _ := by ring


variable {r n d h g : ℕ} [NeZero r]

/-- the normalised weight of a tilted design -/
noncomputable def trho (L : Layout r n d h g) (f w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  tw L.hol L.rep f w σ / 𝔼 σ', tw L.hol L.rep f w σ'

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

lemma trho_props (W : Wt n h g f w A z) (L : Layout r n d h g) {b γ : ℝ} (B : Sm A z b γ) (hp : 384 * (A * z ^ 2) ≤ 1 / 2) :
    1 / 2 ≤ 𝔼 σ, tw L.hol L.rep f w σ ∧ (∀ σ, 0 ≤ trho L f w σ) ∧ 𝔼 σ, trho L f w σ = 1 ∧
    (∀ X : Equiv.Perm (Fin n) → ℝ, 𝔼 σ, trho L f w σ * X σ = (𝔼 σ, tw L.hol L.rep f w σ * X σ) / 𝔼 σ, tw L.hol L.rep f w σ) ∧ Free L (trho L f w) := by
  have Z1 : 1 / 2 ≤ 𝔼 σ, tw L.hol L.rep f w σ := by
    have := W.Z_ge (by linarith) L.hol_rep L.hol_card L.rep_card; linarith
  have Zp : 0 < 𝔼 σ, tw L.hol L.rep f w σ := by linarith
  have tw0 := tw_nonneg (H := L.hol) (P := L.rep) W.f0 W.w0
  refine ⟨Z1, fun σ => div_nonneg (tw0 σ) Zp.le, ?_, fun X => ?_, fun σ σ' e => ?_⟩
  · unfold trho; rw [← expect_div, div_self Zp.ne']
  · unfold trho; rw [expect_div]; exact expect_congr rfl fun σ _ => by ring
  · unfold trho; congr 1; unfold tw
    have e1 : ∏ x ∈ L.hol, f (σ x) = ∏ x ∈ L.hol, f (σ' x) := prod_congr rfl fun x hx => by rw [e x (hol_np L hx)]
    have e2 : ∏ x ∈ L.rep, w (σ x) = ∏ x ∈ L.rep, w (σ' x) := prod_congr rfl fun x hx => by rw [e x (rep_np L hx)]
    rw [e1, e2]

end Wt

set_option maxHeartbeats 2000000 in
theorem tilt_errs (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) : ∃ Ct : ℝ, 1 ≤ Ct ∧
    ∀ {n d h g : ℕ} {q θ : ℝ} (N : Num r n d h g p₀ q θ) (L : Layout r n d h g) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ : ℝ)
      {f w : Fin n → ℝ} {A z b β Λ : ℝ} (κ₁ κ₂ : ℝ), Dir c γ → 0 ≤ γ → 2 * γ ≤ 1 →
      Wt n h g f w A z → Wt.Sm A z b γ → 0 < β → β ≤ 1 → 1 ≤ β * n → β * n + 1 ≤ L.k → 0 ≤ Λ → 384 * (1 + Λ) ^ 2 * (A * z ^ 2) ≤ β →
      384 * (A * z ^ 2) ≤ p₀ → 0 < κ₁ →
      𝔼 σ, trho L f w σ * 𝔼 i, (wordSq (fun ω => Last.ind F (lab L i σ ω) - half c (lab L i σ ω)) + pw (|shiftR L c i σ| + 2 * γ) +
          pw (𝔼 ω, (famA F c κ₂ (lab L i σ ω) + famB F c κ₂ (lab L i σ ω)))) ≤
        4 * (layerSq d (fun X => Last.ind F X - half c X) + Ct * (θ + β) + Real.exp (-Λ / 2)) + 3 * (pw √(2 * (1092 + 8 * r ^ 2)) * pw b) + 6 * γ +
          (18 * pw (E d (famA F c κ₂) + E d (famB F c κ₂)) + 18 * pw Ct * (θ + β) + 27 * Real.exp (-Λ / 2)) ∧
      𝔼 σ, trho L f w σ * bad L c (1 / (4 * r ^ 2)) (κ₁ / 2) σ ≤
        (16 * r + 64) * γ + 8 * (42 + 4 * r) * b ^ 2 + r * (2 * (1092 + 8 * r ^ 2)) / (κ₁ / 2) ^ 2 * b ^ 2 := by
  obtain ⟨Ct, Ct1, TW⟩ := tilt_words hr hp
  refine ⟨Ct, Ct1, fun {n d h g q θ} N L F c γ f w A z b β Λ κ₁ κ₂ hc γ0 γ1 W B β0 β1 βn βk Λ0 hβ hpb h0 => ?_⟩
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 * (1092 + 8 * r ^ 2) := ⟨_, rfl⟩
  have K00 : 0 ≤ K₀ := by rw [hK₀]; positivity
  rw [← hK₀]
  obtain ⟨d0, dn⟩ := N.d0 hp
  have q0 := N.q0
  have q1 := q_le q0 N.θ0 N.θ1 N.qθ
  have n0 := N.n0
  have p12 : p₀ ≤ 1 / 2 := by linarith [N.lo, N.hi]
  have bb := B.bb
  have b0 := B.b0
  obtain ⟨Z1, ρ0, ρ1, exρ, free⟩ := W.trho_props L B (by linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 𝔼 σ, tw L.hol L.rep f w σ := ⟨_, rfl⟩
  rw [← hZ] at Z1 exρ
  have Zp : 0 < Z := by linarith
  set ρ := trho L f w with hρ
  -- the errors of the words
  have sh : ((np L).card : ℝ) / n ≤ q := N.npq L
  have avg := fun (G : Finset (Fin n) → ℝ) (i : Fin r) (hG : ∀ X, |G X| ≤ 1) => TW W L i G N.lo N.hi β0 β1 βn βk Λ0 hβ hG
  have eΛ0 := Real.exp_nonneg (-Λ)
  obtain ⟨LS, hLS⟩ : ∃ LS, LS = layerSq d (fun X => Last.ind F X - half c X) := ⟨_, rfl⟩
  have LS0 : 0 ≤ LS := by rw [hLS]; exact layerSq_nonneg d0 dn _
  have a1 : ∀ i, 𝔼 σ, ρ σ * wordSq (fun ω => Last.ind F (lab L i σ ω) - half c (lab L i σ ω)) ≤ 4 * (LS + Ct * (q + β) + Real.exp (-Λ)) := fun i => by
    have hG : ∀ X, |Last.ind F X - half c X| ≤ 1 := fun X => by
      have h1 := Last.ind_nonneg F X; have h2 := Last.ind_le_one F X; have h3 := half_mem c X
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    have := (avg _ i hG).1
    rw [exρ, div_le_iff₀ Zp, ← hZ, ← hLS] at *
    have e1 : E d (fun X => (Last.ind F X - half c X) ^ 2) ≤ 1 := E_le dn.le fun X _ => by
      have := hG X; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    have e0 : 0 ≤ E d (fun X => (Last.ind F X - half c X) ^ 2) := E_nonneg fun X _ => sq_nonneg _
    have : Ct * (((np L).card : ℝ) / n + β) * E d (fun X => (Last.ind F X - half c X) ^ 2) ≤ Ct * (q + β) := by
      calc _ ≤ Ct * (q + β) * 1 := by gcongr
        _ = _ := mul_one _
    nlinarith
  have SM := fun i => W.shift_moments L hc B i
  have a2 : ∀ i, 𝔼 σ, ρ σ * shiftR L c i σ ^ 2 ≤ (√K₀ * b) ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt K00, exρ, div_le_iff₀ Zp, hK₀]
    have := (SM i).1
    have : 0 ≤ (1092 + 8 * (r : ℝ) ^ 2) * b ^ 2 := by positivity
    nlinarith
  set e𝓔 : Finset (Fin n) → ℝ := fun X => famA F c κ₂ X + famB F c κ₂ X with he
  have e01 : ∀ X, 0 ≤ e𝓔 X ∧ e𝓔 X ≤ 1 := fun X => ⟨add_nonneg (evA_mem _ _ _).1 (evB_mem _ _ _).1, evAB _ _ _⟩
  obtain ⟨P, hP⟩ : ∃ P, P = E d (famA F c κ₂) + E d (famB F c κ₂) := ⟨_, rfl⟩
  have eP : E d e𝓔 = P := by rw [hP]; exact E_add _ _
  have P0 : 0 ≤ P := eP ▸ E_nonneg fun X _ => (e01 X).1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * √(P ^ 2 + Ct * (q + β) * P + Real.exp (-Λ)) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have a3 : ∀ i, 𝔼 σ, ρ σ * (𝔼 ω, e𝓔 (lab L i σ ω)) ^ 2 ≤ Q ^ 2 := fun i => by
    have tw2 := (avg e𝓔 i fun X => by rw [abs_le]; constructor <;> linarith [e01 X]).2
    rw [exρ, div_le_iff₀ Zp]
    rw [hQ, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : E d (fun X => e𝓔 X ^ 2) ≤ P := eP ▸ E_mono fun X _ => by nlinarith [e01 X]
    have h0 : 0 ≤ E d (fun X => e𝓔 X ^ 2) := E_nonneg fun X _ => sq_nonneg _
    have : Ct * (((np L).card : ℝ) / n + β) * E d (fun X => e𝓔 X ^ 2) ≤ Ct * (q + β) * P := by gcongr
    rw [eP, ← hZ] at tw2
    have k : Z * (4 * (P ^ 2 + Ct * (((np L).card : ℝ) / n + β) * E d (fun X => e𝓔 X ^ 2) + Real.exp (-Λ))) ≤
        2 ^ 2 * (P ^ 2 + Ct * (q + β) * P + Real.exp (-Λ)) * Z := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) Zp.le
    linarith
  have er := errs_le (r := r) (ρ := ρ) ρ0 ρ1
    (W' := fun i σ => wordSq fun ω => Last.ind F (lab L i σ ω) - half c (lab L i σ ω)) (X' := fun i σ => shiftR L c i σ)
    (Y' := fun i σ => 𝔼 ω, e𝓔 (lab L i σ ω)) γ0 γ1 (by positivity) Q0 (fun i σ => ex_nonneg fun ω => (e01 _).1) a1 a2 a3
  -- the bad designs
  have hb := bad_le hr L hc (N.half L).1 (N.half L).2 ρ0 ρ1 free (half_pos h0)
  have np1 : 𝔼 σ, ρ σ * npSq L c σ ≤ 2 * ((42 + 4 * r) * b ^ 2) := by
    rw [exρ, div_le_iff₀ Zp]
    have := (SM ⟨0, by omega⟩).2
    have : 0 ≤ (42 + 4 * (r : ℝ)) * b ^ 2 := by positivity
    nlinarith
  have sh1 : ∑ i, 𝔼 σ, ρ σ * shiftR L c i σ ^ 2 ≤ r * (K₀ * b ^ 2) := by
    refine (sum_le_sum fun i _ => (a2 i).trans_eq (by rw [mul_pow, Real.sq_sqrt K00])).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have bad1 : 𝔼 σ, ρ σ * bad L c (1 / (4 * r ^ 2)) (κ₁ / 2) σ ≤ (16 * r + 64) * γ + 8 * (42 + 4 * r) * b ^ 2 + r * K₀ / (κ₁ / 2) ^ 2 * b ^ 2 := by
    have g2 : γ ^ 2 ≤ γ := by nlinarith
    have g3 : (16 * (r : ℝ) + 64) * γ ^ 2 ≤ (16 * r + 64) * γ := by gcongr
    have : (∑ i, 𝔼 σ, ρ σ * shiftR L c i σ ^ 2) / (κ₁ / 2) ^ 2 ≤ r * K₀ / (κ₁ / 2) ^ 2 * b ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; linarith
    linarith
  -- numbers
  have pw1 : pw (√K₀ * b) = pw √K₀ * pw b := pw_mul (Real.sqrt_nonneg _)
  have pQ := pw_Q P0 (by positivity : 0 ≤ Ct * (q + β)) eΛ0 (Real.exp_le_one_iff.2 (by linarith)) hQ
  have eh : √(Real.exp (-Λ)) = Real.exp (-Λ / 2) := by
    have : Real.exp (-Λ) = Real.exp (-Λ / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [this, Real.sqrt_sq (Real.exp_nonneg _)]
  have eh2 : Real.exp (-Λ) ≤ Real.exp (-Λ / 2) := Real.exp_le_exp.2 (by linarith)
  have pqb : pw (Ct * (q + β)) ≤ 2 * pw Ct * (θ + β) := by
    rw [pw_mul (by linarith)]
    have : pw (q + β) ≤ 2 * (q + β) := by
      unfold pw
      have : √(q + β) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [N.q1]⟩
      nlinarith
    nlinarith [pw_nonneg (by linarith : (0 : ℝ) ≤ Ct)]
  have er' : 𝔼 σ, ρ σ * 𝔼 i, (wordSq (fun ω => Last.ind F (lab L i σ ω) - half c (lab L i σ ω)) + pw (|shiftR L c i σ| + 2 * γ) +
      pw (𝔼 ω, (famA F c κ₂ (lab L i σ ω) + famB F c κ₂ (lab L i σ ω)))) ≤ 4 * (LS + Ct * (q + β) + Real.exp (-Λ)) + 3 * pw (√K₀ * b) + 6 * γ + pw Q := er
  refine ⟨er'.trans ?_, bad1⟩
  rw [pw1, ← hP]
  have : 4 * (LS + Ct * (q + β) + Real.exp (-Λ)) ≤ 4 * (LS + Ct * (θ + β) + Real.exp (-Λ / 2)) := by
    have : Ct * (q + β) ≤ Ct * (θ + β) := by gcongr
    linarith
  have h2 : pw Q ≤ 18 * pw P + 18 * pw Ct * (θ + β) + 27 * Real.exp (-Λ / 2) := by
    rw [eh] at pQ; linarith
  linarith

end Locate
