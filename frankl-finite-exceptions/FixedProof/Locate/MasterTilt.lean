module

public import FixedProof.Locate.TiltErrs

@[expose] public section

/-!
# The master inequality in a tilted design
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {r : ℕ}

/-- the final arithmetic of `master_tilt` -/
lemma tilt_arith {C C' Ct pK pCt Kb c0 γ θ β e b LS pP pb EF T EB ED EA M R1 R2 R3 : ℝ} (C1 : 1 ≤ C) (Ct1 : 1 ≤ Ct) (pK0 : 0 ≤ pK) (pCt0 : 0 ≤ pCt)
    (c00 : 0 < c0) (c01 : c0 ≤ 1 / 2) (γ0 : 0 ≤ γ) (θ0 : 0 ≤ θ) (β0 : 0 ≤ β) (e0 : 0 ≤ e) (b0 : 0 ≤ b ^ 2) (LS0 : 0 ≤ LS) (pP0 : 0 ≤ pP) (pb0 : 0 ≤ pb)
    {k1 k2 k3 k4 : ℝ} (k10 : 0 ≤ k1) (k20 : 0 ≤ k2) (k30 : 0 ≤ k3) (k40 : 0 ≤ k4) {rr : ℝ} (rr0 : 0 ≤ rr)
    (hKb : k1 + 2 * k3 + k4 + 2 * c0 * k2 ≤ Kb)
    (hC' : C' = (7 * C + 2 * rr) + (4 * C * Ct + 18 * C * pCt) + 31 * C + Kb + 3 * C * pK + 4 * C + 18 * C + 1)
    (mm : M ≤ 1 / 2 + C * γ + C * R1 + 2 * R2 + 2 * R3)
    (lo : EF + T - k1 * b ^ 2 + c0 * (EB / 2 - k2 * b ^ 2) + c0 * (ED / 2 - k2 * b ^ 2) ≤ M)
    (r1 : R1 ≤ 4 * (LS + Ct * (θ + β) + e) + 3 * (pK * pb) + 6 * γ + (18 * pP + 18 * pCt * (θ + β) + 27 * e))
    (r2 : R2 ≤ 2 * EA + k3 * b ^ 2) (r3 : R3 ≤ rr * γ + k4 / 2 * b ^ 2) :
    EF + T + c0 / 2 * (EB + ED) ≤ 1 / 2 + C' * (γ + θ + β + e + b ^ 2 + pb + LS + pP) + 4 * EA := by
  have C0 : 0 ≤ C := by linarith
  have Kb0 : 0 ≤ Kb := by nlinarith
  have x1 := mul_le_mul_of_nonneg_left r1 C0
  have n1 : 0 ≤ 7 * C + 2 * rr := by linarith
  have n2 : 0 ≤ 4 * C * Ct + 18 * C * pCt := by have := mul_nonneg C0 pCt0; have := mul_nonneg C0 (by linarith : (0 : ℝ) ≤ Ct); nlinarith
  have n3 : 0 ≤ 3 * C * pK := by have := mul_nonneg C0 pK0; linarith
  have v1 : (7 * C + 2 * rr) * γ ≤ C' * γ := by apply mul_le_mul_of_nonneg_right _ γ0; rw [hC']; linarith
  have v2 : (4 * C * Ct + 18 * C * pCt) * θ ≤ C' * θ := by apply mul_le_mul_of_nonneg_right _ θ0; rw [hC']; linarith
  have v3 : (4 * C * Ct + 18 * C * pCt) * β ≤ C' * β := by apply mul_le_mul_of_nonneg_right _ β0; rw [hC']; linarith
  have v4 : 31 * C * e ≤ C' * e := by apply mul_le_mul_of_nonneg_right _ e0; rw [hC']; linarith
  have v5 : Kb * b ^ 2 ≤ C' * b ^ 2 := by apply mul_le_mul_of_nonneg_right _ b0; rw [hC']; linarith
  have v6 : 3 * C * pK * pb ≤ C' * pb := by apply mul_le_mul_of_nonneg_right _ pb0; rw [hC']; linarith
  have v7 : 4 * C * LS ≤ C' * LS := by apply mul_le_mul_of_nonneg_right _ LS0; rw [hC']; linarith
  have v8 : 18 * C * pP ≤ C' * pP := by apply mul_le_mul_of_nonneg_right _ pP0; rw [hC']; linarith
  have w1 : (k1 + 2 * k3 + k4 + 2 * c0 * k2) * b ^ 2 ≤ Kb * b ^ 2 := mul_le_mul_of_nonneg_right hKb b0
  linarith

theorem master_tilt (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ κ₂ ≤ 1 ∧ ∀ κ₁ : ℝ, 0 < κ₁ → κ₁ ≤ κ₂ → ∃ c0 C : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ 1 ≤ C ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (N : Num r n d h g p₀ q θ) (L : Layout r n d h g) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ : ℝ)
      {f w : Fin n → ℝ} {A z b β Λ : ℝ}, Last.Shifted F → Last.Feasible r s F → h < s → Dir c γ → 0 ≤ γ → 2 * γ ≤ 1 →
      Wt n h g f w A z → Wt.Sm A z b γ → 0 < β → β ≤ 1 → 1 ≤ β * n → β * n + 1 ≤ L.k → 0 ≤ Λ → 384 * (1 + Λ) ^ 2 * (A * z ^ 2) ≤ β →
      384 * (A * z ^ 2) ≤ p₀ →
      E d (Last.ind F) + 𝔼 i : Fin r, E d (fun X => Last.ind F X * Last.lin (vrow L f w i) X) + c0 / 2 * (E d (famB F c κ₁) + E d (famD F c)) ≤
        1 / 2 + C * (γ + θ + β + Real.exp (-Λ / 2) + b ^ 2 + pw b + layerSq d (fun X => Last.ind F X - half c X) +
          pw (E d (famA F c κ₂) + E d (famB F c κ₂))) + 4 * E d (famA F c κ₂) := by
  haveI : NeZero r := ⟨by omega⟩
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨κ₂, k0, k1, H⟩ := master hr (c₁ := 1 / (4 * r ^ 2)) (by positivity) (by rw [div_le_one (by positivity)]; nlinarith)
  obtain ⟨Ct, Ct1, TE⟩ := tilt_errs hr hp
  refine ⟨κ₂, k0, k1, fun κ₁ h0 h1 => ?_⟩
  obtain ⟨c0, C, c00, c01, C1, H⟩ := H κ₁ h0 h1
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 2 * (1092 + 8 * r ^ 2) := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 9 / p₀ ^ 2 + 1250 / p₀ + 16 * (42 + 4 * r) + 4 * r * K₀ / (κ₁ / 2) ^ 2 := ⟨_, rfl⟩
  have K00 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have pCt := pw_nonneg (by linarith : (0 : ℝ) ≤ Ct)
  have pK := pw_nonneg (Real.sqrt_nonneg K₀)
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = (7 * C + 2 * (16 * r + 64)) + (4 * C * Ct + 18 * C * pw Ct) + 31 * C + Kb + 3 * C * pw √K₀ + 4 * C + 18 * C + 1 := ⟨_, rfl⟩
  have Kb0 : 0 ≤ Kb := by rw [hKb]; positivity
  refine ⟨c0, C', c00, c01, by rw [hC']; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) pCt, mul_nonneg (by linarith : (0 : ℝ) ≤ C) pK],
    fun {n d h g s q θ} N L F c γ f w A z b β Λ hs hf hhs hc γ0 γ1 W B β0 β1 βn βk Λ0 hβ hpb => ?_⟩
  have p12 : p₀ ≤ 1 / 2 := by linarith [N.lo, N.hi]
  obtain ⟨Z1, ρ0, ρ1, exρ, free⟩ := W.trho_props L B (by linarith)
  have Zp : 0 < 𝔼 σ, tw L.hol L.rep f w σ := by linarith
  have mm := H L F c γ (trho L f w) hs hf hhs hc γ0 ρ0 ρ1
  obtain ⟨T1, T2⟩ := TE N L F c γ κ₁ κ₂ hc γ0 γ1 W B β0 β1 βn βk Λ0 hβ hpb h0
  rw [← hK₀] at T1 T2
  have b0 := B.b0
  have bb := B.bb
  have lin3 : ∀ σ, rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ =
      rmean L (Last.ind F) σ + c0 * rmean L (famB F c κ₁) σ + c0 * rmean L (famD F c) σ := fun σ => by
    unfold rmean; simp only [ex_add, ex_mul]; ring
  have lowF := W.rmean_low L hp N.lo N.hi hpb bb b0.le (Last.ind_nonneg F) (Last.ind_le_one F)
  have lowB := W.rmean_half L hp N.lo N.hi hpb bb b0.le (G := famB F c κ₁) (fun X => (evB_mem κ₁ _ _).1) (fun X => (evB_mem κ₁ (Last.ind F X) (Last.lin c X)).2)
  have lowD := W.rmean_half L hp N.lo N.hi hpb bb b0.le (G := famD F c) (fun X => (famD_mem F c X).1) (fun X => (famD_mem F c X).2)
  have upA := W.rmean_up L hp N.lo N.hi hpb bb b0.le (G := famA F c κ₂) (fun X => (evA_mem κ₂ _ _).1) (fun X => (evA_mem κ₂ (Last.ind F X) (Last.lin c X)).2)
  -- normalise
  have M : 𝔼 σ, trho L f w σ * rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ =
      (𝔼 σ, tw L.hol L.rep f w σ * rmean L (Last.ind F) σ) / 𝔼 σ, tw L.hol L.rep f w σ +
      c0 * ((𝔼 σ, tw L.hol L.rep f w σ * rmean L (famB F c κ₁) σ) / 𝔼 σ, tw L.hol L.rep f w σ) +
      c0 * ((𝔼 σ, tw L.hol L.rep f w σ * rmean L (famD F c) σ) / 𝔼 σ, tw L.hol L.rep f w σ) := by
    have : 𝔼 σ, trho L f w σ * rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ =
        𝔼 σ, trho L f w σ * rmean L (Last.ind F) σ + c0 * 𝔼 σ, trho L f w σ * rmean L (famB F c κ₁) σ +
        c0 * 𝔼 σ, trho L f w σ * rmean L (famD F c) σ := by
      rw [expect_congr rfl fun σ _ => (by rw [lin3]; ring : trho L f w σ * rmean L (fun X => Last.ind F X + c0 * (famB F c κ₁ X + famD F c X)) σ =
        trho L f w σ * rmean L (Last.ind F) σ + c0 * (trho L f w σ * rmean L (famB F c κ₁) σ) + c0 * (trho L f w σ * rmean L (famD F c) σ))]
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect]
    rw [this, exρ, exρ, exρ]
  have nF : E d (Last.ind F) + 𝔼 i, E d (fun X => Last.ind F X * Last.lin (vrow L f w i) X) - 250 * (b ^ 2 / p₀) ≤
      (𝔼 σ, tw L.hol L.rep f w σ * rmean L (Last.ind F) σ) / 𝔼 σ, tw L.hol L.rep f w σ := by rw [le_div_iff₀ Zp, mul_comm]; exact lowF
  have nB : E d (famB F c κ₁) / 2 - (9 / (2 * p₀ ^ 2) + 250 / p₀) * b ^ 2 ≤
      (𝔼 σ, tw L.hol L.rep f w σ * rmean L (famB F c κ₁) σ) / 𝔼 σ, tw L.hol L.rep f w σ := by rw [le_div_iff₀ Zp, mul_comm]; exact lowB
  have nD : E d (famD F c) / 2 - (9 / (2 * p₀ ^ 2) + 250 / p₀) * b ^ 2 ≤
      (𝔼 σ, tw L.hol L.rep f w σ * rmean L (famD F c) σ) / 𝔼 σ, tw L.hol L.rep f w σ := by rw [le_div_iff₀ Zp, mul_comm]; exact lowD
  have nA : 𝔼 σ, trho L f w σ * rmean L (famA F c κ₂) σ ≤ 2 * E d (famA F c κ₂) + (9 / (4 * p₀ ^ 2) + 250 / p₀) * b ^ 2 := by
    rw [exρ, div_le_iff₀ Zp, mul_comm]; exact upA
  rw [M] at mm
  have k10 : (0 : ℝ) ≤ 250 / p₀ := by positivity
  refine tilt_arith (C' := C') (pK := pw √K₀) (pCt := pw Ct) (Kb := Kb) (rr := 16 * r + 64) (k1 := 250 / p₀) (k2 := 9 / (2 * p₀ ^ 2) + 250 / p₀)
    (k3 := 9 / (4 * p₀ ^ 2) + 250 / p₀) (k4 := 16 * (42 + 4 * r) + 2 * (r * K₀ / (κ₁ / 2) ^ 2)) C1 Ct1 pK pCt c00 c01 γ0 N.θ0 β0.le (Real.exp_nonneg _) (sq_nonneg b)
    (layerSq_nonneg (N.d0 hp).1 (N.d0 hp).2 _) (pw_nonneg (add_nonneg (E_nonneg fun X _ => (evA_mem _ _ _).1) (E_nonneg fun X _ => (evB_mem _ _ _).1)))
    (pw_nonneg b0.le) k10 (by positivity) (by positivity) (by positivity) (by positivity) ?_ hC' mm ?_ T1 nA ?_
  · rw [hKb]
    generalize hu : 9 / (2 * p₀ ^ 2) + 250 / p₀ = u
    have u0 : 0 ≤ u := by rw [← hu]; positivity
    have h2 : 2 * c0 * u ≤ u := by
      have : 2 * c0 ≤ 1 := by linarith
      calc 2 * c0 * u ≤ 1 * u := mul_le_mul_of_nonneg_right this u0
        _ = u := one_mul u
    have e1 : 9 / p₀ ^ 2 + 1250 / p₀ = 2 * (9 / (4 * p₀ ^ 2) + 250 / p₀) + 250 / p₀ + (9 / (2 * p₀ ^ 2) + 250 / p₀) + 250 / p₀ := by
      field_simp; ring
    rw [hu] at e1
    have e2 : 4 * (r : ℝ) * K₀ / (κ₁ / 2) ^ 2 = 2 * (r * K₀ / (κ₁ / 2) ^ 2) + 2 * (r * K₀ / (κ₁ / 2) ^ 2) := by ring
    generalize (r : ℝ) * K₀ / (κ₁ / 2) ^ 2 = X at e2 ⊢
    generalize 9 / (4 * p₀ ^ 2) + 250 / p₀ = k3 at e1 ⊢
    have : 0 ≤ 250 / p₀ := k10
    have h3 : 0 ≤ 4 * (r : ℝ) * K₀ / (κ₁ / 2) ^ 2 := by positivity
    linarith
  · have e : 250 * (b ^ 2 / p₀) = 250 / p₀ * b ^ 2 := by ring
    rw [e] at nF
    have := mul_le_mul_of_nonneg_left nB c00.le
    have := mul_le_mul_of_nonneg_left nD c00.le
    linarith
  · have : (16 * (42 + 4 * r) + 2 * (r * K₀ / (κ₁ / 2) ^ 2)) / 2 * b ^ 2 = 8 * (42 + 4 * r) * b ^ 2 + r * K₀ / (κ₁ / 2) ^ 2 * b ^ 2 := by ring
    rw [this]; linarith [T2]

end Locate
