module

public import FixedProof.Locate.MasterTilt
public import FixedProof.Locate.Mean
public import FixedProof.Locate.LinAvg

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {n : ℕ}

lemma famA_le_famD (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ 1) (X : Finset (Fin n)) :
    κ * famA F c κ X ≤ famD F c X := by
  unfold famA famD evA half
  have h0 : 0 ≤ |Last.ind F X - (if 0 ≤ Last.lin c X then 1 else 0)| * min |Last.lin c X| 1 := by positivity
  split
  · rename_i hh
    rw [if_neg (by linarith [hh.2]), hh.1]
    have : κ ≤ min |Last.lin c X| 1 := le_min (by rw [abs_of_neg (by linarith [hh.2])]; linarith [hh.2]) k1
    simpa using this
  · simpa using h0

lemma famB_le_famD (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ 1) (X : Finset (Fin n)) :
    κ * famB F c κ X ≤ famD F c X := by
  unfold famB famD evB half
  have h0 : 0 ≤ |Last.ind F X - (if 0 ≤ Last.lin c X then 1 else 0)| * min |Last.lin c X| 1 := by positivity
  split
  · rename_i hh
    rw [if_pos (by linarith [hh.2]), hh.1]
    have : κ ≤ min |Last.lin c X| 1 := le_min (by rw [abs_of_nonneg (by linarith [hh.2])]; linarith [hh.2]) k1
    simpa using this
  · simpa using h0

lemma E_famA_le {d : ℕ} (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ 1) :
    E d (famA F c κ) ≤ E d (famD F c) / κ := by
  rw [le_div_iff₀ k0, mul_comm, ← E_mul]; exact E_mono fun X _ => famA_le_famD F c k0 k1 X

lemma E_famB_le {d : ℕ} (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) {κ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ 1) :
    E d (famB F c κ) ≤ E d (famD F c) / κ := by
  rw [le_div_iff₀ k0, mul_comm, ← E_mul]; exact E_mono fun X _ => famB_le_famD F c k0 k1 X

/-- the final arithmetic of Lemma 54 -/
lemma l54_arith {C K6 CM pCM pCB C₂K E1 E2 γ θ β e b2 pb η S pS LS PA defsq μ : ℝ} (C1 : 1 ≤ C) (K60 : 0 ≤ K6) (CM0 : 0 ≤ CM) (pCM0 : 0 ≤ pCM) (pCB0 : 0 ≤ pCB)
    (C₂K0 : 0 ≤ C₂K) (γ0 : 0 ≤ γ) (θ0 : 0 ≤ θ) (β0 : 0 ≤ β) (e0 : 0 ≤ e) (b20 : 0 ≤ b2) (pb0 : 0 ≤ pb) (η0 : 0 ≤ η) (S0 : 0 ≤ S) (pS0 : 0 ≤ pS)
    (hT : E1 ≤ 1 / 2 + C * (γ + θ + β + e + b2 + pb + LS + E2) + 4 * PA)
    (hLS : LS ≤ K6 * (defsq + μ ^ 2 + γ + η)) (hdef : defsq ≤ pCM * pS) (hμ : |μ| ≤ CM * S)
    (hE2 : E2 ≤ 3 * PA + 3 * (pCB * pS)) (hPA : PA ≤ C₂K * S ^ 2) :
    E1 ≤ 1 / 2 + (C * (1 + K6 * (pCM + CM ^ 2 + 1) + 3 * C₂K + 3 * pCB) + 4 * C₂K) *
      (γ + θ + β + e + b2 + pb + η + pS + S ^ 2) := by
  have C0 : 0 ≤ C := by linarith
  have μ2 : μ ^ 2 ≤ CM ^ 2 * S ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
  have LS' : LS ≤ K6 * (pCM * pS + CM ^ 2 * S ^ 2 + γ + η) := le_trans hLS (by gcongr)
  have E2' : E2 ≤ 3 * (C₂K * S ^ 2) + 3 * (pCB * pS) := by linarith
  have k1 : C * LS ≤ C * (K6 * (pCM * pS + CM ^ 2 * S ^ 2 + γ + η)) := mul_le_mul_of_nonneg_left LS' C0
  have k2 : C * E2 ≤ C * (3 * (C₂K * S ^ 2) + 3 * (pCB * pS)) := mul_le_mul_of_nonneg_left E2' C0
  have k3 : 4 * PA ≤ 4 * (C₂K * S ^ 2) := by linarith
  have S2 := sq_nonneg S
  -- compare coefficient by coefficient
  have e1 : C * (γ + θ + β + e + b2 + pb) + C * (K6 * (pCM * pS + CM ^ 2 * S ^ 2 + γ + η)) + C * (3 * (C₂K * S ^ 2) + 3 * (pCB * pS)) + 4 * (C₂K * S ^ 2) =
      C * (γ + θ + β + e + b2 + pb) + C * K6 * γ + C * K6 * η + (C * K6 * pCM + 3 * C * pCB) * pS + (C * K6 * CM ^ 2 + 3 * C * C₂K + 4 * C₂K) * S ^ 2 := by ring
  have m0 : 0 ≤ C * K6 := mul_nonneg C0 K60
  have m1 : 0 ≤ C * K6 * pCM := mul_nonneg m0 pCM0
  have m2 : 0 ≤ C * K6 * CM ^ 2 := mul_nonneg m0 (sq_nonneg _)
  have m3 : 0 ≤ C * C₂K := mul_nonneg C0 C₂K0
  have m4 : 0 ≤ C * pCB := mul_nonneg C0 pCB0
  set K := C * (1 + K6 * (pCM + CM ^ 2 + 1) + 3 * C₂K + 3 * pCB) + 4 * C₂K with hK
  have eK : K = C + C * K6 * pCM + C * K6 * CM ^ 2 + C * K6 + 3 * (C * C₂K) + 3 * (C * pCB) + 4 * C₂K := by rw [hK]; ring
  have a2 : C + C * K6 ≤ K := by rw [eK]; linarith
  have a3 : C * K6 * pCM + 3 * C * pCB ≤ K := by rw [eK]; linarith
  have a4 : C * K6 * CM ^ 2 + 3 * C * C₂K + 4 * C₂K ≤ K := by rw [eK]; linarith
  have x0 : 0 ≤ γ + θ + β + e + b2 + pb := by linarith
  have b1 : C * (γ + θ + β + e + b2 + pb) + C * K6 * γ ≤ K * (γ + θ + β + e + b2 + pb) := by
    have h1 : C * K6 * γ ≤ C * K6 * (γ + θ + β + e + b2 + pb) := mul_le_mul_of_nonneg_left (by linarith) m0
    have h2 : (C + C * K6) * (γ + θ + β + e + b2 + pb) ≤ K * (γ + θ + β + e + b2 + pb) := mul_le_mul_of_nonneg_right a2 x0
    have h3 : (C + C * K6) * (γ + θ + β + e + b2 + pb) = C * (γ + θ + β + e + b2 + pb) + C * K6 * (γ + θ + β + e + b2 + pb) := by ring
    linarith
  have b2' : C * K6 * η ≤ K * η := mul_le_mul_of_nonneg_right (by rw [eK]; linarith) η0
  have b3 : (C * K6 * pCM + 3 * C * pCB) * pS ≤ K * pS := mul_le_mul_of_nonneg_right a3 pS0
  have b4 : (C * K6 * CM ^ 2 + 3 * C * C₂K + 4 * C₂K) * S ^ 2 ≤ K * S ^ 2 := mul_le_mul_of_nonneg_right a4 S2
  have : K * (γ + θ + β + e + b2 + pb + η + pS + S ^ 2) = K * (γ + θ + β + e + b2 + pb) + K * η + K * pS + K * S ^ 2 := by ring
  rw [this]
  have : C * (γ + θ + β + e + b2 + pb + LS + E2) = C * (γ + θ + β + e + b2 + pb) + C * LS + C * E2 := by ring
  linarith

/-- **Lemma 54** (tilted design), finite form. -/
theorem tilted_design {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) :
    ∃ κ₁ c0 C ε : ℝ, 0 < κ₁ ∧ 0 < c0 ∧ 1 ≤ C ∧ 0 < ε ∧
    ∀ {n d h g s : ℕ} {q θ : ℝ} (N : Num r n d h g p₀ q θ) (L : Layout r n d h g) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ)
      {γ η B : ℝ} {f w : Fin n → ℝ} {A z b β Λ : ℝ}, Last.Shifted F → Last.Feasible r s F → h < s → Dir c γ → 0 ≤ γ → γ ≤ ε → q ≤ ε →
      E d (fun X => |Last.ind F X - half c X|) ≤ ε → ∑ x, (dir d (Last.ind F) x - c x) ^ 2 ≤ η → 0 ≤ B → 1 / 2 - B ≤ E d (Last.ind F) →
      Wt n h g f w A z → Wt.Sm A z b γ → 0 < β → β ≤ 1 → 1 ≤ β * n → β * n + 1 ≤ L.k → 0 ≤ Λ → 384 * (1 + Λ) ^ 2 * (A * z ^ 2) ≤ β →
      384 * (A * z ^ 2) ≤ p₀ →
      E d (Last.ind F) + ∑ x, vbar r n d h g f w x * cen d (Last.ind F) x + c0 / 2 * (E d (famB F c κ₁) + E d (famD F c)) ≤
        1 / 2 + C * (γ + θ + β + Real.exp (-Λ / 2) + b ^ 2 + pw b + η + pw (γ + θ + η + B) + (γ + θ + η + B) ^ 2) := by
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨κT, kT0, kT1, HT⟩ := master_tilt hr hp
  obtain ⟨c0, C, c00, c01, C1, HT⟩ := HT κT kT0 le_rfl
  obtain ⟨κM, kM0, kM1, CM, εM, CM1, εM0, εM1, HM⟩ := mean_bound hr hp
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C₂, ε₂, C20, ε20, P⟩ := pair_est hm kT0
  have k2 : 0 < κT / (2 * m) := by positivity
  have k21 : κT / (2 * m) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨K6, hK6⟩ : ∃ K6 : ℝ, K6 = 6698 / p₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₂K, hC₂K⟩ : ∃ C₂K : ℝ, C₂K = C₂ * (CM / (κT / (2 * m))) ^ 2 := ⟨_, rfl⟩
  have K60 : 0 ≤ K6 := by rw [hK6]; positivity
  have C₂K0 : 0 ≤ C₂K := by rw [hC₂K]; positivity
  have CM0 : (0 : ℝ) ≤ CM := by linarith
  have pCM0 := pw_nonneg CM0
  have pCB0 := pw_nonneg (div_nonneg CM0 kT0.le)
  refine ⟨κT, c0, C * (1 + K6 * (pw CM + CM ^ 2 + 1) + 3 * C₂K + 3 * pw (CM / κT)) + 4 * C₂K, min εM ε₂, kT0, c00, ?_, lt_min εM0 ε20,
    fun {n d h g s q θ} N L F c γ η B f w A z b β Λ hs hf hhs hc γ0 hγ hq hE hη B0 hB W Bs β0 β1 βn βk Λ0 hβ hpb => ?_⟩
  · have : 0 ≤ K6 * (pw CM + CM ^ 2 + 1) + 3 * C₂K + 3 * pw (CM / κT) := by positivity
    nlinarith
  have γM := hγ.trans (min_le_left _ _)
  have qM := hq.trans (min_le_left _ _)
  have EM := hE.trans (min_le_left _ _)
  have γ1 : 2 * γ ≤ 1 := by linarith
  obtain ⟨hM1, -, hM3, -⟩ := HM N F c γ η B hs hf hhs hc γ0 γM qM EM hη B0 hB
  have PA := P N F c γ hf hhs hc (hγ.trans (min_le_right _ _)) (hq.trans (min_le_right _ _))
  have hT := HT N L F c γ hs hf hhs hc γ0 γ1 W Bs β0 β1 βn βk Λ0 hβ hpb
  rw [lin_avg W L] at hT
  obtain ⟨d0, dn⟩ := N.d0 hp
  have ind01 : ∀ X, 0 ≤ Last.ind F X ∧ Last.ind F X ≤ 1 := fun X => ⟨Last.ind_nonneg F X, Last.ind_le_one F X⟩
  have ls := layerSq_sub_half d0 dn hp N.lo N.hi hc (by linarith) ind01
  set Sv := γ + θ + η + B with hSv
  have θ0 := N.θ0
  have S0 : 0 ≤ Sv := by rw [hSv]; linarith [hη.trans' (sum_nonneg fun x _ => sq_nonneg (dir d (Last.ind F) x - c x))]
  have η0 : 0 ≤ η := hη.trans' (sum_nonneg fun x _ => sq_nonneg _)
  have famD0 : 0 ≤ E d (famB F c (κM / (2 * (((m + 1 : ℕ) : ℝ) - 1)))) := E_nonneg fun X _ => (evB_mem _ _ _).1
  have famDD : 0 ≤ E d (famD F c) := E_nonneg fun X _ => by unfold famD; positivity
  have hD : E d (famD F c) ≤ CM * Sv := by linarith [abs_nonneg (E d (Last.ind F) - 1 / 2)]
  have hμ : |E d (Last.ind F) - 1 / 2| ≤ CM * Sv := by linarith
  have hdef : defect d (Last.ind F) c ^ 2 ≤ pw CM * pw Sv := by
    rw [← pw_mul CM0]; unfold pw; exact hM3
  have hB' : E d (famB F c κT) ≤ CM / κT * Sv := by
    refine (E_famB_le (d := d) F c kT0 kT1).trans ?_
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hD kT0.le
  have hA : E d (famA F c κT) ≤ C₂K * Sv ^ 2 := by
    have h1 := E_famB_le (d := d) F c k2 k21
    have h2 : E d (famB F c (κT / (2 * m))) ≤ CM / (κT / (2 * m)) * Sv := by
      refine h1.trans ?_; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hD k2.le
    have h3 : 0 ≤ E d (famB F c (κT / (2 * m))) := E_nonneg fun X _ => (evB_mem _ _ _).1
    refine PA.trans ?_
    rw [hC₂K, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) C20.le
  have A0 : 0 ≤ E d (famA F c κT) := E_nonneg fun X _ => (evA_mem _ _ _).1
  have A1 : E d (famA F c κT) ≤ 1 := E_le dn.le fun X _ => (evA_mem _ _ _).2
  have B0' : 0 ≤ E d (famB F c κT) := E_nonneg fun X _ => (evB_mem _ _ _).1
  have hE2 : pw (E d (famA F c κT) + E d (famB F c κT)) ≤ 3 * E d (famA F c κT) + 3 * (pw (CM / κT) * pw Sv) := by
    refine (pw_add_le A0 B0').trans ?_
    have := pw_le_self A0 A1
    have : pw (E d (famB F c κT)) ≤ pw (CM / κT) * pw Sv := by
      rw [← pw_mul (div_nonneg CM0 kT0.le)]; exact pw_mono B0' hB'
    linarith
  have := l54_arith C1 K60 CM0 pCM0 pCB0 C₂K0 γ0 θ0 β0.le (Real.exp_nonneg _) (sq_nonneg b) (pw_nonneg Bs.b0.le) η0 S0 (pw_nonneg S0)
    hT (by rw [hK6]; exact ls.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hdef hμ hE2 hA
  linarith

end Locate
