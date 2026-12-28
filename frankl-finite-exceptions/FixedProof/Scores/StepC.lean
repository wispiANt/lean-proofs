module

public import FixedProof.Scores.StepB

@[expose] public section

/-! # Proposition 47: the inequality (15.1) for shifted feasible families -/

open Finset
open scoped BigOperators Classical
namespace Last
variable {r : ℕ}

/-- Lemma 43(b) for the clipped cutoff: `|P E ψ(T/P) - M(φ)|` -/
theorem Cut.psi_M {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F) {L : ℕ} (hA : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r)) {D : ℝ} (hD1 : 1 ≤ D)
    (hDm : D ≤ √(m : ℝ)) (hD : ∀ k ∈ Icc 1 12, avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ k) ≤ D ^ k) {v : Fin n → ℝ} (hv : Centred m v) (hQ : normSq v ≤ D ^ 2)
    {a : ℝ} (ha : 1 ≤ a) (hb : ∀ x, |v x| ≤ a) :
    |avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) (cutoff r m d K L F σ / √(m : ℝ))) - Mfam r m d K L F (fun x => v x / √(m : ℝ)) (Sc.phi (lam r n m))| ≤
      (1 + 6 * r) / √(m : ℝ) * avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin v (chain m d σ K)) ^ 2) + Sc.C43 r 1 1 * (a * D ^ 2 / m) := by
  have hr := c.hr
  have k := Sc.lemma43b c (A := (r - 1) * L) (L := L) (Nat.le_mul_of_pos_left _ (by omega)) hA (T := fun σ => cutoff r m d K L F σ)
    (fun σ _ => ⟨by push_cast; exact cutoff_ge L σ, cutoff_le L σ⟩) (f := fun _ => ind F) (fun _ X => by unfold ind; split_ifs <;> norm_num) (fun _ X => by unfold ind; split_ifs <;> norm_num)
    (fun σ hσ j hj => by
      obtain ⟨j1, j2⟩ := mem_Ioc.1 hj
      have := le_cutoff (r := r) (K := K) (L := L) c.sized c.shifted c.hdm c.hd0 hσ (by push_cast at j1; exact j1) j2
      unfold ind; simp only [this])
    hD1 hDm (zero_le_one) (zero_le_one) (by rw [one_mul]; exact hD 2 (by decide)) (by rw [one_mul]; exact hD 5 (by decide)) hv (by rw [one_mul]; exact hQ) ha hb
  have e : Mfam r m d K L F (fun x => v x / √(m : ℝ)) (Sc.phi (lam r n m)) = ∑ j ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), avg n m (fun σ =>
      (ind F (chain m d σ (rank K j)) - if j ≤ 0 then 1 else 0) * Sc.phi (lam r n m) (lin v (chain m d σ (rank K j)) / √(m : ℝ))) := by
    unfold Mfam BL
    refine sum_congr rfl fun j _ => avg_congr fun σ _ => ?_
    have : lin (fun x => v x / √(m : ℝ)) (chain m d σ (rank K j)) = lin v (chain m d σ (rank K j)) / √(m : ℝ) := by unfold lin; rw [sum_div]
    rw [this]
  rw [e]; exact k

set_option maxHeartbeats 1000000 in
/-- **(15.1)**: `-E T ≤ (h/v) E T² + ε (1 + h D²)`. `D` bounds the moments of the cutoff and `‖c⁰‖`; the hypotheses are Lemma 39 (`hW`), Lemma 32 (`hy`) and
the negligible tail `U(L)`. -/
theorem drift15 (hr : 3 ≤ r) {C₉ ε : ℝ} (hC : 0 ≤ C₉) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
    Cut r n t u d m K h η F → η ≤ κ → h * √(m : ℝ) ≤ κ → ∀ {L : ℕ}, 1 ≤ L → (L : ℝ) ≤ κ * √(m : ℝ) → ∀ {D : ℝ}, 1 ≤ D → D ≤ κ * √(m : ℝ) →
    (∀ k ∈ Icc 1 12, avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ k) ≤ D ^ k) → normSq (cvec r m d K L F) ≤ D ^ 2 →
    (∀ x, |cvec r m d K L F x| ≤ 2 + r * |avg n m fun σ => (cutoff r m d K L F σ : ℝ)|) →
    avg n m (fun σ => |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)|) ≤ r * |avg n m fun σ => (cutoff r m d K L F σ : ℝ)| + C₉ * (D ^ 2 / m) →
    (L : ℝ) ^ 2 * Real.exp (-(√(m : ℝ) / D * κ)) ≤ κ → upper m d K F L / weight n d m K ≤ κ →
    -(avg n m fun σ => (cutoff r m d K L F σ : ℝ)) ≤ h / v r * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) + ε * (1 + h * D ^ 2) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨A₁, hA1, P1⟩ := phi_one hr
  obtain ⟨κ₁, κ10, κ11, P2⟩ := Sc.lemma44_o hr (C₀ := 1) (ε := ε / 8) zero_le_one (by positivity)
  have C40 : 0 ≤ Sc.C43 r 1 1 := by unfold Sc.C43; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = (1 + 6 * r) * (96 * r ^ 2 * (r + C₉) + 44 * 2 ^ 32 * r ^ 10 + 2 ^ 29 * r ^ 7) + Sc.C43 r 1 1 * (2 + r) + A₁ * (100 * r + C₉) := ⟨_, rfl⟩
  have K0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨μ, μ0, μ1, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 2 ∧ Kc * (μ + μ ^ 2) ≤ ε / (32 * r) := by
    refine ⟨min (1 / 2) (ε / (32 * r) / (2 * (Kc + 1))), by positivity, min_le_left _ _, ?_⟩
    set μ := min (1 / 2) (ε / (32 * r) / (2 * (Kc + 1)))
    have a : μ ≤ 1 / 2 := min_le_left _ _
    have b : μ ≤ ε / (32 * r) / (2 * (Kc + 1)) := min_le_right _ _
    have a0 : 0 < μ := by positivity
    rw [le_div_iff₀ (by positivity)] at b
    have a2 : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_left a0.le (by linarith)
    have a3 : Kc * (μ + μ ^ 2) ≤ Kc * (μ + μ) := by gcongr
    linarith
  refine ⟨min μ (min κ₁ (min (ε / 8) (1 / (1200 * r ^ 3)))), by positivity, (min_le_left _ _).trans (by linarith), fun {n t u d m K h η F} c hη hhP L hL hLP D hD1 hDP hD hQ hy hW hE hU => ?_⟩
  set κ := min μ (min κ₁ (min (ε / 8) (1 / (1200 * (r : ℝ) ^ 3)))) with hκ
  have κ0 : 0 < κ := by positivity
  have κμ : κ ≤ μ := min_le_left _ _
  have κκ : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have κε : κ ≤ ε / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have κr : κ ≤ 1 / (1200 * (r : ℝ) ^ 3) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have κ1 : κ ≤ 1 := by linarith
  have m0 := c.m0'
  have hh := c.hh
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 m0
  have P2' : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have Pge : 1 ≤ √(m : ℝ) := L1.trans (hLP.trans (mul_le_of_le_one_left P0.le κ1))
  have Pm : √(m : ℝ) ≤ m := (le_self_pow₀ Pge two_ne_zero).trans_eq P2'
  have κr' : 1200 * (r : ℝ) ^ 3 * κ ≤ 1 := by rw [le_div_iff₀ (by positivity)] at κr; linarith
  have Lm : 1200 * (r : ℝ) ^ 3 * L ≤ m := by
    calc _ ≤ 1200 * (r : ℝ) ^ 3 * (κ * √(m : ℝ)) := by gcongr
      _ = (1200 * (r : ℝ) ^ 3 * κ) * √(m : ℝ) := by ring
      _ ≤ 1 * m := by gcongr
      _ = _ := one_mul _
  have Lm' : 1200 * r ^ 3 * L ≤ m := by exact_mod_cast Lm
  have Lm'' : 12 * r ^ 3 * L ≤ m := le_trans (by gcongr; norm_num) Lm'
  have DP : D ≤ √(m : ℝ) := hDP.trans (mul_le_of_le_one_left P0.le κ1)
  have r23 : (r : ℝ) ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have η5 : 5 * (r : ℝ) ^ 2 * η ≤ 1 := by
    calc _ ≤ 5 * (r : ℝ) ^ 3 * κ := by have := c.η0; gcongr
      _ ≤ 1200 * (r : ℝ) ^ 3 * κ := by gcongr; norm_num
      _ ≤ 1 := κr'
  -- the clip
  have cb : (((r - 1) * L : ℕ) : ℝ) ≤ r * L := by push_cast; gcongr; exact_mod_cast Nat.sub_le _ _
  have r2 : (9 : ℝ) ≤ r ^ 2 := by nlinarith
  have clip : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r) := by
    rw [le_div_iff₀ (by positivity)]
    calc (((r - 1) * L : ℕ) : ℝ) * (64 * r) ≤ r * L * (64 * r) := mul_le_mul_of_nonneg_right cb (by positivity)
      _ = 64 * (r ^ 2 * L) := by ring
      _ ≤ 1200 * (r ^ 3 * L) := by gcongr; norm_num
      _ ≤ m := by linarith
  have clip' : (((r - 1) * L : ℕ) : ℝ) ≤ m / (32 * r) := clip.trans (by gcongr; norm_num)
  have clip3 : (((r - 1) * L : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 := by
    have rL : (r : ℝ) * L ≤ √(m : ℝ) := by
      calc _ ≤ (r : ℝ) ^ 3 * (κ * √(m : ℝ)) := by gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
        _ = ((r : ℝ) ^ 3 * κ) * √(m : ℝ) := by ring
        _ ≤ 1 * √(m : ℝ) := by gcongr; have : 0 ≤ (r : ℝ) ^ 3 * κ := by positivity
                               linarith
        _ = _ := one_mul _
    calc _ ≤ √(m : ℝ) ^ 3 := by gcongr; exact cb.trans rL
      _ ≤ √(m : ℝ) ^ 4 := pow_le_pow_right₀ Pge (by norm_num)
      _ = (√(m : ℝ) ^ 2) ^ 2 := by ring
      _ = _ := by rw [P2']
  -- notation
  obtain ⟨ET, hET⟩ : ∃ ET, ET = avg n m fun σ => (cutoff r m d K L F σ : ℝ) := ⟨_, rfl⟩
  obtain ⟨EW, hEW⟩ : ∃ EW, EW = avg n m fun σ => |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| := ⟨_, rfl⟩
  have mln : m < n := by have := c.N0'
                         have : (m : ℝ) < n := by linarith
                         exact_mod_cast this
  have pc : Centred m (cvec r m d K L F) := proj_centred (by exact_mod_cast m0) mln
  have a1 : 1 ≤ 2 + r * |ET| := by have := abs_nonneg ET; have : 0 ≤ (r : ℝ) * |ET| := by positivity
                                   linarith
  have D12 := hD 12 (by decide)
  rw [← hET] at hy hW
  rw [← hEW] at hW
  have g1 := c.psi_M clip hD1 DP hD pc hQ a1 hy
  have g2 := P1 c η5 hL Lm' hD1 DP D12 pc hQ a1 hy μ0.le μ1
  have r1 : 1 ≤ r := by omega
  have Wb : ∀ σ, |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| ≤ 2 * r ^ 2 * L := fun σ => by
    have h1 := cutoff_abs_clip (m := m) (d := d) (K := K) (F := F) r1 L σ
    have h2 := partner_abs (m := m) (d := d) (K := K) (F := F) r1 L (atCut r m d K L F σ)
    have h3 := abs_sub (cutoff r m d K L F σ : ℝ) (partnerMean r m d K L F (atCut r m d K L F σ))
    have h4 : ((r : ℝ) - 1) * L + L + (r - 1) * ((r - 1) * L + L) = r ^ 2 * L := by ring
    have : 0 ≤ (r : ℝ) ^ 2 * L := by positivity
    linarith
  have g3 := c.step_i η5 hL Lm'' hD1 D12 hQ Wb
  rw [← hET, ← hEW] at g3
  rw [← hET, ← hEW] at g2
  have g4 := P2 c (hη.trans κκ) (hhP.trans κκ) D hD1 (hDP.trans (by gcongr)) ((r - 1) * L) L (Nat.le_mul_of_pos_left _ (by omega)) clip3 clip'
    (fun σ => cutoff r m d K L F σ) (fun σ _ => ⟨by push_cast; exact cutoff_ge L σ, cutoff_le L σ⟩)
    (fun k hk => by rw [one_mul]; exact hD k (by simp only [mem_Icc] at hk ⊢; omega)) (upper m d K F L / weight n d m K) (by
      rw [div_mul_cancel₀ _ c.W0.ne']
      have := Sc.clip_mass c (L := L) (by exact_mod_cast clip'.trans c.K_ge)
      push_cast; exact_mod_cast this)
  have xD : |ET| ≤ D := by
    have := (avg_abs (n := n) (m := m) fun σ => (cutoff r m d K L F σ : ℝ)).trans (by simpa using hD 1 (by decide))
    rwa [← hET] at this
  have Y1 : (L : ℝ) ^ 2 * Real.exp (-(√(m : ℝ) / D * μ)) ≤ κ := by
    refine le_trans ?_ hE; gcongr
  have fin := num15 (μ := μ) r3 (abs_nonneg ET) xD P0 P2' hD1 (by linarith) hh.le κ0 κ1 hDP hLP hhP hC (by linarith : 0 ≤ A₁) C40 Y1 (by rw [hEW]; exact avg_nonneg fun _ _ => abs_nonneg _) hW g3
  rw [← hKc] at fin
  have E20 : 0 ≤ avg n m fun σ => (cutoff r m d K L F σ : ℝ) ^ 2 := avg_nonneg fun _ _ => sq_nonneg _
  have E2D : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) ≤ D ^ 2 := by simpa only [sq_abs] using hD 2 (by decide)
  have U0 : 0 ≤ upper m d K F L / weight n d m K := div_nonneg (sum_nonneg fun a _ => mul_nonneg (weight_nonneg _ _ _ _) (acc_nonneg F _)) c.W0.le
  have κμ2 : Kc * (κ + μ ^ 2) ≤ ε / (32 * r) := le_trans (by gcongr) hμ
  rw [← hET]
  refine absorb15 (ε₂ := Kc * (κ + μ ^ 2)) (δ := upper m d K F L / weight n d m K) r3 hh.le (v_pos r3) (v_inv_le r3) E20 E2D hε hε1 (by positivity) κμ2 U0 (hU.trans κε) ?_
  have x1 := (abs_le.1 g1).2
  have x2 := (abs_le.1 g2).2
  have e : -(h / v r) * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) = -(h / v r * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2)) := by ring
  rw [e] at g4
  linarith

end Last
