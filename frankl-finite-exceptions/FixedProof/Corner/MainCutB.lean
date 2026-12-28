module

public import FixedProof.Corner.MainCut

@[expose] public section

/-! Lemma 7 (cut). -/
set_option maxRecDepth 8000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ : ℝ} {P : Dat r}

theorem ev_w (r : ℕ) (M : ℝ) : Ev r fun P => M ≤ P.w := (ev_t r M).imp fun P h => h.trans P.tw

/-- the bad transversals are few against the optimum -/
theorem small_bad (r : ℕ) (hr : 3 ≤ r) : ∃ C : ℝ, 1 ≤ C ∧ Ev r (RB C) ∧ ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ K : ℝ, K₁ ≤ K → Ev r fun P =>
    P.un ^ r * ((4 * C / P.h) ^ r * (P.w ^ 5 * Zz P (K * P.sg * P.w))) ≤ (P.w ^ 62)⁻¹ / 2 * Om r P.n P.t P.d ∧
    0 < (Om r P.n P.t P.d : ℝ) := by
  obtain ⟨C, hC, hR⟩ := row_bound r
  obtain ⟨κ, hκ, hL⟩ := lower_bound r
  obtain ⟨C₁, h1, hB⟩ := dat_bounds r
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC, hR, 1 + 600 * C₁ * (3 * r + 68), by have : 0 ≤ C₁ * (3 * r + 68) := by positivity
                                                     linarith, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (by have : 0 ≤ C₁ * (3 * r + 68) := by positivity
                                   linarith) hK
  refine (((hL.and hB).and (nice r (δ := 1 / 100) (by norm_num) le_rfl)).and (ev_w r (4 * C / κ))).imp
    fun P ⟨⟨⟨hL, hB⟩, N⟩, hw⟩ => ?_
  have hlog := hB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w0 := N.w0
  have w100 := N.w100
  have hh := N.h0
  have hu := P.un_pos
  have s0 := N.sg0
  have hO : 0 < (Om r P.n P.t P.d : ℝ) := lt_of_lt_of_le (by positivity) hL
  refine ⟨?_, hO⟩
  have hw1 : 1 / P.h ≤ P.w := by
    rw [div_le_iff₀ hh]
    have h1 := N.hw
    have := mul_le_mul_of_nonneg_right N.d1 (mul_pos w0 hh).le
    have := mul_pos w0 hh
    linarith
  have hZ : Zz P (K * P.sg * P.w) ≤ (P.w ^ (3 * r + 68))⁻¹ := by
    unfold Zz
    rw [← Real.exp_log (show 0 < P.w ^ (3 * r + 68) by positivity), ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff, Real.log_pow]
    have e : P.h ^ 2 * (K * P.sg * P.w) ^ 2 / (600 * P.w) = K ^ 2 * (P.sg ^ 2 * (P.w * P.h ^ 2)) / 600 := by field_simp
    rw [e, le_div_iff₀ (by norm_num)]
    have h2 : 600 * C₁ * (3 * r + 68) ≤ K ^ 2 := by
      have : K ≤ K ^ 2 := by nlinarith
      linarith
    have h3 : 0 ≤ P.sg ^ 2 * (P.w * P.h ^ 2) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 600 * (3 * (r:ℝ) + 68) by positivity)
    push_cast
    linarith
  have s1 : √(P.w + 1) ≤ P.w := by rw [Real.sqrt_le_left w0.le]; nlinarith
  have hO2 : P.un ^ r * (κ / P.w) ^ r ≤ Om r P.n P.t P.d := by
    refine le_trans ?_ hL
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ r
    have e : P.un * (κ / P.w) = κ * P.un / P.w := by ring
    rw [e]
    have : 0 < √(P.w + 1) := Real.sqrt_pos.mpr (by linarith)
    gcongr
  rw [div_le_iff₀ hκ] at hw
  have a1 : (4 * C / P.h) ^ r ≤ (κ / P.w) ^ r * P.w ^ (3 * r) := by
    have e : P.w ^ (3 * r) = (P.w ^ 3) ^ r := by rw [pow_mul]
    rw [e, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ r
    have e2 : κ / P.w * P.w ^ 3 = P.w * κ * P.w := by field_simp
    rw [e2]
    calc 4 * C / P.h = 4 * C * (1 / P.h) := by ring
      _ ≤ P.w * κ * P.w := by gcongr
  have a2 : P.w ^ 5 * Zz P (K * P.sg * P.w) * P.w ^ (3 * r) ≤ (P.w ^ 62)⁻¹ / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hZ (show 0 ≤ P.w ^ 5 * P.w ^ (3 * r) by positivity)
    have e : P.w ^ 5 * P.w ^ (3 * r) * (P.w ^ (3 * r + 68))⁻¹ = (P.w ^ 62)⁻¹ / P.w := by
      rw [pow_add]; field_simp
    rw [e] at h2
    have h3 : (P.w ^ 62)⁻¹ / P.w ≤ (P.w ^ 62)⁻¹ / 2 := by gcongr; linarith
    linarith
  have Z0 : 0 < Zz P (K * P.sg * P.w) := Real.exp_pos _
  calc _ ≤ P.un ^ r * ((κ / P.w) ^ r * P.w ^ (3 * r) * (P.w ^ 5 * Zz P (K * P.sg * P.w))) := by gcongr
    _ = (P.un ^ r * (κ / P.w) ^ r) * (P.w ^ 5 * Zz P (K * P.sg * P.w) * P.w ^ (3 * r)) := by ring
    _ ≤ Om r P.n P.t P.d * ((P.w ^ 62)⁻¹ / 2) := by gcongr
    _ = _ := mul_comm _ _

set_option maxHeartbeats 800000 in
/-- **Lemma 7** (cut) -/
theorem cut (r : ℕ) (K₀ : ℝ) : ∃ K : ℝ, K₀ ≤ K ∧ 1 ≤ K ∧ Ev r fun P => ∀ D : Fin r → Finset (Finset ℕ), Rows P.n P.t P.d D →
    ∏ i, (D i).card = Om r P.n P.t P.d → ∃ m ≤ P.n, P.w + K * P.sg * P.w ≤ m ∧ (m:ℝ) ≤ P.w + 2 * (K * P.sg * P.w) ∧
      ∃ S : Fin r → Finset (Finset ℕ), Tm P.t m S ∧ (∀ i, ∀ I ∈ S i, (I.card : ℝ) ≤ P.x m + 5 * K * P.sg * P.t) ∧
      (∀ i, dd (D i) (lift P.n P.d m (S i)) ≤ P.chi * (D i).card) ∧ (∀ i, 0 < (D i).card) := by
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨max K₀ 1, le_max_left _ _, le_max_right _ _, Ev.of fun P => absurd P.r3 hr⟩
  obtain ⟨C, hC, hR, K₁, hK1, h⟩ := small_bad r hr
  obtain ⟨K, hKd⟩ : ∃ K, K = max K₀ K₁ := ⟨_, rfl⟩
  have hK0 : K₀ ≤ K := hKd ▸ le_max_left _ _
  have hK1' : K₁ ≤ K := hKd ▸ le_max_right _ _
  have K1 : 1 ≤ K := hK1.trans hK1'
  have hK00 : 0 < K := by linarith
  refine ⟨K, hK0, K1, ((((hR.and (h K hK1')).and (nice r (δ := 1 / 100) (by norm_num) le_rfl)).and
    (ev_w r (4 * r + 20))).and (ev_sg r (δ := 1 / (4 * K)) (by positivity))).imp
    fun P ⟨⟨⟨⟨hR, hs, O0⟩, N⟩, hwr⟩, hsK⟩ D hD hO => ?_⟩
  have w0 := N.w0
  have w100 := N.w100
  have hh := N.h0
  have s0 := N.sg0
  have hr0 := P.r0
  obtain ⟨T, hT⟩ : ∃ T, T = K * P.sg * P.w := ⟨_, rfl⟩
  rw [← hT] at hs
  have T0 : 0 < T := by rw [hT]; positivity
  have T1 : 1 ≤ T := by
    have h1 := N.sw
    have : 0 < P.sg * P.w := by positivity
    have h2 : 1 * (P.sg * P.w) ≤ K * (P.sg * P.w) := by gcongr
    rw [hT]; linarith
  have Tw : T ≤ P.w / 4 := by
    rw [le_div_iff₀ (by positivity)] at hsK
    have := mul_le_mul_of_nonneg_right hsK w0.le
    rw [hT]; linarith
  rw [← hT]
  set m := ⌈P.w + T⌉₊ with hm
  have m1 : P.w + T ≤ m := Nat.le_ceil _
  have m2' : (m:ℝ) < P.w + T + 1 := Nat.ceil_lt_add_one (by linarith)
  have m2 : (m:ℝ) ≤ P.w + 2 * T := by linarith
  have hmn : m ≤ P.n := by
    have h1 := N.wn
    have h2 : (1 / 2 + 1 / 100) * (P.n:ℝ) ≤ 0.51 * P.n := mul_le_mul_of_nonneg_right (by norm_num) P.n0.le
    have : (m:ℝ) ≤ P.n := by linarith [P.n0]
    exact_mod_cast this
  classical
  have hO' : ∏ i, ((D i).card : ℝ) = Om r P.n P.t P.d := by exact_mod_cast hO
  let D' : Fin r → Finset (Finset ℕ) := fun i => (D i).filter fun A => ¬ Bad P T m A
  let S : Fin r → Finset (Finset ℕ) := fun i => (range m).powerset.filter fun J => ∃ A ∈ D' i, ∀ j ≤ m, sz j J ≤ sz j A
  have hS : Tm P.t m S := by
    refine ⟨fun i => filter_subset _ _, fun i J hJ J' hJ' h => ?_, fun J hJ => ?_⟩
    · obtain ⟨-, A, hA, h3⟩ := mem_filter.mp hJ
      exact mem_filter.mpr ⟨mem_powerset.mpr hJ', A, hA, fun j hj => (h j hj).trans (h3 j hj)⟩
    · choose A hA h3 using fun i => (mem_filter.mp (hJ i)).2
      obtain ⟨j, h4, h5⟩ := hD.2 A fun i => (mem_filter.mp (hA i)).1
      have hj : (j:ℝ) < P.w + T := by
        by_contra hcon; push Not at hcon
        have h6 : ∀ i, j < r * sz j (A i) + P.t := fun i => by
          by_contra h; push Not at h
          exact (mem_filter.mp (hA i)).2 (Or.inl ⟨j, h4, hcon, h⟩)
        have h7 : ∑ _i : Fin r, j < ∑ i, (r * sz j (A i) + P.t) :=
          sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => h6 i
        rw [sum_add_distrib, ← mul_sum] at h7
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h7
        rw [← mul_add] at h7
        exact absurd (Nat.lt_of_mul_lt_mul_left h7) (by omega)
      have hjM : j ≤ m := by exact_mod_cast (by linarith : (j:ℝ) ≤ m)
      exact ⟨j, hjM, le_trans (by gcongr with i; exact h3 i j hjM) h5⟩
  have hsub : ∀ i, D' i ⊆ lift P.n P.d m (S i) := fun i A hA => by
    refine mem_lift.mpr ⟨hD.1 i (mem_filter.mp hA).1, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, A, hA,
      fun j hj => (sz_trace hj A).le⟩⟩
  have cardD : ∀ i, ((D i).card : ℝ) = (D' i).card + (D i \ D' i).card := fun i => by
    have := card_sdiff_add_card_eq_card (filter_subset _ _ : D' i ⊆ D i)
    rw [add_comm]; exact_mod_cast this.symm
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (P.w ^ 62)⁻¹ := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  rw [← hε] at hs
  have lossD : ∀ i, ((D i \ D' i).card : ℝ) ≤ ε * (D i).card := fun i => by
    have hB : D i \ D' i ⊆ D i := sdiff_subset
    refine row_event i O0 (by rw [hO']; linarith) ?_ ε0.le
    refine (bad_total N hC hR T0 Tw hmn m1 m2 hD.1 i fun A hA => ?_).trans hs
    obtain ⟨g1, g2⟩ := mem_update hB hA
    refine ⟨g1, hD.2 A g1, ?_⟩
    obtain ⟨g3, g4⟩ := mem_sdiff.mp g2
    by_contra h; exact g4 (mem_filter.mpr ⟨g3, h⟩)
  -- `ε` against `χ`
  have εχ : (4 * r + 20) * ε ≤ P.chi := by
    have : P.chi = P.w ^ 2 * ε := by rw [hε]; unfold Dat.chi; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ ε0.le
    calc 4 * (r:ℝ) + 20 ≤ P.w := hwr
      _ ≤ P.w ^ 2 := by nlinarith
  have rε : r * ε ≤ 1 / 100 := by
    have := N.chi1
    have : 0 < r * ε := by positivity
    linarith
  have p1 : (1 - r * ε) * (Om r P.n P.t P.d : ℝ) ≤ ∏ i, ((D' i).card : ℝ) := by
    have ε1 : ε ≤ 1 := by
      have : 1 * ε ≤ r * ε := by have := P.r3'; gcongr; linarith
      linarith
    have h3 := prod_scale (X := fun i => ((D i).card : ℝ)) (Y := fun i => ((D' i).card : ℝ)) (x := ε)
      ε1 (fun i => by positivity) fun i => by have := cardD i; have := lossD i; linarith
    rwa [hO'] at h3
  have Dpos : ∀ i, 0 < (D i).card := fun i => by
    have h1 : ∏ i, (D i).card ≠ 0 := by
      rw [hO]; have : (0:ℝ) < Om r P.n P.t P.d := O0
      exact (by exact_mod_cast this : 0 < Om r P.n P.t P.d).ne'
    exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mp h1 i (mem_univ _))
  refine ⟨m, hmn, m1, m2, S, hS, fun i I hI => ?_, fun i => ?_, Dpos⟩
  · obtain ⟨h1, A, hA, h2⟩ := mem_filter.mp hI
    have h3 : I.card = sz m I := by unfold sz; rw [inter_eq_left.mpr (mem_powerset.mp h1)]
    have h4 := h2 m le_rfl
    have h5 : ¬ (P.x m + 4 * (P.h * T) ≤ sz m A) := fun h => (mem_filter.mp hA).2 (Or.inr h)
    push Not at h5
    have h6 : (I.card : ℝ) ≤ sz m A := by rw [h3]; exact_mod_cast h4
    have h7 : P.w * P.h ≤ 1.25 * (P.t / r) := by
      have h8 := N.t2
      have := mul_pos w0 hh
      linarith
    have h8 : P.t / (r:ℝ) ≤ P.t := div_le_self P.t0.le (by linarith [P.r3'])
    have h9 : 4 * (P.h * T) ≤ 5 * K * P.sg * P.t := by
      have h10 := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h8 (by norm_num))) (show 0 ≤ 4 * (K * P.sg) by positivity)
      rw [hT]; linarith
    linarith
  · have h3 := squeeze O0 (by linarith : r * ε < 1) (fun i => by positivity : ∀ i, (0:ℝ) ≤ (D' i).card)
      (fun i => Nat.cast_le.mpr (card_le_card (hsub i))) ((hS.rows hmn).le') p1 i
    have h4 : ((lift P.n P.d m (S i)).card : ℝ) ≤ (1 + 2 * (r * ε)) * (D' i).card := by
      have : 0 < r * ε := by positivity
      have : (1:ℝ) ≤ (1 + 2 * (r * ε)) * (1 - r * ε) := by nlinarith
      calc _ ≤ ((1 + 2 * (r * ε)) * (1 - r * ε)) * ((lift P.n P.d m (S i)).card : ℝ) :=
            le_mul_of_one_le_left (by positivity) this
        _ = (1 + 2 * (r * ε)) * ((1 - r * ε) * ((lift P.n P.d m (S i)).card : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have h5 : ((lift P.n P.d m (S i)).card : ℝ) = (D' i).card + (lift P.n P.d m (S i) \ D' i).card := by
      rw [add_comm]; exact_mod_cast (card_sdiff_add_card_eq_card (hsub i)).symm
    have h6 : ((D i \ lift P.n P.d m (S i)).card : ℝ) ≤ (D i \ D' i).card :=
      Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl (hsub i)))
    have h7 : ((lift P.n P.d m (S i) \ D i).card : ℝ) ≤ (lift P.n P.d m (S i) \ D' i).card :=
      Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl (filter_subset _ _)))
    have h8 : ((D' i).card : ℝ) ≤ (D i).card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have h9 := lossD i
    have h11 : 2 * (r * ε) * ((D' i).card : ℝ) ≤ 2 * (r * ε) * (D i).card := by gcongr
    have h12 := mul_le_mul_of_nonneg_right εχ (show (0:ℝ) ≤ (D i).card by positivity)
    have : 0 ≤ r * ε * (D i).card := by positivity
    have : 0 ≤ ε * (D i).card := by positivity
    unfold dd
    linarith

end Corner
