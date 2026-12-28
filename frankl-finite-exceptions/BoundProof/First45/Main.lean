module

public import BoundProof.First45.Bridge
public import BoundProof.First45.OneClass
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Finset LastStretch One31
namespace First45

/-- the conditions on `T` hold for large `T` -/
theorem large_T {w : ℝ} (w0 : 0 < w) : ∃ T₁ : ℕ, ∀ T : ℝ, T₁ ≤ T → 5 ≤ T ∧ 2 * Real.exp (1 - T/2) ≤ w^14 ∧
    Real.exp (-(2*T/35)) ≤ w ∧ 2 * Real.exp 3 * T * Real.exp (-(T/2)) ≤ w ∧ 6 * T * Real.exp (-(T/2)) ≤ 1 := by
  have h0 : Filter.Tendsto (fun T : ℝ => T/2) Filter.atTop Filter.atTop := Filter.tendsto_id.atTop_div_const (by norm_num)
  have h0' : Filter.Tendsto (fun T : ℝ => 2*T/35) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_div_const (by norm_num)
  have h1 : Filter.Tendsto (fun T : ℝ => 2 * Real.exp (1 - T/2)) Filter.atTop (nhds 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h0).const_mul (2 * Real.exp 1))
    rw [mul_zero] at this
    refine this.congr fun T => ?_
    rw [Function.comp_apply, sub_eq_add_neg, Real.exp_add, mul_assoc]
  have h2 : Filter.Tendsto (fun T : ℝ => Real.exp (-(2*T/35))) Filter.atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp h0'
  have h3 : Filter.Tendsto (fun T : ℝ => T * Real.exp (-(T/2))) Filter.atTop (nhds 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h0).const_mul 2
    rw [mul_zero] at this
    refine this.congr fun T => ?_
    rw [Function.comp_apply]; ring
  have h4 := h3.const_mul (2 * Real.exp 3); rw [mul_zero] at h4
  have h5 := h3.const_mul 6; rw [mul_zero] at h5
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 5).and ((h1.eventually_le_const (by positivity : 0 < w^14)).and
    ((h2.eventually_le_const w0).and ((h4.eventually_le_const w0).and (h5.eventually_le_const one_pos)))))
  obtain ⟨T₁, hT₁⟩ := exists_nat_ge a
  refine ⟨T₁, fun T hT => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := ha T (hT₁.trans hT)
  exact ⟨b1, b2, b3, by linarith, by linarith⟩

theorem rk_model (n d P K : ℕ) : rk n d P K ⊆ model n d P K := fun X hX => by
  obtain ⟨h1, h2, h3⟩ := mem_rk.mp hX
  exact mem_model.mpr ⟨h1, h2, h3.le⟩

open FranklLarge in

theorem shifted_case : ∃ T₁ r₁ : ℕ, 3 ≤ r₁ ∧ ∀ r t k n : ℕ, r₁ ≤ r → r ≤ 100*t → t ≤ k → r*k ≤ (r-1)*n →
    T₁*(n-t) ≤ r*(n-k) → n + t + r - 3 < 2*k → ∀ G : Finset (Finset (Fin n)), Admissible r t k G → Shifted G →
      best r t k n ≤ G.card → IsFrankl r t k G := by
  obtain ⟨δ₀, d0, r₀, HR⟩ := theoremR (1/4) (by norm_num) le_rfl
  set w := min (1/28) (δ₀/14) with hw
  have w0 : 0 < w := by positivity
  obtain ⟨T₁, HT⟩ := large_T w0
  refine ⟨T₁, max r₀ 3, le_max_right _ _, fun r t k n hr htr htk hk hT h1 G hG hs hbest => ?_⟩
  have hr0 := (le_max_left _ _).trans hr
  have hr3 := (le_max_right _ _).trans hr
  obtain ⟨hkn, hrd⟩ := LargeR.hyp hr3 hk
  obtain ⟨N, hN⟩ : ∃ N, n = N + t := ⟨n - t, by omega⟩
  have hNt : n - t = N := by omega
  set d := n - k with hd
  have d2 : 2*d < N := by omega
  have hN0 : 0 < N := by omega
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  rw [hNt] at hT
  have hTT : (T₁:ℝ) ≤ (r*d:ℝ)/N := by rw [le_div_iff₀ hNR]; exact_mod_cast hT
  obtain ⟨c0, c1, c2, c3, c4⟩ := HT _ hTT
  have H : Par w ((r*d:ℝ)/N) r t n N d :=
    ⟨w0, min_le_left _ _, by field_simp, c0, c1, c2, c3, c4, hN.symm, hr3, hN0, by omega, d2, hrd⟩
  have F := fam_co (by omega) hG hs
  have hGc : (G.image co).card = G.card := card_image_of_injective _ co_inj
  have hmo : ∀ j, r*j ≤ N → (frankl k j (initial n (t+r*j))).image co = model n d (N-r*j) j := fun j hj => by
    rw [image_model hkn (by omega), show n - (t+r*j) = N - r*j by omega]
  have hle : ∀ j, r*j ≤ N → (model n d (N-r*j) j).card ≤ G.card := fun j hj => by
    rw [← hmo j hj, card_image_of_injective _ co_inj]
    exact (Ma.frankl_le_best (by omega) (by omega)).trans hbest
  obtain ⟨K, hKd, hKt, hden⟩ := H.one_class F fun j h1 h2 => by
    rw [hGc]; exact (card_le_card (rk_model _ _ _ _)).trans (hle j h1)
  have hsm := H.small hKt; have hsm' := H.small' hKt
  have hdens := H.dens (j := K)
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hKd
  obtain ⟨P, hP⟩ : ∃ P, N = r*K + P := Nat.exists_eq_add_of_le (by omega)
  have hP' : N - r*K = P := by omega
  have hPR : (N:ℝ) = r*K + P := by rw [hP]; push_cast; ring
  have hgR : (d:ℝ) = K + g := by rw [hg]; push_cast; ring
  have hP0 : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hr0R : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have H2 : 5 * (P:ℝ) ≤ r * g := by
    rw [hPR, hgR] at hdens
    have : ((r:ℝ)*(K+g)/(r*K+P)) * P ≤ r*g := by convert hdens using 1 <;> ring
    refine le_trans ?_ this
    rw [hPR, hgR] at c0
    gcongr
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h] at H2; simp at H2; linarith
    · exact h
  have hd2R : 2*((K:ℝ)+g) < N := by rw [← hgR]; exact_mod_cast d2
  have hKK : K ≤ n - P := by have := Nat.le_mul_of_pos_left K (show 0 < r by omega); omega
  have hgP : g ≤ P := by omega
  rw [hP'] at hden
  have hmis : mis n P K g (G.image co) ≤ δ₀ := by
    have h2 := mis_eq (n := n) (P := P) (by omega) hKK hgP (G.image co)
    rw [← hg] at h2
    have h3 := card_sdiff_add_card_inter (rk n d P K) (G.image co)
    rw [inter_comm] at h3
    have h3 : (((rk n d P K) \ G.image co).card : ℝ) + (G.image co ∩ rk n d P K).card = (rk n d P K).card := by exact_mod_cast h3
    have hpos : (0:ℝ) < (rk n d P K).card := by
      rw [hg, card_rk (by omega)]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hKK) (Nat.choose_pos hgP)
    have hwd : 14*w ≤ δ₀ := by have := min_le_right (1/28) (δ₀/14); linarith
    have h4 : mis n P K g (G.image co) * (rk n d P K).card ≤ δ₀ * (rk n d P K).card := by
      rw [h2]; nlinarith
    exact le_of_mul_le_mul_right h4 hpos
  have hKt' : (r:ℝ)*K ≤ t := hKt.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)))
  rw [← hd, hg] at F
  have h5 := HR r t n K g P (G.image co) hr0 htr hg1 (by omega) (by linarith) (by linarith) (by
    have : (0:ℝ) ≤ K := Nat.cast_nonneg _
    linarith) F hmis
  rw [← hg, ← hP', hGc] at h5
  have h6 := h5.2 (le_antisymm h5.1 (hle K (by omega)))
  refine ⟨K, initial n (t+r*K), Ma.card_seg (by omega), image_injective co_inj ?_⟩
  rw [h6, hmo K (by omega)]

open FranklLarge in
/-- **Proposition 5.1** together with the reduction of Section 1.2 -/
theorem large_ratio : ∃ T₁ r₁ : ℕ, ∀ r t k n : ℕ, r₁ ≤ r → r ≤ 100*t → t ≤ k → r*k ≤ (r-1)*n →
    T₁*(n-t) ≤ r*(n-k) →
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  obtain ⟨T₁, r₁, h3, H⟩ := shifted_case
  refine ⟨T₁, r₁, fun r t k n hr htr htk hk hT => ?_⟩
  exact LargeR.conjecture (h3.trans hr) (by omega) htk hk fun h => H r t k n hr htr htk hk hT h

end First45
