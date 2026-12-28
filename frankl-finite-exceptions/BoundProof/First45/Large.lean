module

public import BoundProof.First45.Main
public import BoundProof.First45.CaseFour

@[expose] public section

open Finset LastStretch One31
namespace First45

open FranklLarge in
theorem shifted_large_t (σ : ℝ) (s0 : 0 < σ) (s1 : σ < 1) : ∃ C : ℕ, 3 ≤ C ∧ ∀ r t k n : ℕ, C ≤ r → C*r ≤ t → t ≤ k → r*k ≤ (r-1)*n →
    (n:ℝ) - t ≤ (1-σ)*r*((n:ℝ)-k) → n + t + r - 3 < 2*k → ∀ G : Finset (Finset (Fin n)), Admissible r t k G → Shifted G →
      best r t k n ≤ G.card → IsFrankl r t k G := by
  obtain ⟨T₁, r₁, -, H1⟩ := shifted_case
  have hσ : 0 < 1 - σ := by linarith
  obtain ⟨C, HC⟩ := case_four (τ := 1/(1-σ)) (T₁ := (T₁:ℝ)+1) (by rw [lt_div_iff₀ hσ]; linarith) (by
    have : (0:ℝ) ≤ T₁ := Nat.cast_nonneg _
    linarith)
  refine ⟨C + r₁ + 3, by omega, fun r t k n hr htr htk hk hT h1 G hG hs hbest => ?_⟩
  have hr3 : 3 ≤ r := by omega
  have hCt : C*r ≤ t := (Nat.mul_le_mul_right r (by omega)).trans htr
  have hrt : r ≤ t := (Nat.le_mul_of_pos_left r (by omega)).trans htr
  by_cases hbig : T₁*(n-t) ≤ r*(n-k)
  · exact H1 r t k n (by omega) (by omega) htk hk hbig h1 G hG hs hbest
  push Not at hbig
  obtain ⟨hkn, hrd⟩ := LargeR.hyp hr3 hk
  obtain ⟨N, hN⟩ : ∃ N, n = N + t := ⟨n - t, by omega⟩
  have hNt : n - t = N := by omega
  have hdR : ((n-k:ℕ):ℝ) = n - k := Nat.cast_sub hkn
  set d := n - k with hd
  rw [hNt] at hbig
  have hNR : (n:ℝ) = N + t := by exact_mod_cast hN
  have Rg : Reg (1/(1-σ)) ((T₁:ℝ)+1) C r t n N d := by
    refine ⟨by omega, hCt, hr3, hN.symm, by omega, ?_, ?_, by omega, hrd⟩
    · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hσ, hdR]
      rw [hNR] at hT ⊢; linarith
    · have : (r:ℝ)*d ≤ T₁*N := by exact_mod_cast hbig.le
      have : (0:ℝ) ≤ N := Nat.cast_nonneg _
      linarith
  have F := fam_co (by omega) hG hs
  have hGc : (G.image co).card = G.card := card_image_of_injective _ co_inj
  have hmo : ∀ j, r*j ≤ N → (frankl k j (initial n (t+r*j))).image co = model n d (N-r*j) j := fun j hj => by
    rw [image_model hkn (by omega), show n - (t+r*j) = N - r*j by omega]
  obtain ⟨K, hK, hDK⟩ := HC r t n N d (G.image co) Rg F fun j hj => by
    rw [← hmo j hj, card_image_of_injective _ co_inj, hGc]
    exact (Ma.frankl_le_best (by omega) (by omega)).trans hbest
  exact ⟨K, initial n (t+r*K), Ma.card_seg (by omega), image_injective co_inj (by rw [hDK, hmo K hK])⟩

open FranklLarge in
/-- **Corollary 8.1** for large `t / r` -/
theorem large_t (σ : ℝ) (s0 : 0 < σ) (s1 : σ < 1) : ∃ C : ℕ, ∀ r t k n : ℕ, C ≤ r → C*r ≤ t → t ≤ k → r*k ≤ (r-1)*n →
    (n:ℝ) - t ≤ (1-σ)*r*((n:ℝ)-k) →
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  obtain ⟨C, h3, H⟩ := shifted_large_t σ s0 s1
  refine ⟨C, fun r t k n hr htr htk hk hT => ?_⟩
  have : r ≤ t := (Nat.le_mul_of_pos_left r (by omega)).trans htr
  exact LargeR.conjecture (h3.trans hr) (by omega) htk hk fun h => H r t k n hr htr htk hk hT h

end First45
