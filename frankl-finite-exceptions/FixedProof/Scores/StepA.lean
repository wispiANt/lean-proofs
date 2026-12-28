module

public import FixedProof.Scores.L41D

@[expose] public section

/-! # Proposition 47, step (i): `E (T - Z₀)²` in terms of `E |T - F(X_T)|` -/

open Finset
open scoped BigOperators Classical
namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the score at the cutoff and at rank `0` -/
theorem Cut.TZ (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12) (hQ : normSq (cvec r m d K L F) ≤ D ^ 2) :
    avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (chain m d σ K)) ^ 2) ≤
      avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (atCut r m d K L F σ)) ^ 2) + 2 ^ 15 * r ^ 2 * D ^ 2 * (D + L) / m := by
  have hn : NumO r (IU n m).card (OV n m).card (BL r L) L K ((d : ℤ) - K) (p1 r) (RR r L) := (c.numO hη hL hLm).1
  have hUV := (c.numO hη hL hLm).2
  have hmn : m ≤ n := by have := c.hdm; omega
  have m0 := c.m0'
  have N0 := c.N0'
  have r3 := c.r3
  have r0 : (0 : ℝ) < r := by linarith
  have cU : (IU n m).card = m := card_IU hmn
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  have nest : Nest (OV n m) (BL r L) L (famT n m (BL r L) L F) := famT_nest c.shifted hB (by positivity)
  have m1 : 0 < m := by exact_mod_cast m0
  have n1 : m < n := by have : (m : ℝ) < n := by linarith
                        exact_mod_cast this
  have pc : Centred m (cvec r m d K L F) := proj_centred m1 n1
  have sub : ∀ I : Finset (Fin n), ∑ x ∈ I, cvec r m d K L F x ^ 2 ≤ D ^ 2 := fun I =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => sq_nonneg _).trans hQ
  have D0 : 0 < D := by linarith
  have hz := hn.siz (by rw [cU]; exact m1) hUV
  rw [c.bridge hη hL hLm fun T _ _ _ _ => |(T : ℝ)| ^ 12] at hD
  have k := (abs_le.1 (TZ_transfer nest hn.toNum hD1 hD ⟨pc.1, pc.2, sub _, sub _⟩ (by rw [Real.sqrt_sq D0.le]) hz)).2
  rw [n2_sq, n2_sq] at k
  have g1 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (chain m d σ K)) ^ 2) = _ :=
    (congrArg (avg n m) (funext fun σ => by rw [lin_parts (m := m) (cvec r m d K L F)])).trans (c.bridge hη hL hLm fun T _ _ X Y => ((T : ℝ) - zs (cvec r m d K L F) X Y) ^ 2)
  have g2 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (atCut r m d K L F σ)) ^ 2) = _ :=
    (congrArg (avg n m) (funext fun σ => by rw [lin_parts (m := m) (cvec r m d K L F)])).trans (c.bridge hη hL hLm fun T X Y _ _ => ((T : ℝ) - zs (cvec r m d K L F) X Y) ^ 2)
  rw [g1, g2]
  have e : 2112 * D ^ 2 * (D + (BL r L : ℤ)) * (2 / (p1 r * (IU n m).card)) ≤ 2 ^ 15 * r ^ 2 * D ^ 2 * (D + L) / m := by
    have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have b : ((BL r L : ℤ) : ℝ) ≤ r * L := by unfold BL; push_cast; gcongr; exact_mod_cast Nat.sub_le _ _
    have b' : D + (BL r L : ℤ) ≤ r * (D + L) := by nlinarith
    rw [cU]; unfold p1
    calc _ ≤ 2112 * D ^ 2 * (r * (D + L)) * (2 / (1 / (4 * r) * m)) := by gcongr
      _ = 16896 * r ^ 2 * D ^ 2 * (D + L) / m := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have k' := le_trans (sub_le_iff_le_add'.1 k) (add_le_add_right e _)
  exact k'

/-- pointwise: `(T - Z)² ≤ (F - Z)² + 2 M |T - F| + (2 R / M) (T - Z)²` -/
theorem split_sq {T Z G M R : ℝ} (hM : 0 < M) (hW : |T - G| ≤ R) : (T - Z) ^ 2 ≤ (G - Z) ^ 2 + (2 * M * |T - G| + 2 * R / M * (T - Z) ^ 2) := by
  have h1 : (T - Z) ^ 2 ≤ (G - Z) ^ 2 + 2 * (|T - Z| * |T - G|) := by
    rw [← abs_mul]; nlinarith [le_abs_self ((T - Z) * (T - G)), sq_nonneg (T - G)]
  have h2 : |T - Z| * |T - G| ≤ M * |T - G| + R / M * (T - Z) ^ 2 := by
    have w0 := abs_nonneg (T - G)
    have z0 := abs_nonneg (T - Z)
    have R0 := w0.trans hW
    rcases le_total |T - Z| M with h | h
    · have := mul_le_mul_of_nonneg_right h w0
      have : 0 ≤ R / M * (T - Z) ^ 2 := by positivity
      linarith
    · have a : |T - Z| ≤ (T - Z) ^ 2 / M := by rw [le_div_iff₀ hM, ← sq_abs (T - Z), sq]; gcongr
      calc _ ≤ (T - Z) ^ 2 / M * R := by gcongr
        _ = R / M * (T - Z) ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have e : 2 * R / M * (T - Z) ^ 2 = 2 * (R / M * (T - Z) ^ 2) := by ring
  rw [e]; linarith

/-- **Step (i) of Proposition 47** -/
theorem Cut.step_i (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12) (hQ : normSq (cvec r m d K L F) ≤ D ^ 2)
    (hR : ∀ σ, |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| ≤ 2 * r ^ 2 * L) :
    avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (chain m d σ K)) ^ 2) ≤
      96 * r ^ 2 * L * avg n m (fun σ => |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)|) +
        22 * (r * |avg n m fun σ => (cutoff r m d K L F σ : ℝ)| + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m) ^ 2 + 2 ^ 28 * r ^ 7 * D ^ 2 * (D + L) / m := by
  have a := c.TZ hη hL hLm hD1 hD hQ
  have b := c.lemma41 hη hL hLm hD1 hD hQ
  have r3 := c.r3
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have m0 := c.m0'
  have M0 : 0 < 24 * (r : ℝ) ^ 2 * L := by positivity
  have k : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (atCut r m d K L F σ)) ^ 2) ≤ _ :=
    avg_mono fun σ _ => split_sq (Z := lin (cvec r m d K L F) (atCut r m d K L F σ)) M0 (hR σ)
  rw [avg_add, avg_add, avg_mul, avg_mul] at k
  have e : 2 * (2 * (r : ℝ) ^ 2 * L) / (24 * r ^ 2 * L) = 1 / 6 := by field_simp; norm_num
  rw [e] at k
  have r27 : (r : ℝ) ^ 2 ≤ r ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have t1 : 2 ^ 15 * r ^ 2 * D ^ 2 * (D + L) / m ≤ 2 ^ 15 * r ^ 7 * D ^ 2 * (D + L) / m := by gcongr
  have t2 : 0 ≤ (r : ℝ) ^ 7 * D ^ 2 * (D + L) / m := by positivity
  have e1 : 2 ^ 15 * r ^ 7 * D ^ 2 * (D + L) / m = 2 ^ 15 * (r ^ 7 * D ^ 2 * (D + L) / m) := by ring
  have e2 : 2 ^ 26 * r ^ 7 * D ^ 2 * (D + L) / m = 2 ^ 26 * (r ^ 7 * D ^ 2 * (D + L) / m) := by ring
  have e3 : 2 ^ 28 * r ^ 7 * D ^ 2 * (D + L) / m = 2 ^ 28 * (r ^ 7 * D ^ 2 * (D + L) / m) := by ring
  rw [e1] at t1
  rw [e2] at b
  rw [e3]
  linarith

end Last
