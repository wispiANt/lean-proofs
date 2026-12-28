module

public import FixedProof.Scores.ExM

@[expose] public section

/-! # Lemma 45, steps (1) and (2), with the numbers of a family, on two label sets -/

open Finset
open scoped BigOperators Classical

namespace Last

/-- the bound for steps (1), (2) with all constants -/
noncomputable def e45 (r : ℕ) (δ ρ : ℝ) : ℝ := 28 * δ + 2 ^ 9 * (r : ℝ) ^ 2 * √δ + 2 ^ 24 * (r : ℝ) ^ 6 * δ + 2 ^ 22 * (ρ + 1) * (r : ℝ) ^ 5 * δ + 4 / ρ ^ 2

/-- the step bounds in terms of `r`, `D`, `m` -/
theorem step_num {r M : ℕ} {D : ℝ} (r3 : (3 : ℝ) ≤ r) (hD : 0 < D) (hM : 0 < M) :
    (0 ≤ aF r D (1 / (4 * r)) M ∧ aF r D (1 / (4 * r)) M ≤ 2 ^ 15 * r ^ 5 * D / M) ∧ (0 ≤ sF r D (1 / (4 * r)) M ∧ sF r D (1 / (4 * r)) M ≤ 2 ^ 22 * r ^ 6 * D ^ 2 / M) ∧
    (0 ≤ aH r D (1 / (4 * r)) (2 / (1 / (4 * r) * M)) (D ^ 2) M ∧ aH r D (1 / (4 * r)) (2 / (1 / (4 * r) * M)) (D ^ 2) M ≤ 2 ^ 15 * r ^ 5 * D / M) ∧
    (0 ≤ sH r D (1 / (4 * r)) (2 / (1 / (4 * r) * M)) (D ^ 2) M ∧ sH r D (1 / (4 * r)) (2 / (1 / (4 * r) * M)) (D ^ 2) M ≤ 2 ^ 22 * r ^ 6 * D ^ 2 / M) := by
  have m0 : (0 : ℝ) < M := by exact_mod_cast hM
  have r0 : (0 : ℝ) < r := by linarith
  have p4 : (1 / (4 * r) : ℝ) ^ 4 * M = M / (256 * r ^ 4) := by field_simp; norm_num
  have pβ : 2 / (1 / (4 * r) * (M : ℝ)) = 8 * r / M := by field_simp; norm_num
  have h5 : (r : ℝ) ≤ r ^ 5 := by have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 1 ≤ 5); rwa [pow_one] at this
  have h6 : (r : ℝ) ≤ r ^ 6 := by have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 1 ≤ 6); rwa [pow_one] at this
  have x1 : (r : ℝ) * (D / M) ≤ r ^ 5 * (D / M) := mul_le_mul_of_nonneg_right h5 (by positivity)
  have x2 : (r : ℝ) * (D ^ 2 / M) ≤ r ^ 6 * (D ^ 2 / M) := mul_le_mul_of_nonneg_right h6 (by positivity)
  have ea : aF r D (1 / (4 * r)) M = 2 ^ 14 * (r ^ 5 * (D / M)) := by unfold aF; rw [p4]; field_simp; norm_num
  have es : sF r D (1 / (4 * r)) M = 1572864 * (r ^ 6 * (D ^ 2 / M)) := by unfold sF; rw [p4]; field_simp; norm_num
  have ea' : aH r D (1 / (4 * r)) (2 / (1 / (4 * r) * M)) (D ^ 2) M = 2 ^ 14 * (r ^ 5 * (D / M)) + 40 * (r * (D / M)) := by
    unfold aH; rw [ea, pβ, Real.sqrt_sq hD.le]; ring
  have es' : sH r D (1 / (4 * r)) (2 / (1 / (4 * r) * M)) (D ^ 2) M = 2 * (1572864 * (r ^ 6 * (D ^ 2 / M)) + 32 * (r * (D ^ 2 / M))) := by
    unfold sH; rw [es, pβ]; ring
  have ta : (2 : ℝ) ^ 15 * r ^ 5 * D / M = 32768 * (r ^ 5 * (D / M)) := by ring
  have ts : (2 : ℝ) ^ 22 * r ^ 6 * D ^ 2 / M = 4194304 * (r ^ 6 * (D ^ 2 / M)) := by ring
  rw [ea', es', ea, es, ta, ts]
  have z1 : 0 ≤ (r : ℝ) * (D / M) := by positivity
  have z2 : 0 ≤ (r : ℝ) * (D ^ 2 / M) := by positivity
  generalize (r : ℝ) * (D / M) = a at *
  generalize (r : ℝ) * (D ^ 2 / M) = b at *
  generalize (r : ℝ) ^ 5 * (D / M) = a' at *
  generalize (r : ℝ) ^ 6 * (D ^ 2 / M) = b' at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {R : ℤ} {c : Fin n → ℝ} {D δ ρ : ℝ}

/-- the numbers -/
structure Nums (U V : Finset (Fin n)) (f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop) (r : ℕ) (B L κ e R : ℤ) (c : Fin n → ℝ) (D δ ρ : ℝ) : Prop where
  H : Hyp U V f r B L κ e (1 / (4 * r)) R c (D ^ 2) (2 / (1 / (4 * r) * U.card)) D
  m2 : (300 : ℝ) ≤ U.card
  mr : 16 * (r : ℝ) ≤ 0.99 * U.card
  mN : 0.99 * (U.card : ℝ) ≤ V.card
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 100
  hρ : 0 < ρ
  hB : (B : ℝ) ≤ r * L
  hBm : 2 * (B : ℝ) ≤ U.card
  d1 : D * Real.log U.card ≤ δ * √U.card
  d2 : L * D * Real.log U.card ≤ δ * U.card
  hW : dev U V f B L κ e c ≤ δ * D ^ 2
  hT : mis U V f r B L κ e ≤ δ
  θ1 : |th r κ B U.card| ≤ 14 * r * δ
  θ2 : |(r - 1) * ((e : ℝ) / (V.card - (e + B))) - 1| ≤ 14 * r * δ

/-- the number of swaps on a side with `M` labels -/
noncomputable def ks (r M : ℕ) : ℕ := ⌊(M : ℝ) / (8 * r)⌋₊

theorem Nums.err (N : Nums U V f r B L κ e R c D δ ρ) {x y : ℝ} (hx : x ≤ (2 ^ 5 * (r : ℝ) ^ 2) ^ 2 * δ) (hy : y ≤ 2) :
    err45 (mis U V f r B L κ e) x (aF r D (1 / (4 * r)) U.card) (sF r D (1 / (4 * r)) U.card) (aH r D (1 / (4 * r)) (2 / (1 / (4 * r) * U.card)) (D ^ 2) U.card)
        (sH r D (1 / (4 * r)) (2 / (1 / (4 * r) * U.card)) (D ^ 2) U.card) y ρ B (ks r U.card) ≤ e45 r δ ρ := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast N.H.hn.hr
  have hD1 := N.H.hD1
  have m2 := N.m2
  have mr := N.mr
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨b1, b2⟩, ⟨b3, b4⟩⟩ := step_num (r := r) (M := U.card) r3 (by linarith : 0 < D) N.H.hU
  exact err45_le r3 hD1 (by linarith) N.δ0.le N.hρ a1 a2 a3 a4 b1 b2 b3 b4 (floor_bounds (by linarith) (by linarith)).2.1 N.H.hn.LB.1 N.hB N.hBm N.d1 N.d2 N.hT hx hy

theorem y_num {D M : ℝ} {k : ℕ} (hD : 0 < D) (hM : 0 < M) (hk : (k : ℝ) ≤ M) : 1 / (2 * D ^ 2) * (k * (4 * (D ^ 2 / M))) ≤ 2 := by
  have : 1 / (2 * D ^ 2) * (k * (4 * (D ^ 2 / M))) = 2 * (k / M) := by field_simp; ring
  rw [this]; have : (k : ℝ) / M ≤ 1 := by rw [div_le_one hM]; exact hk
  linarith

/-- integer inequalities between the sizes -/
theorem Nums.ints (N : Nums U V f r B L κ e R c D δ ρ) :
    (2 * ks r U.card : ℤ) + 1 + B ≤ κ ∧ (ks r U.card : ℤ) + e + B + 1 ≤ V.card ∧ (ks r V.card : ℤ) + B ≤ e ∧ (ks r V.card + ks r U.card : ℤ) + e + B + 1 ≤ V.card ∧
      κ + B + ks r U.card ≤ (U.card : ℤ) ∧ 0 < ks r U.card ∧ 0 < ks r V.card ∧ (ks r U.card : ℝ) ≤ U.card ∧ (ks r V.card : ℝ) ≤ V.card ∧ (V.card : ℝ) / (16 * r) ≤ ks r V.card ∧
      0 ≤ κ ∧ 0 ≤ e := by
  have hn := N.H.hn
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have r0 : (0 : ℝ) < r := by linarith
  have m2 := N.m2
  have mr := N.mr
  have mN := N.mN
  obtain ⟨k1, -, k3⟩ := floor_bounds (M := U.card) r0 (by linarith)
  obtain ⟨k1', k2', k3'⟩ := floor_bounds (M := V.card) r0 (by linarith)
  have nk1 := hn.k1
  have nk2 : (r : ℝ) * κ + 1 ≤ U.card := by exact_mod_cast hn.k2
  have nk1' := hn.k1'
  have nk2' := hn.k2'
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast hn.LB.1
  have hR : (2 : ℝ) * r * B + r + 3 ≤ R := by exact_mod_cast hn.hR
  have rB : 3 * (B : ℝ) ≤ r * B := mul_le_mul_of_nonneg_right r3 B0
  have pm : 1 / (4 * r) * (U.card : ℝ) = 2 * (U.card / (8 * r)) := by field_simp; norm_num
  have pN : 1 / (4 * r) * (V.card : ℝ) = 2 * (V.card / (8 * r)) := by field_simp; ring
  rw [pm] at nk1
  rw [pN] at nk1' nk2'
  have h1 : (U.card : ℝ) / (8 * r) ≤ 1.02 * (V.card / (8 * r)) := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have z1 : (U.card : ℝ) / (8 * r) ≤ U.card := div_le_self (by positivity) (by linarith)
  have z2 : (V.card : ℝ) / (8 * r) ≤ V.card := div_le_self (by positivity) (by linarith)
  have z3 : (0 : ℝ) ≤ V.card / (8 * r) := by positivity
  have z4 : (0 : ℝ) ≤ U.card / (8 * r) := by positivity
  change ((ks r U.card : ℕ) : ℝ) ≤ _ at k1
  change ((ks r V.card : ℕ) : ℝ) ≤ _ at k1'
  have e0 : (0 : ℝ) ≤ e := by linarith
  have κ0 : (0 : ℝ) ≤ κ := by linarith
  have ee : 2 * (e : ℝ) ≤ (r - 1) * e := mul_le_mul_of_nonneg_right (by linarith) e0
  have kk : 3 * (κ : ℝ) ≤ r * κ := mul_le_mul_of_nonneg_right r3 κ0
  refine ⟨?_, ?_, ?_, ?_, ?_, k3, k3', by linarith, by linarith, k2', by exact_mod_cast κ0, by exact_mod_cast e0⟩
  · exact_mod_cast (by linarith : (2 : ℝ) * ks r U.card + 1 + B ≤ κ)
  · exact_mod_cast (by linarith : (ks r U.card : ℝ) + e + B + 1 ≤ V.card)
  · exact_mod_cast (by linarith : (ks r V.card : ℝ) + B ≤ e)
  · exact_mod_cast (by linarith : (ks r V.card + ks r U.card : ℝ) + e + B + 1 ≤ V.card)
  · exact_mod_cast (by linarith : (κ : ℝ) + B + ks r U.card ≤ U.card)

theorem Nums.half (N : Nums U V f r B L κ e R c D δ ρ) : 0 ≤ 1 / (2 * D ^ 2) ∧ 1 / (2 * D ^ 2) ≤ 1 / 2 := by
  have D2 : 1 ≤ D ^ 2 := one_le_pow₀ N.H.hD1
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩

theorem Nums.inside (N : Nums U V f r B L κ e R c D δ ρ) : ∃ (t : ℕ) (h1 : 0 + ks r U.card ≤ U.card) (h2 : t + ks r U.card ≤ U.card), 0 + ks r U.card ≤ t ∧
    1 - e45 r δ ρ ≤ E2 U V fun w _ => ∑ S : Finset (Fin (ks r U.card)), Sc.wt (1 / (2 * D ^ 2)) S *
      Real.cos (2 * Real.pi * ∑ s ∈ S, (c (w (at' _ _ t h2 s)) - c (w (at' _ _ 0 h1 s)))) := by
  obtain ⟨i1, i2, -, -, i6, k3, -, km, -, -, κ0, -⟩ := N.ints
  have hB := N.H.hn.LB.1
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast N.H.hn.hr
  have hD1 := N.H.hD1
  have U0 : (0 : ℝ) < U.card := by exact_mod_cast N.H.hU
  have tt : (((κ + B).toNat : ℕ) : ℤ) = κ + B := Int.toNat_of_nonneg (by linarith)
  have k0 : (0 : ℤ) ≤ ks r U.card := by positivity
  have g1 : 0 + ks r U.card ≤ U.card := by zify; linarith
  have g2 : (κ + B).toNat + ks r U.card ≤ U.card := by zify; rw [tt]; exact i6
  refine ⟨_, g1, g2, by zify; rw [tt]; linarith, ?_⟩
  refine le_trans (sub_le_sub_left (N.err ?_ ?_) 1) (inside45 N.H k3 i1 i2 tt g1 g2 N.hρ N.half.1 N.half.2)
  · exact x_num r3 (by linarith) U0 (by positivity) km (E2_nonneg fun _ _ => sq_nonneg _) N.hW N.δ0.le (by linarith [N.δ1]) N.θ1
  · exact y_num (by linarith) U0 km

theorem Nums.outside (N : Nums U V f r B L κ e R c D δ ρ) : ∃ (t : ℕ) (h1 : 0 + ks r V.card ≤ V.card) (h2 : t + ks r V.card ≤ V.card), 0 + ks r V.card ≤ t ∧
    1 - e45 r δ ρ ≤ E2 U V fun _ w' => ∑ S : Finset (Fin (ks r V.card)), Sc.wt (1 / (2 * D ^ 2)) S *
      Real.cos (2 * Real.pi * ∑ s ∈ S, (c (w' (at' _ _ t h2 s)) - c (w' (at' _ _ 0 h1 s)))) := by
  obtain ⟨i1, i2, i4, i5, -, k3, k3', -, km', -, κ0, e0⟩ := N.ints
  have hB := N.H.hn.LB.1
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast N.H.hn.hr
  have hD1 := N.H.hD1
  have V0 : (0 : ℝ) < V.card := by linarith [N.m2, N.mN]
  have tt : (((e + B + 1).toNat : ℕ) : ℤ) = e + B + 1 := Int.toNat_of_nonneg (by linarith)
  have k0 : (0 : ℤ) ≤ ks r U.card := by positivity
  have g1 : 0 + ks r V.card ≤ V.card := by zify; linarith
  have g2 : (e + B + 1).toNat + ks r V.card ≤ V.card := by zify; rw [tt]; linarith
  refine ⟨_, g1, g2, by zify; rw [tt]; linarith, ?_⟩
  refine le_trans (sub_le_sub_left (N.err ?_ ?_) 1) (outside45 N.H (by exact_mod_cast V0) k3' k3 (by linarith) i4 i5 tt g1 g2 N.hρ N.half.1 N.half.2)
  · exact x_num r3 (by linarith) V0 (by positivity) km' (E2_nonneg fun _ _ => sq_nonneg _) N.hW N.δ0.le (by linarith [N.δ1]) N.θ2
  · exact y_num (by linarith) V0 km'

end Last
