module

public import FixedProof.Last.TailsC
public import FixedProof.Last.Moments
public import FixedProof.Step.Light

@[expose] public section

/-! # Proposition 47: the clip, and the labels -/

open Finset
open scoped BigOperators Classical
namespace Last
variable {r : ℕ}

/-- numbers of the clip `L = ⌈S ℓ^a⌉`, `ℓ = log m` -/
theorem clip_num {m S L : ℕ} {a : ℕ} {ℓ κ C : ℝ} (hm : 0 < m) (hℓ : ℓ = Real.log m) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (hC : 1 ≤ C) (hS : 1 ≤ S)
    (l1 : 3 * C / κ ≤ ℓ) (hP : (S : ℝ) * ℓ ^ (a + 3) ≤ √(m : ℝ)) (hL : L = ⌈(S : ℝ) * ℓ ^ a⌉₊) :
    1 ≤ L ∧ ℓ ^ a * S ≤ L ∧ (L : ℝ) ≤ κ * √(m : ℝ) ∧ C * S ≤ κ * √(m : ℝ) ∧ C * S * ℓ ≤ κ * √(m : ℝ) ∧ L * (C * S) * ℓ ≤ κ * m ∧
      (L : ℝ) ^ 2 * Real.exp (-(√(m : ℝ) / (C * S) * κ)) ≤ κ := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have s1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have c3 : 3 * C ≤ κ * ℓ := by rw [div_le_iff₀ κ0] at l1; linarith
  have ℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) l1
  have ℓ3 : 3 ≤ ℓ := by nlinarith
  have a1 : 1 ≤ ℓ ^ a := one_le_pow₀ (by linarith)
  set P := √(m : ℝ) with hPd
  have P0 : 0 < P := Real.sqrt_pos.2 m0
  have P2 : P ^ 2 = m := Real.sq_sqrt m0.le
  have x1 : 1 ≤ (S : ℝ) * ℓ ^ a := by nlinarith
  have L1 : (S : ℝ) * ℓ ^ a ≤ L := hL ▸ Nat.le_ceil _
  have L2 : (L : ℝ) ≤ 2 * (S * ℓ ^ a) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (S : ℝ) * ℓ ^ a by positivity)
    rw [← hL] at this; linarith
  have Lr : (1 : ℝ) ≤ L := x1.trans L1
  have e1 : (S : ℝ) * ℓ ^ (a + 3) = S * ℓ ^ a * ℓ ^ 3 := by rw [pow_add]; ring
  rw [e1] at hP
  have q1 : (L : ℝ) * ℓ ^ 3 ≤ 2 * P := by
    calc _ ≤ 2 * (S * ℓ ^ a) * ℓ ^ 3 := by gcongr
      _ = 2 * (S * ℓ ^ a * ℓ ^ 3) := by ring
      _ ≤ _ := by gcongr
  have q2 : (S : ℝ) * ℓ ^ 3 ≤ P := by
    refine le_trans ?_ hP
    calc (S : ℝ) * ℓ ^ 3 = S * 1 * ℓ ^ 3 := by ring
      _ ≤ _ := by gcongr
  have k1 : 2 ≤ κ * ℓ := by linarith
  have sq1 : ℓ * 1 ≤ ℓ * ℓ := by gcongr; linarith
  have L3 : (L : ℝ) ≤ κ * P := by
    have : (L : ℝ) * 2 ≤ κ * P * 2 := by
      calc (L : ℝ) * 2 ≤ L * (κ * ℓ) := by gcongr
        _ = κ * (L * (ℓ * 1 * 1)) := by ring
        _ ≤ κ * (L * (ℓ * ℓ * ℓ)) := by gcongr <;> linarith
        _ = κ * (L * ℓ ^ 3) := by ring
        _ ≤ κ * (2 * P) := by gcongr
        _ = _ := by ring
    linarith
  have L4 : C * S * ℓ ≤ κ * P := by
    calc C * S * ℓ ≤ (κ * ℓ) * S * ℓ := by gcongr; linarith
      _ = κ * (S * (ℓ * ℓ * 1)) := by ring
      _ ≤ κ * (S * (ℓ * ℓ * ℓ)) := by gcongr; linarith
      _ = κ * (S * ℓ ^ 3) := by ring
      _ ≤ _ := by gcongr
  have L5 : C * S ≤ κ * P := by
    refine le_trans ?_ L4
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have L6 : L * (C * S) * ℓ ≤ κ * m := by
    calc _ = L * (C * S * ℓ) := by ring
      _ ≤ (κ * P) * (κ * P) := by gcongr
      _ = κ * κ * P ^ 2 := by ring
      _ ≤ κ * 1 * P ^ 2 := by gcongr
      _ = _ := by rw [P2, mul_one]
  refine ⟨by exact_mod_cast Lr, by linarith, L3, L5, L4, L6, ?_⟩
  have big : 2 * ℓ ≤ P / (C * S) * κ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc 2 * ℓ * (C * S) = (2 * C) * (S * (ℓ * 1)) := by ring
      _ ≤ (κ * ℓ) * (S * (ℓ * ℓ)) := mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)
      _ = κ * (S * ℓ ^ 3) := by ring
      _ ≤ κ * P := by gcongr
      _ = _ := by ring
  have em : Real.exp ℓ = m := by rw [hℓ, Real.exp_log m0]
  have e2 : Real.exp (-(P / (C * S) * κ)) ≤ 1 / (m : ℝ) ^ 2 := by
    calc _ ≤ Real.exp (-(2 * ℓ)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_neg, ← em, ← Real.exp_nat_mul]; norm_num
  have mb : 1 / κ ≤ m := by
    rw [← em, div_le_iff₀ κ0]
    have := Real.add_one_le_exp ℓ
    nlinarith
  have L7 : (L : ℝ) ^ 2 ≤ m := by
    calc _ ≤ (κ * P) ^ 2 := by gcongr
      _ = κ ^ 2 * m := by rw [mul_pow, P2]
      _ ≤ 1 * m := by gcongr; exact pow_le_one₀ κ0.le κ1
      _ = _ := one_mul _
  calc _ ≤ (m : ℝ) * (1 / (m : ℝ) ^ 2) := by gcongr
    _ = 1 / m := by field_simp
    _ ≤ κ := by rw [div_le_iff₀ m0]; rw [div_le_iff₀ κ0] at mb; linarith

/-- the tail beyond the clip is negligible -/
theorem clip_tail (hr : 3 ≤ r) {c C κ : ℝ} (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ) {a : ℕ} (ha : 2 ≤ a * η₁ r) : ∃ ℓ₀ : ℝ, ∀ {m L S : ℕ} {U W : ℝ}, ℓ₀ ≤ Real.log m → 0 < m → 0 < S →
    Real.log m ^ a * S ≤ L → (L : ℝ) ≤ m → 0 < W → U ≤ C * L * W * tl r c (L / S) → U / W ≤ κ := by
  refine ⟨max 1 (max (2 / c) (C / κ)), fun {m L S U W} h hm hS hL Lm hW hU => ?_⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  set ℓ := Real.log m with hℓ
  have ℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans h
  have ℓ2 : 2 / c ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans h)
  have ℓ3 : C / κ ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans h)
  rw [div_le_iff₀ hc] at ℓ2
  rw [div_le_iff₀ hκ] at ℓ3
  have h1 : tl r c (L / S) ≤ Real.exp (-(2 * ℓ)) := by
    refine (tl_anti hr hc.le (by positivity) ((le_div_iff₀ S0).2 hL)).trans ?_
    unfold tl
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : ℓ ^ (2 : ℝ) ≤ (ℓ ^ a) ^ η₁ r := by
      rw [← Real.rpow_natCast ℓ a, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le ℓ1 ha
    have e : ℓ ^ (2 : ℝ) = ℓ ^ 2 := by norm_cast
    rw [e] at this
    calc 2 * ℓ ≤ (ℓ * c) * ℓ := by gcongr
      _ = c * ℓ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have em : Real.exp ℓ = m := by rw [hℓ, Real.exp_log m0]
  rw [div_le_iff₀ hW]
  have h2 : (m : ℝ) * Real.exp (-(2 * ℓ)) = Real.exp (-ℓ) := by rw [← em, ← Real.exp_add]; ring_nf
  have h3 : C * Real.exp (-ℓ) ≤ κ := by
    have := Real.add_one_le_exp ℓ
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have tp : 0 ≤ tl r c (L / S) := (tl_pos _ _).le
  calc U ≤ _ := hU
    _ ≤ C * m * W * Real.exp (-(2 * ℓ)) := by gcongr
    _ = (C * (m * Real.exp (-(2 * ℓ)))) * W := by ring
    _ ≤ κ * W := by rw [h2]; gcongr

/-- **Lemma 32** at a cut with small numbers -/
theorem Cut.labels (hr : 3 ≤ r) {θ : ℝ} (hθ : 0 < θ) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
    Cut r n t u d m K h η F → η ≤ κ → h * √(m : ℝ) ≤ κ → ∀ {L : ℕ}, 1 ≤ L → (((r - 1) * L : ℕ) : ℝ) * (200 * r ^ 2) ≤ m → ∀ {D : ℝ}, 1 ≤ D → D ≤ κ * √(m : ℝ) →
    (∀ k ∈ Icc 1 12, avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ k) ≤ D ^ k) →
    ∀ x, yOf m (proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K)) x ≤ 1 + θ ∧
      r * avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) - θ ≤ yOf m (proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K)) x := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 ^ 17 * (r : ℝ) ^ 5 * (1 + √(r ^ 5 * (5 * r * 1))) ^ 2 + 5 * r * (4 * r + 2 + 12 * r) + 50 * r ^ 2 + 200 * r ^ 3 := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  refine ⟨min 1 (min (θ / C) (1 / C)), by positivity, min_le_left _ _, fun {n t u d m K h η F} c hη hhP L hL hLm D hD1 hDP hD x => ?_⟩
  set κ := min 1 (min (θ / C) (1 / C)) with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := min_le_left _ _
  have κθ : C * κ ≤ θ := by have := (min_le_right 1 (min (θ / C) (1 / C))).trans (min_le_left _ _); rw [le_div_iff₀ C0] at this; linarith
  have κC : C * κ ≤ 1 := by have := (min_le_right 1 (min (θ / C) (1 / C))).trans (min_le_right _ _); rw [le_div_iff₀ C0] at this; linarith
  have m0 := c.m0'
  have hh := c.hh
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 m0
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have z0 : 0 ≤ 2 ^ 17 * (r : ℝ) ^ 5 * (1 + √(r ^ 5 * (5 * r * 1))) ^ 2 := by positivity
  have z1 : 0 ≤ 5 * (r : ℝ) * (4 * r + 2 + 12 * r) := by positivity
  have z2 : 0 ≤ 50 * (r : ℝ) ^ 2 := by positivity
  have z3 : 0 ≤ 200 * (r : ℝ) ^ 3 := by positivity
  have rη : 200 * (r : ℝ) ^ 3 * η ≤ 1 := by
    calc _ ≤ C * κ := by have := c.η0; gcongr; rw [hC]; linarith
      _ ≤ 1 := κC
  have fr := c.frame rη hL hLm
  have t2 : 2 ≤ t := by
    by_contra hcon
    have : (t : ℝ) ≤ 1 := by exact_mod_cast (by omega : t ≤ 1)
    have a1 := c.t_ge
    have a2 := c.large
    have a3 : η ≤ 1 / 300 := c.η1
    have a4 : (0 : ℝ) < h * m := by positivity
    have a5 : 300 ≤ h * m := by nlinarith only [a2, a3, a4]
    have : (1 - 1 / 300) * (3 * (h * m)) ≤ (1 - η) * (r * h) * m := by
      calc _ ≤ (1 - η) * (r * (h * m)) := by gcongr <;> linarith only [a3, r3]
        _ = _ := by ring
    linarith only [this, a1, a5, ‹(t : ℝ) ≤ 1›]
  have q1 : D ^ 2 / m ≤ κ := by
    rw [div_le_iff₀ m0, ← P2]
    calc D ^ 2 ≤ (κ * √(m : ℝ)) ^ 2 := by gcongr
      _ = κ * κ * √(m : ℝ) ^ 2 := by ring
      _ ≤ κ * 1 * √(m : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hD' : h * D ≤ κ := by
    calc h * D ≤ h * (κ * √(m : ℝ)) := by gcongr
      _ = κ * (h * √(m : ℝ)) := by ring
      _ ≤ κ * 1 := by gcongr; exact hhP.trans κ1
      _ = κ := mul_one _
  obtain ⟨f, hf⟩ : ∃ f, f = Test.ofFamily m d K ((r - 1) * L) L F c.shifted := ⟨_, rfl⟩
  have fc : f.cut = cutoff r m d K L F := by rw [hf]; exact Test.cut_ofFamily r m d K L F c.shifted
  have sz : (m : ℝ) ≤ 2 * (szOf n m x : ℕ) := by
    unfold szOf; split
    · linarith only [m0]
    · rw [c.N_cast]; nlinarith only [c.hN, c.η1, m0]
  have sz0 : (0 : ℝ) < (szOf n m x : ℕ) := by linarith only [sz, m0]
  have is : 1 / ((szOf n m x : ℕ) : ℝ) ≤ 2 / m := by rw [div_le_div_iff₀ sz0 m0]; linarith
  have E2 : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) ≤ D ^ 2 := by simpa only [sq_abs] using hD 2 (by decide)
  have E1 : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)|) ≤ D := by simpa using hD 1 (by decide)
  have E4 : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 4) ≤ 1 * D ^ 4 := by
    rw [one_mul]
    refine le_trans (le_of_eq (avg_congr fun σ _ => ?_)) (hD 4 (by decide))
    exact ((by decide : Even 4).pow_abs _).symm
  have E10 : 0 ≤ avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)|) := avg_nonneg fun _ _ => abs_nonneg _
  have E20 : 0 ≤ avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) := avg_nonneg fun _ _ => sq_nonneg _
  constructor
  · have l := f.label_le fr x
    rw [fc] at l
    refine l.trans ?_
    have : 25 * r ^ 2 * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) / (szOf n m x : ℕ) ≤ θ := by
      calc _ = 25 * r ^ 2 * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) * (1 / (szOf n m x : ℕ)) := by ring
        _ ≤ 25 * r ^ 2 * D ^ 2 * (2 / m) := by gcongr
        _ = 50 * r ^ 2 * (D ^ 2 / m) := by ring
        _ ≤ 50 * r ^ 2 * κ := by gcongr
        _ ≤ C * κ := by gcongr; rw [hC]; linarith
        _ ≤ θ := κθ
    linarith only [this]
  · have htm := fr.hm
    have mn := fr.mn
    have l := f.le_label fr t2 (rep := range 2) (range_subset_range.mpr (by omega)) (card_range 2) (S := D) (Q := 1) (ε := 0) hD1 zero_le_one (by rw [fc]; exact E4) x
      (by rw [hf]; exact c.no_exc (by omega) (by omega) ⟨0, by omega, by simp⟩ _)
    rw [fc] at l
    refine le_trans ?_ l
    have dz : ((dzOf m t u x : ℕ) : ℝ) / (szOf n m x : ℕ) ≤ 2 * (r * h) := by
      rw [div_le_iff₀ sz0]
      unfold dzOf szOf; split
      · calc (t : ℝ) ≤ (1 + η) * (r * h) * m := c.t_le
          _ ≤ 2 * (r * h) * m := by gcongr; linarith [c.η1]
      · rw [c.N_cast]; push_cast; exact c.t_small.2.1
    have b1 : 5 * r * ((dzOf m t u x + 1) * avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)|) + 6 * r * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2)) / (szOf n m x : ℕ) ≤
        5 * r * (4 * r + 2 + 12 * r) * κ := by
      have D2 : D ≤ D ^ 2 := le_self_pow₀ hD1 two_ne_zero
      calc _ = 5 * r * (((dzOf m t u x : ℕ) : ℝ) / (szOf n m x : ℕ) * avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)|) + avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)|) * (1 / (szOf n m x : ℕ)) +
            6 * r * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) * (1 / (szOf n m x : ℕ))) := by ring
        _ ≤ 5 * r * (2 * (r * h) * D + D ^ 2 * (2 / m) + 6 * r * D ^ 2 * (2 / m)) := by gcongr; exact E1.trans D2
        _ = 5 * r * (2 * r * (h * D) + 2 * (D ^ 2 / m) + 12 * r * (D ^ 2 / m)) := by ring
        _ ≤ 5 * r * (2 * r * κ + 2 * κ + 12 * r * κ) := by gcongr
        _ ≤ 5 * r * (4 * r * κ + 2 * κ + 12 * r * κ) := by gcongr; norm_num
        _ = _ := by ring
    have b2 : 2 ^ 17 * (r : ℝ) ^ 5 * (1 + √(r ^ 5 * (5 * r * 1))) ^ 2 * D ^ 2 / m ≤ 2 ^ 17 * (r : ℝ) ^ 5 * (1 + √(r ^ 5 * (5 * r * 1))) ^ 2 * κ := by
      rw [mul_div_assoc]; gcongr
    have b3 : 0 ≤ (50 * (r : ℝ) ^ 2 + 200 * r ^ 3) * κ := by positivity
    have e : C * κ = 2 ^ 17 * (r : ℝ) ^ 5 * (1 + √(r ^ 5 * (5 * r * 1))) ^ 2 * κ + 5 * r * (4 * r + 2 + 12 * r) * κ + (50 * (r : ℝ) ^ 2 + 200 * r ^ 3) * κ := by rw [hC]; ring
    rw [e] at κθ
    linarith

end Last
