module

public import FixedProof.Scores.StepF
public import FixedProof.Scores.L39E

@[expose] public section

/-! # Proposition 47: (Step) in the last range -/

open Finset
open scoped BigOperators Classical
namespace Last
variable {r : ℕ}

/-- `m` is large when `η` is small -/
theorem Cut.log_ge {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))} (c : Cut r n t u d m K h η F) {ℓ : ℝ} (ℓ0 : 0 ≤ ℓ) (hη : η ≤ Real.exp (-ℓ)) : ℓ ≤ Real.log m := by
  have m0 := c.m0'
  have m1 := c.m_sq
  have η0 := c.η0
  rw [Real.le_log_iff_exp_le m0]
  have e : Real.exp (-ℓ) ^ 2 * m ≥ 1 := le_trans m1 (by gcongr)
  have e2 : Real.exp (-ℓ) * Real.exp ℓ = 1 := by rw [← Real.exp_add]; simp
  have x1 : 1 ≤ Real.exp ℓ := Real.one_le_exp ℓ0
  have x0 := Real.exp_pos ℓ
  calc Real.exp ℓ ≤ Real.exp ℓ ^ 2 * 1 := by rw [mul_one]; exact le_self_pow₀ x1 two_ne_zero
    _ ≤ Real.exp ℓ ^ 2 * (Real.exp (-ℓ) ^ 2 * m) := by gcongr
    _ = (Real.exp (-ℓ) * Real.exp ℓ) ^ 2 * m := by ring
    _ = m := by rw [e2]; ring

/-- the constants of the case distinction -/
theorem case_const {r C δ κ : ℝ} (r3 : 3 ≤ r) (hC : 1 ≤ C) (d0 : 0 < δ) (κ0 : 0 < κ) : ∃ c₀ ε : ℝ, 0 < c₀ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ε * (1 + C ^ 2 * c₀) ≤ κ * c₀ ∧ 2 * r * C ^ 2 * c₀ + (ε + C ^ 2 * c₀) ≤ δ := by
  have r0 : 0 < r := by linarith
  have C0 : 0 < C := by linarith
  obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = δ / (8 * r * C ^ 2) := ⟨_, rfl⟩
  have c0 : 0 < c₀ := by rw [hc]; positivity
  have e1 : r * (C ^ 2 * c₀) = δ / 8 := by rw [hc]; field_simp
  have w : 0 < C ^ 2 * c₀ := by positivity
  have e2 : C ^ 2 * c₀ ≤ δ / 8 := by rw [← e1]; exact le_mul_of_one_le_left w.le (by linarith)
  refine ⟨c₀, min 1 (min (δ / 2) (κ * c₀ / (1 + C ^ 2 * c₀))), c0, by positivity, min_le_left _ _, ?_, ?_⟩
  · have := (min_le_right 1 (min (δ / 2) (κ * c₀ / (1 + C ^ 2 * c₀)))).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  · have := (min_le_right 1 (min (δ / 2) (κ * c₀ / (1 + C ^ 2 * c₀)))).trans (min_le_left _ _)
    have e3 : 2 * r * C ^ 2 * c₀ = δ / 4 := by linear_combination 2 * e1
    rw [e3]; linarith

/-- the clip against `H` and `m` -/
theorem clip_H {r P m h L κ κc b : ℝ} (r3 : 3 ≤ r) (P1 : 1 ≤ P) (hm : P ^ 2 = m) (hh : 0 ≤ h) (hhP : h * P ≤ κ) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (hL : L ≤ κ * P) (L0 : 0 ≤ L) (hb : b ≤ r * L) (b0 : 0 ≤ b)
    (k1 : 2 * r * κ ≤ κc) (k2 : 1200 * r ^ 3 * κ ≤ 1) : b * (h + 1 / P) ≤ κc ∧ b * (200 * r ^ 2) ≤ m ∧ 12 * r ^ 3 * L ≤ m := by
  have P0 : 0 < P := by linarith
  have Pm : P ≤ m := hm ▸ le_self_pow₀ P1 two_ne_zero
  have r0 : 0 < r := by linarith
  have k3 : r ^ 3 * L ≤ m / 1200 := by
    calc r ^ 3 * L ≤ r ^ 3 * (κ * P) := by gcongr
      _ = (1200 * r ^ 3 * κ) * P / 1200 := by ring
      _ ≤ 1 * m / 1200 := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc b * (h + 1 / P) ≤ (r * (κ * P)) * (h + 1 / P) := by gcongr; exact hb.trans (by gcongr)
      _ = r * κ * (h * P) + r * κ := by field_simp
      _ ≤ r * κ * 1 + r * κ := by gcongr; exact hhP.trans κ1
      _ = 2 * r * κ := by ring
      _ ≤ _ := k1
  · calc b * (200 * r ^ 2) ≤ r * L * (200 * r ^ 2) := by gcongr
      _ = 200 * (r ^ 3 * L) := by ring
      _ ≤ m := by linarith [show 0 ≤ m by linarith]
  · have : 0 ≤ m := by linarith
    linarith

set_option maxHeartbeats 1600000 in
/-- **Proposition 47.** In the last range (Step) holds: there is `a`, depending on `r` alone, such that for `δ₀ ≤ δ₁(r)` and every `ε, D` the statement (Step) holds
as soon as `η` and `h √m` are small and `S (log m)^(a+3) ≤ √m`. -/
theorem prop47 (hr : 3 ≤ r) : ∃ (a : ℕ) (δ₁ : ℝ), 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ (ε : ℝ) (D : ℕ), 0 < ε → ∃ κ : ℝ, 0 < κ ∧
    ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ κ → h * √(m : ℝ) ≤ κ →
      (transition r m d K F δ₀ : ℝ) * Real.log m ^ (a + 3) ≤ √(m : ℝ) → StepAt r n m d K h F δ₀ ε D := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ⌈2 / η₁ r⌉₊ + 1 := ⟨_, rfl⟩
  have a2 : 2 ≤ a * η₁ r := by
    rw [← div_le_iff₀ (η₁_pos hr), ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have a1 : a ≠ 0 := by omega
  obtain ⟨δa, da, C₁, C11, Pa⟩ := Cut.moments12 hr
  obtain ⟨δb, db, Pb⟩ := Cut.predict hr
  obtain ⟨C₂', C20, Pb⟩ := Pb 1 le_rfl
  obtain ⟨δc, dc, Pc⟩ := step_core15 hr
  obtain ⟨δd, dd, Pd⟩ := Cut.tail_one hr
  obtain ⟨δe, de, Pe⟩ := lemma39_family hr
  obtain ⟨C₉, C90, Pe⟩ := Pe 1 le_rfl
  refine ⟨a, min δa (min δb (min δc (min δd δe))), by positivity, fun δ₀ δ0 hδ ε D ε0 => ?_⟩
  obtain ⟨g1, hδ⟩ := le_min_iff.1 hδ
  obtain ⟨g2, hδ⟩ := le_min_iff.1 hδ
  obtain ⟨g3, hδ⟩ := le_min_iff.1 hδ
  obtain ⟨g4, g5⟩ := le_min_iff.1 hδ
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + C₂' := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  obtain ⟨δ₄, d40, P45⟩ := lemma45 hr (ε := ε / (2 * C ^ 2)) (by positivity)
  obtain ⟨δx, hδx⟩ : ∃ δx, δx = min δ₄ (1 / 4) / (2 * r) := ⟨_, rfl⟩
  have dx0 : 0 < δx := by rw [hδx]; positivity
  have dx1 : r * δx ≤ δ₄ / 2 := by
    have : r * δx = min δ₄ (1 / 4) / 2 := by rw [hδx]; field_simp
    rw [this]; gcongr; exact min_le_left _ _
  have dx2 : r * δx ≤ 1 / 8 := by
    have : r * δx = min δ₄ (1 / 4) / 2 := by rw [hδx]; field_simp
    rw [this]; linarith [min_le_right δ₄ (1 / 4)]
  obtain ⟨D₀, κc, ηc, κc0, κc1, ηc0, Pc⟩ := Pc δ₀ δ0 g3 ε ε0
  obtain ⟨D₂, ηb, _, ηb0, Pb⟩ := Pb δ₀ δ0 g2 δ₄ d40
  obtain ⟨ηa, ηa0, Pa⟩ := Pa δ₀ δ0 g1
  obtain ⟨ηd, ηd0, Pd⟩ := Pd δ₀ 1 δ0 g4 one_pos le_rfl
  obtain ⟨ηe, ηe0, Pe⟩ := Pe δ₀ δ0 g5
  obtain ⟨c₀, ε', c00, ε'0, ε'1, q1, q2⟩ := case_const r3 C1 dx0 κc0
  obtain ⟨κd, κd0, κd1, P15⟩ := drift15 hr C90.le ε'0 ε'1
  obtain ⟨κl, κl0, κl1, Pl⟩ := Cut.labels hr (θ := 1 / 8) (by norm_num)
  have C2p : 0 < C₂ r := by have := E₀_pos (r := r); have := tl_pos (r := r) (c₂ r) (4 * r ^ 2); unfold C₂; positivity
  obtain ⟨ℓ₀, PT⟩ := clip_tail hr (c₂_pos hr) C2p κd0 a2
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min κd (min κl (min (κc / (2 * r)) (min δ₄ (min (1 / (1200 * (r : ℝ) ^ 3)) (min (1 / C₉) (δ₄ / (2 * C₉))))))) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨k1, k'⟩ := le_min_iff.1 hκ.le
  obtain ⟨k2, k'⟩ := le_min_iff.1 k'
  obtain ⟨k3, k'⟩ := le_min_iff.1 k'
  obtain ⟨k4, k'⟩ := le_min_iff.1 k'
  obtain ⟨k5, k'⟩ := le_min_iff.1 k'
  obtain ⟨k6, k7⟩ := le_min_iff.1 k'
  rw [le_div_iff₀ (by positivity)] at k3 k5 k6 k7
  have κ1 : κ ≤ 1 := k1.trans κd1
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ' = max (3 * C / κ) (max ℓ₀ (1 + D₀ + D + D₂)) := ⟨_, rfl⟩
  have ℓ'0 : 0 ≤ ℓ' := by rw [hℓ']; exact le_max_of_le_left (by positivity)
  refine ⟨min κ (min (Real.exp (-ℓ')) (min ηa (min ηb (min ηc (min ηd ηe))))), by positivity, fun {n t u d m K h η F} c hη hhP hS => ?_⟩
  obtain ⟨n1, hη⟩ := le_min_iff.1 hη
  obtain ⟨n2, hη⟩ := le_min_iff.1 hη
  obtain ⟨n3, hη⟩ := le_min_iff.1 hη
  obtain ⟨n4, hη⟩ := le_min_iff.1 hη
  obtain ⟨n5, hη⟩ := le_min_iff.1 hη
  obtain ⟨n6, n7⟩ := le_min_iff.1 hη
  replace hhP := hhP.trans (min_le_left _ _)
  have m0 := c.m0'
  have m0' : 0 < m := by exact_mod_cast m0
  have lg := c.log_ge ℓ'0 n2
  rw [hℓ'] at lg
  obtain ⟨l1, l2⟩ := max_le_iff.1 lg
  obtain ⟨l2, l3⟩ := max_le_iff.1 l2
  obtain ⟨_, S1, _, _, _, T1⟩ := Pd c n6
  obtain ⟨S, hSd⟩ : ∃ S, S = transition r m d K F δ₀ := ⟨_, rfl⟩
  rw [← hSd] at S1 hS T1
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈(S : ℝ) * Real.log m ^ a⌉₊ := ⟨_, rfl⟩
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := clip_num m0' rfl κ0 κ1 C1 S1 l1 hS hL
  have s1 : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 m0
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have CS1 : 1 ≤ C * S := by nlinarith
  have P1 : 1 ≤ √(m : ℝ) := CS1.trans (L4.trans (mul_le_of_le_one_left P0.le κ1))
  have Pm : √(m : ℝ) ≤ m := (le_self_pow₀ P1 two_ne_zero).trans_eq P2
  have hh := c.hh
  have bL : (((r - 1) * L : ℕ) : ℝ) ≤ r * L := by push_cast; gcongr; exact_mod_cast Nat.sub_le _ _
  obtain ⟨H1, H2, H3⟩ := clip_H (κc := κc) r3 P1 P2 hh.le hhP κ0 κ1 L3 (Nat.cast_nonneg L) bL (Nat.cast_nonneg _) (by linarith only [k3]) (by linarith only [k5])
  have H1' : (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ κc := H1
  have H11 := H1'.trans κc1
  have H3' : 12 * r ^ 3 * L ≤ m := by exact_mod_cast H3
  -- clip against `S`
  have lo : (1 : ℝ) ≤ Real.log m := by
    have : (0 : ℝ) ≤ D₀ + D + D₂ := by positivity
    linarith only [this, l3]
  have la : (1 + D₀ + D + D₂ : ℝ) ≤ Real.log m ^ a := l3.trans (le_self_pow₀ lo a1)
  have big : ∀ q : ℕ, (q : ℝ) ≤ 1 + D₀ + D + D₂ → q * S ≤ L := fun q hq => by
    have : (q : ℝ) * S ≤ L := le_trans (by gcongr; exact hq.trans la) L2
    exact_mod_cast this
  have u0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
  have u1 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have u2 : (0 : ℝ) ≤ D₂ := Nat.cast_nonneg _
  have b0 := big D₀ (by linarith only [u0, u1, u2])
  have b1 := big D (by linarith only [u0, u1, u2])
  have b2 := big D₂ (by linarith only [u0, u1, u2])
  have b3 := big 1 (by push_cast; linarith only [u0, u1, u2])
  rw [one_mul] at b3
  -- the inputs
  have mo : ∀ k ∈ Icc 1 12, avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ k) ≤ (C * S) ^ k := fun k hk => by
    refine (Pa c n3 L (hSd ▸ b3) H11 k hk).trans ?_
    rw [← hSd]; gcongr; linarith only [hC, C20]
  obtain ⟨pc, pm, pQ, pZ, _, _⟩ := Pb c n4 L (hSd ▸ b2) H11 (cvec r m d K L F) rfl
  rw [← hSd] at pQ pZ
  have pQ' : normSq (cvec r m d K L F) ≤ (C * S) ^ 2 := by
    refine pQ.trans ?_
    rw [mul_pow]; gcongr
    exact (show C₂' ≤ C by linarith only [hC, C11]).trans (le_self_pow₀ C1 two_ne_zero)
  have C9m : C₉ * S ≤ m := by
    calc C₉ * S ≤ C₉ * (C * S) := by gcongr; exact le_mul_of_one_le_left (by linarith only [s1]) C1
      _ ≤ C₉ * (κ * √(m : ℝ)) := by gcongr
      _ = (κ * C₉) * √(m : ℝ) := by ring
      _ ≤ 1 * m := by gcongr
      _ = _ := one_mul _
  obtain ⟨_, _, W⟩ := Pe c n7 L L1 H3' (hSd ▸ b3) H11 (hSd ▸ S1) (hSd ▸ C9m)
  rw [← hSd] at W
  have lab := Pl c (n1.trans k2) (hhP.trans k2) L1 H2 CS1 (L4.trans (by gcongr)) mo
  obtain ⟨ET, hET⟩ : ∃ ET, ET = avg n m fun σ => (cutoff r m d K L F σ : ℝ) := ⟨_, rfl⟩
  rw [← hET] at W lab
  have lab' : ∀ x, yOf m (cvec r m d K L F) x ≤ 1 + 1 / 8 ∧ r * ET - 1 / 8 ≤ yOf m (cvec r m d K L F) x := lab
  have cb : ∀ x, |cvec r m d K L F x| ≤ 2 + r * |ET| := fun x => by
    obtain ⟨x1, x2⟩ := lab' x
    have y1 : |yOf m (cvec r m d K L F) x| = |cvec r m d K L F x| := by unfold yOf; split_ifs <;> simp
    have y2 : -(r * |ET|) ≤ r * ET := by rw [← mul_neg]; gcongr; exact neg_abs_le _
    have y3 : 0 ≤ r * |ET| := by positivity
    rw [← y1]; exact abs_le.2 ⟨by linarith only [x2, y2], by linarith only [x1, y3]⟩
  have sm : (S : ℝ) ^ 2 / m ≤ (C * S) ^ 2 / m := by gcongr; exact le_mul_of_one_le_left (by linarith only [s1]) C1
  have sm2 : (C * S) ^ 2 / m ≤ κ := by
    rw [div_le_iff₀ m0]
    calc (C * S) ^ 2 ≤ (κ * √(m : ℝ)) ^ 2 := by gcongr
      _ = κ * κ * m := by rw [mul_pow, P2]; ring
      _ ≤ κ * 1 * m := by gcongr
      _ = _ := by ring
  have sm3 : C₉ * (S : ℝ) ^ 2 / m ≤ C₉ * ((C * S) ^ 2 / m) := by rw [mul_div_assoc]; gcongr
  have W' : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)|) ≤ r * |ET| + C₉ * ((C * S) ^ 2 / m) := by
    have : -(r * ET) ≤ r * |ET| := by rw [← mul_neg]; gcongr; exact neg_le_abs _
    linarith only [W, this, sm3]
  have LH : (L : ℝ) * HH h m ≤ 1 := by
    refine le_trans ?_ H11
    have : 0 < HH h m := by unfold HH; positivity
    gcongr; exact Nat.le_mul_of_pos_left _ (by omega)
  have tail := PT (m := m) (L := L) (S := S) l2 m0' (by omega) L2 (L3.trans ((mul_le_of_le_one_left P0.le κ1).trans Pm)) c.W0 (T1 L b3 LH).1
  have dr := P15 c (n1.trans k1) (hhP.trans k1) L1 (L3.trans (by gcongr)) CS1 (L4.trans (by gcongr)) mo pQ' (by rw [← hET]; exact cb) (by rw [← hET]; exact W')
    (le_trans (by gcongr) (L7.trans k1)) tail
  rw [← hET] at dr
  have E20 : 0 ≤ avg n m fun σ => (cutoff r m d K L F σ : ℝ) ^ 2 := avg_nonneg fun _ _ => sq_nonneg _
  have E2D : avg n m (fun σ => (cutoff r m d K L F σ : ℝ) ^ 2) ≤ (C * S) ^ 2 := by simpa only [sq_abs] using mo 2 (by decide)
  rcases case_num r3 hh.le C1 (v_pos r3) (v_inv_le r3) E2D E20 c00 κc0 ε'0 ε'1 q1 q2 dr with c1 | c2
  · obtain ⟨x, y, x1, x2, x3⟩ := Pc c n5 L (hSd ▸ b0) H1' H2 (by rw [← hET, ← hSd]; exact c1)
    exact ⟨L, x, y, hSd ▸ b1, H11, x1, x2, x3⟩
  · have rη : 5 * (r : ℝ) ^ 2 * η ≤ 1 := by
      calc _ ≤ 5 * (r : ℝ) ^ 2 * κ := by gcongr
        _ ≤ 1200 * (r : ℝ) ^ 3 * κ := by
            have : (r : ℝ) ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
            gcongr; norm_num
        _ ≤ 1 := by linarith only [k5]
    have W2 : avg n m (fun σ => min |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| 1) ≤ δ₄ := by
      refine (avg_mono fun σ _ => min_le_left _ _).trans (W.trans ?_)
      have z1 : r * -ET ≤ r * δx := by gcongr
      have z2 : C₉ * ((C * S) ^ 2 / m) ≤ C₉ * κ := by gcongr
      linarith only [z1, z2, sm3, dx1, k7]
    have hδ4 : h ≤ δ₄ := (le_mul_of_one_le_right hh.le P1).trans (hhP.trans k4)
    have z := P45 c rη L1 H3' CS1 (mo 12 (by decide)) pQ' hδ4 (L5.trans (by gcongr)) (L6.trans (by gcongr))
      (pZ.trans (by gcongr; exact le_mul_of_one_le_left (by linarith only [s1]) C1)) W2
    obtain ⟨x, y, x1, x2, x3⟩ := c.round_step pm (fun x => (lab' x).1.trans (by norm_num)) (fun x => by
      have := (lab' x).2
      have z1 : r * -ET ≤ r * δx := by gcongr
      linarith only [this, z1, dx2])
    refine ⟨L, x, y, hSd ▸ b1, H11, x1, x2, x3.trans ?_⟩
    rw [← hSd]
    calc _ ≤ 2 * (ε / (2 * C ^ 2) * (C * S) ^ 2) := by gcongr
      _ = ε * (S : ℝ) ^ 2 := by field_simp

end Last
