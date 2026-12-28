module

public import FixedProof.Corner.CalcGb
public import FixedProof.Corner.MainGb
public import FixedProof.Corner.DescBMix

@[expose] public section

/-! Layer against cube on one unit interval, the continuous part of the end comparison (6.3).
`ratio_pos`: if `f'/g'` decreases, then at the same point `f` has done the larger part of its way. `lay_anti`: the density of the
layer grows at most like `e^{ℓy}`. The density of the cube grows at least like `e^{ℓy}` (`DescBCube`). -/
open Finset
namespace Corner

theorem moment1 {c : ℕ → ℝ} {ρ : ℝ} (h0 : ∀ j, 0 ≤ c j) (hρ0 : 0 ≤ ρ) (k : ℕ) (h : ∀ j, j + 1 < k → c (j + 1) ≤ ρ * c j) :
    (1 - ρ) * ∑ j ∈ range k, ((j:ℝ) + 1) * c j ≤ ∑ j ∈ range k, c j := by
  have key : ∀ n, n + 1 ≤ k → (1 - ρ) * ∑ j ∈ range n, ((j:ℝ) + 1) * c j + n * c n ≤ ∑ j ∈ range n, c j := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have a := ih (by omega)
      have b := mul_le_mul_of_nonneg_left (h n (by omega)) (show (0:ℝ) ≤ n + 1 by positivity)
      rw [sum_range_succ, sum_range_succ]
      push_cast
      have := h0 n
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have a := key n le_rfl
  rw [sum_range_succ, sum_range_succ]
  have := h0 n
  have : 0 ≤ ρ * (((n:ℝ) + 1) * c n) := by positivity
  linarith

theorem ratio_pos {f g f' g' : ℝ → ℝ} {a b X : ℝ} (haX : a ≤ X) (hXb : X ≤ b) (hf : ∀ y ∈ Set.Icc a b, HasDerivAt f (f' y) y)
    (hg : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y) (g0 : ∀ y ∈ Set.Icc a b, 0 < g' y)
    (hm : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f' y * g' x ≤ f' x * g' y) :
    (g X - g a) * (f b - f a) ≤ (f X - f a) * (g b - g a) := by
  rcases haX.eq_or_lt with rfl | h1
  · simp
  rcases hXb.eq_or_lt with rfl | h2
  · linarith
  have sub1 : Set.Icc a X ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hXb
  have sub2 : Set.Icc X b ⊆ Set.Icc a b := Set.Icc_subset_Icc haX le_rfl
  obtain ⟨c, hc, e1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' h1 (fun y hy => (hf y (sub1 hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf y (sub1 (Set.Ioo_subset_Icc_self hy))) g g' (fun y hy => (hg y (sub1 hy)).continuousAt.continuousWithinAt)
    (fun y hy => hg y (sub1 (Set.Ioo_subset_Icc_self hy)))
  obtain ⟨d, hd, e2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' h2 (fun y hy => (hf y (sub2 hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf y (sub2 (Set.Ioo_subset_Icc_self hy))) g g' (fun y hy => (hg y (sub2 hy)).continuousAt.continuousWithinAt)
    (fun y hy => hg y (sub2 (Set.Ioo_subset_Icc_self hy)))
  have mc := sub1 (Set.Ioo_subset_Icc_self hc)
  have md := sub2 (Set.Ioo_subset_Icc_self hd)
  have h := hm c mc d md (hc.2.le.trans hd.1.le)
  have gc := g0 c mc
  have gd := g0 d md
  have mono : ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x < y → 0 < g y - g x := fun x y hx hy hxy => by
    have sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope g g' hxy (fun u hu => (hg u (sub hu)).continuousAt.continuousWithinAt)
      (fun u hu => hg u (sub (Set.Ioo_subset_Icc_self hu)))
    have := g0 z (sub (Set.Ioo_subset_Icc_self hz))
    rw [e] at this
    exact (div_pos_iff_of_pos_right (by linarith)).1 this
  have g1 := mono a X ⟨le_rfl, haX.trans hXb⟩ ⟨haX, hXb⟩ h1
  have g2 := mono X b ⟨haX, hXb⟩ ⟨haX.trans hXb, le_rfl⟩ h2
  -- `f X - f a = p (g X - g a)`, `f b - f X = q (g b - g X)`, `q ≤ p`
  have p1 : f X - f a = f' c / g' c * (g X - g a) := by field_simp; linarith
  have p2 : f b - f X = f' d / g' d * (g b - g X) := by field_simp; linarith
  have pq : f' d / g' d ≤ f' c / g' c := by rw [div_le_div_iff₀ gd gc]; exact h
  have := mul_le_mul_of_nonneg_right pq (mul_pos g1 g2).le
  have e3 : f b - f a = (f X - f a) + (f b - f X) := by ring
  have e4 : g b - g a = (g X - g a) + (g b - g X) := by ring
  rw [e3, e4, p1, p2]
  linarith

/-! ### The layer -/

theorem gb_step (N : ℕ) (y : ℝ) : gb N (y - 1) * (N + 1 - y) = gb N y * y := by
  have a := gb_pred' N y; have b := gb_pred N y
  have : (N:ℝ) + 1 ≠ 0 := by positivity
  rw [a, b]; field_simp

section
variable {m N t k : ℕ} {D : ℝ}

/-- the density of the layer -/
noncomputable def lden (m N t : ℕ) (D y : ℝ) : ℝ := ∑ l ∈ range (t + 1), f0 m N D (y - l) * (gb m (y - l) * gb N (D - (y - l)))

theorem lay_der {y : ℝ} (h : ∀ l ∈ range (t + 1), Pp m N D (y - l)) :
    HasDerivAt (fun y => ∑ l ∈ range (t + 1), gb m (y - l) * gb N (D - (y - l))) (lden m N t D y) y := by
  refine HasDerivAt.fun_sum fun l hl => ?_
  exact ((dWgb (h l hl)).2).comp_sub_const y (l:ℝ)

theorem lden_der {y : ℝ} (h : ∀ l ∈ range (t + 1), Pp m N D (y - l)) :
    HasDerivAt (lden m N t D) (∑ l ∈ range (t + 1), (f1 m N D (y - l) + f0 m N D (y - l) ^ 2) * (gb m (y - l) * gb N (D - (y - l)))) y := by
  unfold lden
  refine HasDerivAt.fun_sum fun l hl => ?_
  refine (((df0 (h l hl)).comp_sub_const y (l:ℝ)).fun_mul ((dWgb (h l hl)).2.comp_sub_const y (l:ℝ))).congr_deriv ?_
  ring

theorem f0_step {z : ℝ} (z0 : 0 < z) (h1 : z < m + 1) (h2 : z < D + 1) (h3 : 0 < N - D + z) :
    f0 m N D (z - 1) = f0 m N D z + (1 / (m - z + 1) + 1 / z + 1 / (D - z + 1) + 1 / (N - D + z)) := by
  unfold f0
  have a1 := psi_add_one (x := m - z + 1) (by linarith)
  have a2 := psi_add_one z0
  have a3 := psi_add_one (x := D - z + 1) (by linarith)
  have a4 := psi_add_one h3
  rw [show (m:ℝ) - (z - 1) + 1 = m - z + 1 + 1 by ring, show z - 1 + 1 = z by ring, show D - (z - 1) + 1 = D - z + 1 + 1 by ring,
    show N - D + (z - 1) + 1 = N - D + z by ring, a1, a2, a3, a4]
  ring

/-- **slope of the layer density.** `ρ` decay of the atoms, `B` steps of `f0`, `a` lower and `ℓ - γ` upper bound of `f0`. -/
theorem lay_anti {ρ ρ' B a ℓ γ : ℝ} (hkt : t + 2 ≤ k) (hkm : k ≤ m) (hkD : (k:ℝ) ≤ D) (hND : D < N) (hρ0 : 0 ≤ ρ) (ha : 0 < a)
    (hρ' : ρ * (a + B) ≤ ρ' * a) (hBγ : B ≤ γ * (1 - ρ')) (hρ1 : ρ' < 1)
    (hW : ∀ z : ℝ, 1 ≤ z → z ≤ k → z * (N - D + z) ≤ ρ * ((m - z + 1) * (D - z + 1)))
    (hB : ∀ z : ℝ, (k:ℝ) - 1 - t ≤ z → z ≤ k → 1 / (m - z + 1) + 1 / z + 1 / (D - z + 1) + 1 / (N - D + z) ≤ B)
    (hfl : ∀ z : ℝ, 0 ≤ z → z ≤ k → a ≤ f0 m N D z) (hu : ∀ z : ℝ, (k:ℝ) - 1 ≤ z → z ≤ k → f0 m N D z ≤ ℓ - γ) :
    (∀ y ∈ Set.Icc ((k:ℝ) - 1) k, HasDerivAt (fun y => ∑ l ∈ range (t + 1), gb m (y - l) * gb N (D - (y - l))) (lden m N t D y) y ∧
      0 < lden m N t D y) ∧
    ∀ x ∈ Set.Icc ((k:ℝ) - 1) k, ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, x ≤ y → lden m N t D y ≤ lden m N t D x * Real.exp (ℓ * (y - x)) := by
  have kt : (t:ℝ) + 2 ≤ k := by exact_mod_cast hkt
  have km : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have lt' : ∀ l ∈ range (t + 1), (l:ℝ) ≤ t := fun l hl => by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  have pp : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, ∀ l ∈ range (t + 1), Pp m N D (y - l) := fun y hy l hl => by
    have := lt' l hl
    have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    exact ⟨by linarith [hy.1], by linarith [hy.2], by linarith [hy.2], by linarith [hy.1]⟩
  have B0 : 0 ≤ B := by
    refine le_trans ?_ (hB k (by linarith) le_rfl)
    have h1 : (0:ℝ) < m - k + 1 := by linarith
    have h2 : (0:ℝ) < k := by linarith
    have h3 : 0 < D - k + 1 := by linarith
    have h4 : 0 < N - D + k := by linarith
    positivity
  have pos : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, 0 < lden m N t D y := fun y hy => by
    refine sum_pos (fun l hl => mul_pos (ha.trans_le ?_) (dWgb (pp y hy l hl)).1) ⟨0, by simp⟩
    have := lt' l hl
    have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    exact hfl _ (by linarith [hy.1]) (by linarith [hy.2])
  refine ⟨fun y hy => ⟨lay_der (pp y hy), pos y hy⟩, ?_⟩
  -- the second derivative
  have sec : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, ∑ l ∈ range (t + 1), (f1 m N D (y - l) + f0 m N D (y - l) ^ 2) * (gb m (y - l) * gb N (D - (y - l)))
      ≤ ℓ * lden m N t D y := fun y hy => by
    set c : ℕ → ℝ := fun l => if l ≤ t then f0 m N D (y - l) * (gb m (y - l) * gb N (D - (y - l))) else 0 with hc
    have fl : ∀ l : ℕ, l ≤ t → a ≤ f0 m N D (y - l) := fun l hlt => by
      have : (l:ℝ) ≤ t := by exact_mod_cast hlt
      have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
      exact hfl _ (by linarith [hy.1]) (by linarith [hy.2])
    have wl : ∀ l : ℕ, l ≤ t → 0 < gb m (y - l) * gb N (D - (y - l)) := fun l hlt =>
      (dWgb (pp y hy l (mem_range.2 (by omega)))).1
    have c0 : ∀ l, 0 ≤ c l := fun l => by
      simp only [hc]; split
      · rename_i h; exact mul_nonneg (ha.le.trans (fl l h)) (wl l h).le
      · exact le_rfl
    have st : ∀ l : ℕ, l + 1 ≤ t → f0 m N D (y - (l + 1 : ℕ)) ≤ f0 m N D (y - l) + B ∧
        gb m (y - (l + 1 : ℕ)) * gb N (D - (y - (l + 1 : ℕ))) ≤ ρ * (gb m (y - l) * gb N (D - (y - l))) := fun l hlt => by
      have h1 : (l:ℝ) + 1 ≤ t := by exact_mod_cast hlt
      have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
      obtain ⟨z, hz⟩ : ∃ z, z = y - l := ⟨_, rfl⟩
      have e : y - ((l + 1 : ℕ):ℝ) = z - 1 := by rw [hz]; push_cast; ring
      rw [e, ← hz]
      have z1 : (k:ℝ) - 1 - t ≤ z := by rw [hz]; linarith [hy.1]
      have z2 : z ≤ k := by rw [hz]; linarith [hy.2]
      have z3 : 1 ≤ z := by linarith
      refine ⟨?_, ?_⟩
      · rw [f0_step (by linarith) (by linarith) (by linarith) (by linarith)]
        linarith [hB z z1 z2]
      · have g1 := gb_step m z
        have g2 := gb_step N (D - z + 1)
        rw [show D - z + 1 - 1 = D - z by ring, show (N:ℝ) + 1 - (D - z + 1) = N - D + z by ring] at g2
        rw [show D - (z - 1) = D - z + 1 by ring]
        have p1 : 0 < (m:ℝ) - z + 1 := by linarith
        have p2 : 0 < D - z + 1 := by linarith
        have w0 : 0 < gb m z * gb N (D - z) := by have := wl l (by omega); rwa [← hz] at this
        have e2 : gb m (z - 1) * gb N (D - z + 1) * ((m - z + 1) * (D - z + 1)) = gb m z * gb N (D - z) * (z * (N - D + z)) := by
          have : (m:ℝ) + 1 - z = m - z + 1 := by ring
          rw [this] at g1
          calc _ = (gb m (z - 1) * (m - z + 1)) * (gb N (D - z + 1) * (D - z + 1)) := by ring
            _ = (gb m z * z) * (gb N (D - z) * (N - D + z)) := by rw [g1, ← g2]
            _ = _ := by ring
        have h3 := mul_le_mul_of_nonneg_left (hW z z3 z2) w0.le
        rw [← e2] at h3
        refine le_of_mul_le_mul_right (h3.trans (le_of_eq (by ring))) (mul_pos p1 p2)
    have cd : ∀ l, l + 1 < t + 1 → c (l + 1) ≤ ρ' * c l := fun l h => by
      simp only [hc]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      obtain ⟨s1, s2⟩ := st l (by omega)
      have f1' := fl l (by omega)
      have f2' := fl (l + 1) (by omega)
      have w1 := wl l (by omega)
      have hf : ρ * (f0 m N D (y - l) + B) ≤ ρ' * f0 m N D (y - l) := by
        -- `ρ B ≤ (ρ' - ρ) a ≤ (ρ' - ρ) f0`
        have q1 : 0 ≤ ρ' - ρ := by
          have : 0 ≤ ρ * B := mul_nonneg hρ0 B0
          exact nonneg_of_mul_nonneg_left (show 0 ≤ (ρ' - ρ) * a by linarith) ha
        have := mul_le_mul_of_nonneg_left f1' q1
        linarith
      calc _ ≤ (f0 m N D (y - l) + B) * (ρ * (gb m (y - l) * gb N (D - (y - l)))) :=
            mul_le_mul s1 s2 (wl (l + 1) (by omega)).le (by linarith)
        _ = ρ * (f0 m N D (y - l) + B) * (gb m (y - l) * gb N (D - (y - l))) := by ring
        _ ≤ ρ' * f0 m N D (y - l) * (gb m (y - l) * gb N (D - (y - l))) := mul_le_mul_of_nonneg_right hf w1.le
        _ = _ := by ring
    have ρ'0 : 0 ≤ ρ' := by
      have : 0 ≤ ρ' * a := (mul_nonneg hρ0 (by linarith)).trans hρ'
      exact nonneg_of_mul_nonneg_left this ha
    have M := moment1 c0 ρ'0 (t + 1) cd
    have fu : ∀ l : ℕ, l ≤ t → f0 m N D (y - l) ≤ ℓ - γ + B * l := by
      intro l
      induction l with
      | zero => intro _; simpa using hu y hy.1 hy.2
      | succ l ih =>
        intro h
        have := ih (by omega); have := (st l h).1
        push_cast at *; linarith
    have ce : ∀ l ∈ range (t + 1), f0 m N D (y - l) * (gb m (y - l) * gb N (D - (y - l))) = c l := fun l hl => by
      simp only [hc]; rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hl))]
    have S0 : 0 ≤ ∑ l ∈ range (t + 1), c l := sum_nonneg fun l _ => c0 l
    calc ∑ l ∈ range (t + 1), (f1 m N D (y - l) + f0 m N D (y - l) ^ 2) * (gb m (y - l) * gb N (D - (y - l)))
        ≤ ∑ l ∈ range (t + 1), ((ℓ - γ) * c l + B * (((l:ℝ) + 1) * c l)) := sum_le_sum fun l hl => by
          have hlt := Nat.lt_succ_iff.1 (mem_range.1 hl)
          obtain ⟨q1, q2, q3, q4⟩ := pp y hy l hl
          have f1n : f1 m N D (y - l) ≤ 0 := by
            unfold f1
            linarith [Sk_nonneg 2 q1, Sk_nonneg 2 q2, Sk_nonneg 2 q3, Sk_nonneg 2 q4]
          have w1 := (wl l hlt).le
          have u1 := mul_le_mul_of_nonneg_right (fu l hlt) (c0 l)
          have u2 := mul_nonneg B0 (c0 l)
          have u3 := mul_nonpos_of_nonpos_of_nonneg f1n w1
          have u4 : f0 m N D (y - l) ^ 2 * (gb m (y - l) * gb N (D - (y - l))) = f0 m N D (y - l) * c l := by rw [← ce l hl]; ring
          rw [add_mul, u4]; linarith
      _ = (ℓ - γ) * ∑ l ∈ range (t + 1), c l + B * ∑ l ∈ range (t + 1), ((l:ℝ) + 1) * c l := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ℓ * ∑ l ∈ range (t + 1), c l := by
          have M0 : 0 ≤ ∑ l ∈ range (t + 1), ((l:ℝ) + 1) * c l := sum_nonneg fun l _ => mul_nonneg (by positivity) (c0 l)
          have γ0 : 0 ≤ γ := by
            by_contra hcon; push Not at hcon
            have := mul_neg_of_neg_of_pos hcon (show 0 < 1 - ρ' by linarith)
            linarith
          have v1 := mul_le_mul_of_nonneg_right hBγ M0
          have v2 := mul_le_mul_of_nonneg_left M γ0
          linarith
      _ = _ := by unfold lden; rw [sum_congr rfl ce]
  intro x hx y hy hxy
  have anti : AntitoneOn (fun y => lden m N t D y * Real.exp (-(ℓ * y))) (Set.Icc ((k:ℝ) - 1) k) := by
    have der : ∀ y ∈ Set.Icc ((k:ℝ) - 1) k, HasDerivAt (fun y => lden m N t D y * Real.exp (-(ℓ * y)))
        ((∑ l ∈ range (t + 1), (f1 m N D (y - l) + f0 m N D (y - l) ^ 2) * (gb m (y - l) * gb N (D - (y - l)))) * Real.exp (-(ℓ * y))
          + lden m N t D y * (Real.exp (-(ℓ * y)) * -ℓ)) y := fun y hy => by
      have e : HasDerivAt (fun y : ℝ => -(ℓ * y)) (-ℓ) y := by
        simpa using ((hasDerivAt_id y).const_mul ℓ).fun_neg
      exact (lden_der (pp y hy)).fun_mul e.exp
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y hy => (der y hy).continuousAt.continuousWithinAt)
      (fun y hy => (der y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(der y (interior_subset hy)).deriv]
    have := mul_le_mul_of_nonneg_right (sec y (interior_subset hy)) (Real.exp_pos (-(ℓ * y))).le
    linarith
  have h := anti hx hy hxy
  simp only at h
  have e1 : Real.exp (ℓ * (y - x)) = Real.exp (-(ℓ * x)) * Real.exp (ℓ * y) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(ℓ * y)) * Real.exp (ℓ * y) = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos (ℓ * y)).le
  rw [mul_assoc, e2, mul_one, mul_assoc] at this
  rw [e1]; exact this

end
end Corner
