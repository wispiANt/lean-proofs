module

public import FixedProof.Corner.CubeCross

@[expose] public section

/-! Proposition 19, part (b): above the cap the accepted layers decay exponentially, with a constant that depends on `r` only. -/
open Finset
namespace Corner.Cube
open LargeT Near

theorem Near.pack {r n t d m K : ℕ} {h ε A x y : ℝ} (P : Near r n t d m K h ε A x y) (he : ε ≤ 1 / (10000 * r)) (hA : 1 ≤ A) :
    h ≤ 1 ∧ m ≤ 4 * (n - m) := by
  obtain ⟨-, -, -, h3, -⟩ := P.basic he
  exact ⟨by linarith, (P.sizes he hA).2.2.1⟩

/-- a member whose counts stay close to their means everywhere -/
theorem good (r : ℕ) (hr : 3 ≤ r) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, ∀ (n t d m K : ℕ) (h ε A x y : ℝ), Near r n t d m K h ε A x y →
    ε ≤ 1 / (10000 * r) → A₀ ≤ A → ∀ Q ⊆ layer n d m K, ((layer n d m K).card : ℝ) ≤ 2 * Q.card →
    ∃ G ∈ Q, ∀ u : ℕ, (u ≤ m → ((G ∩ Ico (m - u) m).card : ℝ) ≤ (x + h / 100) * u + C₀ / h) ∧
      (m + u ≤ n → (y - h / 100) * u - C₀ / h ≤ ((G ∩ Ico m (m + u)).card : ℝ)) := by
  classical
  have r0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨C, hC, A₁, hX⟩ := cross (show 0 < 1 / (2 * (r:ℝ)) by positivity)
  refine ⟨1600 * C, by positivity, max 1 A₁, fun n t d m K h ε A x y P he hA Q hQ hQ2 => ?_⟩
  have A1 : 1 ≤ A := (le_max_left _ _).trans hA
  obtain ⟨hh, mm⟩ := P.pack he A1
  obtain ⟨x0, x1, y0, y1⟩ := P.range he
  have c0 : 0 < 1 / (2 * (r:ℝ)) := by positivity
  have h0 := P.h0
  have a1 := P.a1; have a2 := P.a2
  have hA' := (le_max_right 1 A₁).trans hA
  have lm : 0 ≤ Real.log m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  obtain ⟨L0, hX⟩ := hX n m d K x y h h0 hh (hA'.trans a1) ((mul_le_mul_of_nonneg_right hA' lm).trans a2) mm P.mn P.Kd P.xm P.ym x0 x1 y0 y1
  have hX := hX 0
  simp only [add_zero, pow_zero, mul_one] at hX
  have B1 : C * Real.exp (-(8 * C)) ≤ 1 / 8 := by
    have := Real.add_one_le_exp (8 * C)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have eB : h / 200 * (1600 * C / h) = 8 * C := by field_simp; ring
  by_contra hcon
  push Not at hcon
  let Q1 := Q.filter fun A => ∃ u ≤ m, 8 * C + h / 200 * (x + h / 100) * u ≤ h / 200 * (A ∩ Ico (m - u) m).card
  let Q2 := Q.filter fun A => ∃ u, m + u ≤ n ∧ 8 * C + -(h / 200 * (y - h / 100)) * u ≤ -(h / 200) * (A ∩ Ico m (m + u)).card
  have b1 := (hX Q1 ((filter_subset _ _).trans hQ) (h / 200) (h / 200 * (x + h / 100)) (8 * C)).1
    ((one_label (by linarith) (by linarith) (by rw [abs_of_pos (by positivity)]; linarith)).trans
      (Real.exp_le_exp.mpr (le_of_eq (by ring)))) fun A hA => (mem_filter.mp hA).2
  have b2 := (hX Q2 ((filter_subset _ _).trans hQ) (-(h / 200)) (-(h / 200 * (y - h / 100))) (8 * C)).2
    ((one_label (by linarith) (by linarith) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)).trans
      (Real.exp_le_exp.mpr (le_of_eq (by ring)))) fun A hA => (mem_filter.mp hA).2
  have cov : Q ⊆ Q1 ∪ Q2 := by
    intro A hA
    obtain ⟨u, hu⟩ := hcon A hA
    by_cases hin : u ≤ m → ((A ∩ Ico (m - u) m).card : ℝ) ≤ (x + h / 100) * u + 1600 * C / h
    · obtain ⟨g1, g2⟩ := hu hin
      refine mem_union_right _ (mem_filter.mpr ⟨hA, u, g1, ?_⟩)
      have := mul_le_mul_of_nonneg_left g2.le (show 0 ≤ h / 200 by positivity)
      linarith
    · push Not at hin
      obtain ⟨g1, g2⟩ := hin
      refine mem_union_left _ (mem_filter.mpr ⟨hA, u, g1, ?_⟩)
      have := mul_le_mul_of_nonneg_left g2.le (show 0 ≤ h / 200 by positivity)
      linarith
  have tot : (Q.card : ℝ) ≤ Q1.card + Q2.card := by exact_mod_cast (card_le_card cov).trans (card_union_le _ _)
  have := mul_le_mul_of_nonneg_right B1 L0.le
  linarith

/-- what a member above the cap must look like, tested against members `G i` of the other rows -/
theorem alternatives {r n t d m K : ℕ} (hmn : m ≤ n) (hmK : m = t + r * K) {D : Fin r → Finset (Finset ℕ)} (hF : Rows n t d D)
    {i₀ : Fin r} {A : Finset ℕ} {G : Fin r → Finset ℕ} (hA : A ∈ D i₀) (hG : ∀ i, G i ∈ D i) {j : ℕ}
    (hAm : sz m A = K + j) (hGm : ∀ i, sz m (G i) = K) :
    ∃ u, ((u ≤ m ∧ j + u ≤ (A ∩ Ico (m - u) m).card + ∑ i ∈ univ.erase i₀, (G i ∩ Ico (m - u) m).card) ∨
      (m + u ≤ n ∧ (A ∩ Ico m (m + u)).card + j + ∑ i ∈ univ.erase i₀, (G i ∩ Ico m (m + u)).card ≤ u)) := by
  classical
  obtain ⟨J, hJ, hw⟩ := hF.2 (fun i => if i = i₀ then A else G i) fun i => by
    split
    · next h => rw [h]; exact hA
    · exact hG i
  have key : ∀ J, ∑ i, sz J (if i = i₀ then A else G i) = sz J A + ∑ i ∈ univ.erase i₀, sz J (G i) := fun J => by
    rw [← add_sum_erase univ _ (mem_univ i₀), ite_eq_left rfl]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]
  rw [key] at hw
  have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i₀.elim0
  have hsum : ∑ i ∈ univ.erase i₀, sz m (G i) = (r - 1) * K := by
    rw [sum_congr rfl fun i _ => hGm i, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  have e0 : r * K = (r - 1) * K + K := by
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rcases Nat.lt_or_ge J m with h | h
  · refine ⟨m - J, Or.inl ⟨Nat.sub_le _ _, ?_⟩⟩
    rw [show m - (m - J) = J by omega]
    have h1 := sz_add h.le A
    have h2 : ∑ i ∈ univ.erase i₀, sz m (G i) = ∑ i ∈ univ.erase i₀, sz J (G i) + ∑ i ∈ univ.erase i₀, (G i ∩ Ico J m).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sz_add h.le _
    omega
  · have h1 := sz_add h A
    have h2 : ∑ i ∈ univ.erase i₀, sz J (G i) = ∑ i ∈ univ.erase i₀, sz m (G i) + ∑ i ∈ univ.erase i₀, (G i ∩ Ico m J).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sz_add h _
    refine ⟨J - m, Or.inr ⟨by omega, ?_⟩⟩
    rw [show m + (J - m) = J by omega]
    omega

/-- **Proposition 19 (b)** -/
theorem tail (r : ℕ) (hr : 3 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∃ A₀ : ℝ, ∀ (n t d m K : ℕ) (h ε A x y : ℝ), Near r n t d m K h ε A x y →
    ε ≤ 1 / (10000 * r) → A₀ ≤ A → ∀ D : Fin r → Finset (Finset ℕ), Rows n t d D →
    (∀ i, ((layer n d m K).card : ℝ) ≤ 2 * ((layer n d m K).filter fun A => A ∈ D i).card) → ∀ (i : Fin r) (j : ℕ),
    (((layer n d m (K+j)).filter fun A => A ∈ D i).card : ℝ) ≤ C * Real.exp (-(14 / 25 * th r h * j)) * (layer n d m K).card := by
  classical
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  obtain ⟨C, hC, A₁, hX⟩ := cross (show 0 < 1 / (2 * (r:ℝ)) by positivity)
  obtain ⟨C₀, hC₀, A₂, hG⟩ := good r hr
  refine ⟨2 * C * Real.exp (5 * r ^ 2 * C₀), by positivity, max (max 1 A₁) A₂, fun n t d m K h ε A x y P he hA D hD hhalf i₀ j => ?_⟩
  have A1 : 1 ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA1 := (le_max_right 1 A₁).trans ((le_max_left _ _).trans hA)
  have hA2 := (le_max_right _ A₂).trans hA
  obtain ⟨hh, mm⟩ := P.pack he A1
  obtain ⟨x0, x1, y0, y1⟩ := P.range he
  have h0 := P.h0
  have lm : 0 ≤ Real.log m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  obtain ⟨L0, hX⟩ := hX n m d K x y h h0 hh (hA1.trans P.a1) ((mul_le_mul_of_nonneg_right hA1 lm).trans P.a2) mm P.mn P.Kd P.xm P.ym x0 x1 y0 y1
  choose G hGQ hG using fun i => hG n t d m K h ε A x y P he hA2 _ (filter_subset _ _) (hhalf i)
  obtain ⟨t0, -, -, t3⟩ := P.th_bd he
  obtain ⟨z0, z1⟩ := P.odds he
  have din := P.drift_in he
  have dout := P.drift_out he
  obtain ⟨z, hz⟩ : ∃ z, z = y * (1 - x) / (x * (1 - y)) := ⟨_, rfl⟩
  rw [← hz] at z0 z1 hX
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (layer n d m K).card := ⟨_, rfl⟩
  rw [← hW] at L0 hX ⊢
  have s1 : h ^ 2 / 40000 ≤ th r h * h / 100 := by
    have h5 : h ≤ r * h := le_mul_of_one_le_left h0.le (by linarith)
    have : h * h ≤ th r h * h := mul_le_mul_of_nonneg_right (by linarith) h0.le
    nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = th r h := ⟨_, rfl⟩
  have tH : θ * ((r - 1) * (C₀ / h)) = 5 * r ^ 2 * C₀ := by
    have : (r:ℝ) - 1 ≠ 0 := by linarith
    rw [hθ, th]; field_simp
  rw [← hθ] at t0 z1 din dout s1 ⊢
  have rc : ((univ.erase i₀).card : ℝ) = r - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]; simp
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (layer n d m (K+j)).filter fun A => A ∈ D i₀ := ⟨_, rfl⟩
  have hQs : Q ⊆ layer n d m (K+j) := by rw [hQ]; exact filter_subset _ _
  rw [← hQ]
  let Q1 := Q.filter fun A => ∃ u ≤ m, θ * (j - (r - 1) * (C₀ / h)) + θ * (1 - (r - 1) * (x + h / 100)) * u ≤ θ * (A ∩ Ico (m - u) m).card
  let Q2 := Q.filter fun A => ∃ u, m + u ≤ n ∧ θ * (j - (r - 1) * (C₀ / h)) + -(θ * (1 - (r - 1) * (y - h / 100))) * u ≤ -θ * (A ∩ Ico m (m + u)).card
  have b1 := (hX j Q1 ((filter_subset _ _).trans hQs) θ (θ * (1 - (r - 1) * (x + h / 100))) (θ * (j - (r - 1) * (C₀ / h)))).1
    (din.trans (Real.exp_le_exp.mpr (by linarith))) fun A hA => (mem_filter.mp hA).2
  have b2 := (hX j Q2 ((filter_subset _ _).trans hQs) (-θ) (-(θ * (1 - (r - 1) * (y - h / 100)))) (θ * (j - (r - 1) * (C₀ / h)))).2
    (dout.trans (Real.exp_le_exp.mpr (by linarith))) fun A hA => (mem_filter.mp hA).2
  have cov : Q ⊆ Q1 ∪ Q2 := by
    intro A hA
    obtain ⟨hAL, hAF⟩ := mem_filter.mp (hQ ▸ hA)
    obtain ⟨u, h3⟩ := alternatives P.mn.le P.mK hD hAF (fun i => (mem_filter.mp (hGQ i)).2) (mem_layer.mp hAL).2
      fun i => (mem_layer.mp (mem_filter.mp (hGQ i)).1).2
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine mem_union_left _ (mem_filter.mpr ⟨hA, u, h3, ?_⟩)
      have h5 : (j:ℝ) + u ≤ (A ∩ Ico (m - u) m).card + ∑ i ∈ univ.erase i₀, ((G i ∩ Ico (m - u) m).card : ℝ) := by exact_mod_cast h4
      have h6 := sum_le_card_nsmul (univ.erase i₀) (fun i => ((G i ∩ Ico (m - u) m).card : ℝ)) _ fun i _ => (hG i u).1 h3
      rw [nsmul_eq_mul, rc] at h6
      have := mul_le_mul_of_nonneg_left (h5.trans (add_le_add le_rfl h6)) t0.le
      linarith
    · refine mem_union_right _ (mem_filter.mpr ⟨hA, u, h3, ?_⟩)
      have h5 : ((A ∩ Ico m (m + u)).card : ℝ) + j + ∑ i ∈ univ.erase i₀, ((G i ∩ Ico m (m + u)).card : ℝ) ≤ u := by exact_mod_cast h4
      have h6 := card_nsmul_le_sum (univ.erase i₀) (fun i => ((G i ∩ Ico m (m + u)).card : ℝ)) _ fun i _ => (hG i u).2 h3
      rw [nsmul_eq_mul, rc] at h6
      have := mul_le_mul_of_nonneg_left ((add_le_add le_rfl h6).trans h5) t0.le
      linarith
  have tot : (Q.card : ℝ) ≤ Q1.card + Q2.card := by exact_mod_cast (card_le_card cov).trans (card_union_le _ _)
  have zj : z ^ j ≤ Real.exp (j * (11 / 25 * θ)) := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ z0 z1 j
  have e1 : Real.exp (-(θ * (j - (r - 1) * (C₀ / h)))) = Real.exp (5 * r ^ 2 * C₀) * Real.exp (-(θ * j)) := by
    rw [← Real.exp_add, ← tH]; congr 1; ring
  have e2 : Real.exp (-(θ * j)) * Real.exp (j * (11 / 25 * θ)) = Real.exp (-(14 / 25 * θ * j)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Q.card : ℝ) ≤ 2 * (C * Real.exp (-(θ * (j - (r - 1) * (C₀ / h)))) * z ^ j * W) := by linarith
    _ ≤ 2 * (C * Real.exp (-(θ * (j - (r - 1) * (C₀ / h)))) * Real.exp (j * (11 / 25 * θ)) * W) := by gcongr
    _ = _ := by rw [e1, ← e2]; ring

/-- the layers above the cap themselves -/
theorem up_layers (r : ℕ) (hr : 3 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∃ A₀ : ℝ, ∀ (n t d m K : ℕ) (h ε A x y : ℝ), Near r n t d m K h ε A x y →
    ε ≤ 1 / (10000 * r) → A₀ ≤ A → (0:ℝ) < (layer n d m K).card ∧
    ∀ j : ℕ, ((layer n d m (K+j)).card : ℝ) ≤ C * Real.exp (11 / 25 * th r h * j) * (layer n d m K).card := by
  have r0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨C, hC, N₀, hT⟩ := layer_tail (show 0 < 1 / (2 * (r:ℝ)) by positivity)
  refine ⟨C, hC, max 1 (4 * (N₀ + 1)), fun n t d m K h ε A x y P he hA => ?_⟩
  have A1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA1 := (le_max_right _ _).trans hA
  obtain ⟨hh, mm⟩ := P.pack he A1
  obtain ⟨x0, x1, y0, y1⟩ := P.range he
  have mr : (4:ℝ) * (N₀ + 1) ≤ m := by
    have : (m:ℝ) * h ^ 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ P.h0.le hh)
    linarith [P.a1]
  have mr : 4 * (N₀ + 1) ≤ m := by exact_mod_cast mr
  obtain ⟨L0, hT⟩ := hT n m d K x y (by omega) (by omega) P.Kd P.xm P.ym x0 x1 y0 y1
  refine ⟨L0, fun j => ?_⟩
  obtain ⟨z0, z1⟩ := P.odds he
  have h1 := (hT j 0 0 0 _ Subset.rfl).1 (Nat.zero_le _) fun A _ => by simp
  have zj : (y * (1 - x) / (x * (1 - y))) ^ j ≤ Real.exp (j * (11 / 25 * th r h)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ z0 z1 j
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one, pow_zero, Real.exp_zero, inv_one] at h1
  calc _ ≤ _ := h1
    _ ≤ C * Real.exp (j * (11 / 25 * th r h)) * (layer n d m K).card := by gcongr
    _ = _ := by rw [mul_comm (j:ℝ)]

end Corner.Cube
