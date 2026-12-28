module

public import Joined.G4Half.Split
public import Joined.PriceNoiseDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℕ}

/-- Two blocks of two independent vectors, and one more. -/
abbrev Five (E : Type*) := ((Fin 2 → E) × (Fin 2 → E)) × E

/-- Their law. -/
noncomputable def five (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Five E) :=
  ((Measure.pi fun _ ↦ stdGaussian E).prod (Measure.pi fun _ ↦ stdGaussian E)).prod (stdGaussian E)

instance : IsProbabilityMeasure (five E) := by unfold five; infer_instance


def lin (a : Fin 5 → ℝ) (ω : Five E) : E :=
  a 0 • ω.1.1 0 + a 1 • ω.1.1 1 + a 2 • ω.1.2 0 + a 3 • ω.1.2 1 + a 4 • ω.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma lin_add (a b : Fin 5 → ℝ) (ω : Five E) : lin a ω + lin b ω = lin (a + b) ω := by
  simp only [lin, Pi.add_apply]; module

lemma lin_pair {a b : Fin 5 → ℝ} {c : ℝ}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 + b 4 ^ 2 = 1)
    (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 = c) :
    IsPair (five E) (lin a) (lin b) c := by
  have hbase := ((isFam_pi (E := E) (ι := Fin 2)).prod (isFam_pi (E := E) (ι := Fin 2))).prod
    (isFam_one (E := E))
  have h := hbase.comb (Y := fun k : Fin 2 ↦ lin (if k = 0 then a else b))
    (Γ' := fun k l ↦ if k = l then 1 else c)
    (fun k o ↦ Sum.elim (Sum.elim (fun i ↦ if i = 0 then (if k = 0 then a else b) 0
        else (if k = 0 then a else b) 1) (fun i ↦ if i = 0 then (if k = 0 then a else b) 2
        else (if k = 0 then a else b) 3)) (fun _ ↦ (if k = 0 then a else b) 4) o)
    (fun k ω ↦ by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
        Finset.univ_unique, Finset.sum_singleton, lin]
      simp [add_assoc])
    (fun k l ↦ by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
        Finset.univ_unique, Finset.sum_singleton]
      fin_cases k <;> fin_cases l <;> simp <;> linarith)
  have := h.pair (i := 0) (j := 1) (by simp) (by simp) (by simp) (by simp)
  unfold five
  simpa using this

lemma measurable_lin (a : Fin 5 → ℝ) : Measurable (lin (E := E) a) := by unfold lin; fun_prop

/-- Signs: eight products that multiply to `x y x' y'`. -/
lemma eight_signs {k₁ k₂ k₃ k₄ x y x' y' v v' p p' q q' : ℝ}
    (h₁ : k₁ = 1 ∨ k₁ = -1) (h₂ : k₂ = 1 ∨ k₂ = -1) (h₃ : k₃ = 1 ∨ k₃ = -1) (h₄ : k₄ = 1 ∨ k₄ = -1)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hx' : x' = 1 ∨ x' = -1) (hy' : y' = 1 ∨ y' = -1)
    (hv : v = 1 ∨ v = -1) (hv' : v' = 1 ∨ v' = -1) (hp : p = 1 ∨ p = -1) (hp' : p' = 1 ∨ p' = -1)
    (hq : q = 1 ∨ q = -1) (hq' : q' = 1 ∨ q' = -1) :
    1 - (x * y) * (x' * y') ≤ (1 - k₁ * (x * p')) + (1 - k₁ * (p * v)) + (1 - k₂ * (x' * p')) +
      (1 - k₂ * (p * v')) + (1 - k₃ * (v * q')) + (1 - k₃ * (q * y)) + (1 - k₄ * (y' * q')) +
      (1 - k₄ * (q * v')) := by
  have s : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (a * b = 1 ∨ a * b = -1) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  have t : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → 1 - a * b ≤ (1 - a) + (1 - b) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  have u : ∀ {a : ℝ}, (a = 1 ∨ a = -1) → a * a = 1 := by rintro a (rfl | rfl) <;> norm_num
  have a1 := s h₁ (s hx hp'); have a2 := s h₁ (s hp hv); have a3 := s h₂ (s hx' hp')
  have a4 := s h₂ (s hp hv'); have a5 := s h₃ (s hv hq'); have a6 := s h₃ (s hq hy)
  have a7 := s h₄ (s hy' hq'); have a8 := s h₄ (s hq hv')
  have b1 := t a1 a2; have b2 := t a3 a4; have b3 := t a5 a6; have b4 := t a7 a8
  have c1 := t (s a1 a2) (s a3 a4); have c2 := t (s a5 a6) (s a7 a8)
  have d := t (s (s a1 a2) (s a3 a4)) (s (s a5 a6) (s a7 a8))
  have e : (k₁ * (x * p') * (k₁ * (p * v)) * (k₂ * (x' * p') * (k₂ * (p * v')))) *
      (k₃ * (v * q') * (k₃ * (q * y)) * (k₄ * (y' * q') * (k₄ * (q * v')))) =
      (x * y) * (x' * y') := by
    calc _ = (k₁ * k₁) * (k₂ * k₂) * (k₃ * k₃) * (k₄ * k₄) * (v * v) * (v' * v') * (p * p) *
          (p' * p') * (q * q) * (q' * q') * ((x * y) * (x' * y')) := by ring
      _ = _ := by rw [u h₁, u h₂, u h₃, u h₄, u hv, u hv', u hp, u hp', u hq, u hq']; ring
  rw [e] at d
  linarith

/-- The scalars of the configuration. -/
lemma scalars (hr : 3 ≤ r) : ∃ q k m e : ℝ, q ^ 2 = (1 + rho r) / 2 ∧ k ^ 2 = (1 - rho r) / 2 ∧
    m * k = (1 - 3 * rho r) / 4 ∧ q ^ 2 / 2 + 2 * m ^ 2 + e ^ 2 = 1 := by
  have h0 := rho_pos (show 2 ≤ r by omega)
  have h1 := rho_le hr
  set ρ := rho r
  have hk : 0 < (1 - ρ) / 2 := by linarith
  set k := √((1 - ρ) / 2) with hkd
  have hk0 : 0 < k := sqrt_pos.2 hk
  have hk2 : k ^ 2 = (1 - ρ) / 2 := sq_sqrt hk.le
  set m := (1 - 3 * ρ) / 4 / k with hm
  have hm2 : m ^ 2 = ((1 - 3 * ρ) / 4) ^ 2 / ((1 - ρ) / 2) := by rw [hm, div_pow, hk2]
  have hle : 2 * m ^ 2 ≤ 1 - (1 + ρ) / 4 := by
    rw [hm2, ← mul_div_assoc, div_le_iff₀ hk]; nlinarith
  refine ⟨√((1 + ρ) / 2), k, m, √(1 - (1 + ρ) / 4 - 2 * m ^ 2), sq_sqrt (by linarith), hk2,
    div_mul_cancel₀ _ hk0.ne', ?_⟩
  rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring

variable {F : E → ℝ}

/-- **Uniform non-degeneracy** for signs. -/
theorem tau_lower (hr : 3 ≤ r) (hF : Measurable F) (h : ∀ x, F x = 1 ∨ F x = -1)
    (hno : ∀ x : Fin r → E, ∑ i, x i = 0 → ∃ i, F (x i) = -1) :
    1 ≤ (2 ^ (r + 3) + 1) * tau r F := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨q, k, m, e, hq, hk, hm, he⟩ := scalars hr
  have hρ : (1 + rho r) / 2 + (1 - rho r) / 2 = 1 := by ring
  set τ := tau r F with hτd
  have hτ0 : 0 ≤ τ := tau_nonneg
  have hτ1 : τ ≤ 1 := tau_le_one hF h
  set X : Fin 5 → ℝ := ![q, k, 0, 0, 0] with hX
  set Y : Fin 5 → ℝ := ![-q, k, 0, 0, 0] with hY
  set X' : Fin 5 → ℝ := ![0, 0, q, k, 0] with hX'
  set Y' : Fin 5 → ℝ := ![0, 0, -q, k, 0] with hY'
  set W : Fin 5 → ℝ := ![0, k, -q, 0, 0] with hW
  set W' : Fin 5 → ℝ := ![-q, 0, 0, k, 0] with hW'
  set P : Fin 5 → ℝ := ![q / 2, m, q / 2, m, e] with hP
  set P' : Fin 5 → ℝ := ![-(q / 2), m, -(q / 2), m, e] with hP'
  set Q : Fin 5 → ℝ := ![q / 2, m, -(q / 2), m, e] with hQ
  set Q' : Fin 5 → ℝ := ![-(q / 2), m, q / 2, m, e] with hQ'
  have pl : ∀ a b : Fin 5 → ℝ,
      a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 = 1 →
      b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 + b 4 ^ 2 = 1 →
      a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 = -rho r →
      Integrable (fun ω : Five E ↦ 1 - ka r F ((1 / 2 : ℝ) • lin (a + b) ω) *
        (F (lin a ω) * F (lin b ω))) (five E) ∧
      ∫ ω : Five E, (1 - ka r F ((1 / 2 : ℝ) • lin (a + b) ω) *
        (F (lin a ω) * F (lin b ω))) ∂(five E) ≤ 2 ^ r * τ := by
    intro a b ha hb hab
    constructor
    · refine (integrable_const 1).sub (integrable_sign
        (((measurable_ka hF).comp ((measurable_lin _).const_smul _)).mul
          ((hF.comp (measurable_lin a)).mul (hF.comp (measurable_lin b)))) fun ω ↦ ?_)
      change |ka r F ((1 / 2 : ℝ) • lin (a + b) ω) * (F (lin a ω) * F (lin b ω))| ≤ 1
      rw [abs_mul, abs_mul, abs_sign (h _), abs_sign (h _), abs_sign (ka_sign _)]; norm_num
    · have := pair_le hr2 hF h hno (lin_pair (E := E) ha hb hab)
      simpa only [lin_add] using this
  have u1 : ∀ z : ℝ, z ^ 2 = q ^ 2 → z ^ 2 + k ^ 2 = 1 := fun z hz ↦ by rw [hz, hq, hk]; ring
  obtain ⟨i1, l1⟩ := pl X P' (by simp [hX]; linarith) (by simp [hP']; linarith)
    (by simp [hX, hP']; linarith)
  obtain ⟨i2, l2⟩ := pl P W (by simp [hP]; linarith) (by simp [hW]; linarith)
    (by simp [hW, hP]; linarith)
  obtain ⟨i3, l3⟩ := pl X' P' (by simp [hX']; linarith) (by simp [hP']; linarith)
    (by simp [hX', hP']; linarith)
  obtain ⟨i4, l4⟩ := pl P W' (by simp [hP]; linarith) (by simp [hW']; linarith)
    (by simp [hW', hP]; linarith)
  obtain ⟨i5, l5⟩ := pl W Q' (by simp [hW]; linarith) (by simp [hQ']; linarith)
    (by simp [hW, hQ']; linarith)
  obtain ⟨i6, l6⟩ := pl Q Y (by simp [hQ]; linarith) (by simp [hY]; linarith)
    (by simp [hY, hQ]; linarith)
  obtain ⟨i7, l7⟩ := pl Y' Q' (by simp [hY']; linarith) (by simp [hQ']; linarith)
    (by simp [hY', hQ']; linarith)
  obtain ⟨i8, l8⟩ := pl Q W' (by simp [hQ]; linarith) (by simp [hW']; linarith)
    (by simp [hW', hQ]; linarith)
  have s1 : P + W = X + P' := by
    ext j; fin_cases j <;> simp [hX, hW, hP, hP'] <;> ring
  have s2 : P + W' = X' + P' := by
    ext j; fin_cases j <;> simp [hX', hW', hP, hP'] <;> ring
  have s3 : Q + Y = W + Q' := by
    ext j; fin_cases j <;> simp [hY, hW, hQ, hQ'] <;> ring
  have s4 : Q + W' = Y' + Q' := by
    ext j; fin_cases j <;> simp [hY', hW', hQ, hQ'] <;> ring
  rw [s1] at i2 l2; rw [s2] at i4 l4; rw [s3] at i6 l6; rw [s4] at i8 l8
  -- the product of the four signs that remain
  set c : (Fin 2 → E) → ℝ := fun g ↦ F (q • g 0 + k • g 1) * F (-q • g 0 + k • g 1) with hc
  have hcm : Measurable c := by
    refine (hF.comp ?_).mul (hF.comp ?_) <;> fun_prop
  have hc1 : ∀ g, |c g| ≤ 1 := fun g ↦ by
    rw [hc]; simp only [abs_mul, abs_sign (h _)]; norm_num
  have hXY : ∀ ω : Five E, F (lin X ω) * F (lin Y ω) = c ω.1.1 := by
    intro ω; simp [hc, hX, hY, lin]
  have hXY' : ∀ ω : Five E, F (lin X' ω) * F (lin Y' ω) = c ω.1.2 := by
    intro ω; simp [hc, hX', hY', lin]
  have hprod : ∫ ω : Five E, (F (lin X ω) * F (lin Y ω)) * (F (lin X' ω) * F (lin Y' ω)) ∂(five E) =
      (∫ g, c g ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian E)) *
        ∫ g, c g ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian E) := by
    simp only [hXY, hXY']
    have h1 := integral_prod_mul (μ := (Measure.pi fun _ : Fin 2 ↦ stdGaussian E).prod
      (Measure.pi fun _ : Fin 2 ↦ stdGaussian E)) (ν := stdGaussian E)
      (fun p : (Fin 2 → E) × (Fin 2 → E) ↦ c p.1 * c p.2) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
    rw [five, h1, integral_prod_mul]
  have hcc : |∫ g, c g ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian E)| ≤ τ := by
    set i : Fin r := ⟨0, by omega⟩
    set j : Fin r := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have h1 := abs_prod_le (E := E) hr2 hF h (S := {i, j}) (i := i) (j := ⟨2, by omega⟩)
      (by simp) (by simp [i, j])
    simp only [Finset.prod_pair hij] at h1
    have p1 : IsPair (Measure.pi fun _ : Fin r ↦ stdGaussian E) (fun z ↦ rows z i)
        (fun z ↦ rows z j) (-rho r) := by
      have := (isFam_rows (E := E) hr2).pair hij (by simp [eq]) (by simp [eq])
        (by simp [eq, hij, hij.symm])
      simpa [eq, hij, rho] using this
    have p2 : IsPair (Measure.pi fun _ : Fin 2 ↦ stdGaussian E)
        (fun g ↦ q • g 0 + k • g 1) (fun g ↦ -q • g 0 + k • g 1) (-rho r) := by
      have h2 := (isFam_pi (E := E) (ι := Fin 2)).comb
        (Y := fun (l : Fin 2) g ↦ (if l = 0 then q else -q) • g 0 + k • g 1)
        (Γ' := fun l l' ↦ if l = l' then 1 else -rho r)
        (fun l o ↦ if o = 0 then (if l = 0 then q else -q) else k)
        (fun l g ↦ by simp [Fin.sum_univ_two])
        (fun l l' ↦ by
          simp only [Fin.sum_univ_two]
          fin_cases l <;> fin_cases l' <;> simp <;> linarith)
      have := h2.pair (i := 0) (j := 1) (by simp) (by simp) (by simp) (by simp)
      simpa using this
    rw [p1.integral_eq p2 (F := fun p ↦ F p.1 * F p.2) (by fun_prop)] at h1
    exact h1
  have hg : Integrable (fun ω : Five E ↦
      (F (lin X ω) * F (lin Y ω)) * (F (lin X' ω) * F (lin Y' ω))) (five E) :=
    integrable_sign (((hF.comp (measurable_lin X)).mul (hF.comp (measurable_lin Y))).mul
      ((hF.comp (measurable_lin X')).mul (hF.comp (measurable_lin Y')))) fun ω ↦ by
        change |(F (lin X ω) * F (lin Y ω)) * (F (lin X' ω) * F (lin Y' ω))| ≤ 1
        simp only [abs_mul, abs_sign (h _)]; norm_num
  have hmain := integral_mono (μ := five E)
    (f := fun ω ↦ 1 - (F (lin X ω) * F (lin Y ω)) * (F (lin X' ω) * F (lin Y' ω)))
    ((integrable_const 1).sub hg)
    (((((((i1.add i2).add i3).add i4).add i5).add i6).add i7).add i8) fun ω ↦ by
      simp only [Pi.add_apply]
      exact eight_signs (ka_sign _) (ka_sign _) (ka_sign _) (ka_sign _) (h _) (h _) (h _) (h _)
        (h _) (h _) (h _) (h _) (h _) (h _)
  rw [integral_add' (((((((i1.add i2).add i3).add i4).add i5).add i6).add i7)) i8,
    integral_add' ((((((i1.add i2).add i3).add i4).add i5).add i6)) i7,
    integral_add' (((((i1.add i2).add i3).add i4).add i5)) i6,
    integral_add' ((((i1.add i2).add i3).add i4)) i5, integral_add' ((i1.add i2).add i3) i4,
    integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_sub (integrable_const 1)
      hg] at hmain
  have hprod' := hprod
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hmain
  set I := ∫ g, c g ∂(Measure.pi fun _ : Fin 2 ↦ stdGaussian E)
  have hI : I * I ≤ τ := by
    have := abs_le.1 hcc
    nlinarith
  have hpow : (2 : ℝ) ^ (r + 3) = 2 ^ r * 8 := by rw [pow_add]; norm_num
  rw [hpow]
  have hfin : 1 - I * I ≤ 8 * (2 ^ r * τ) := by
    rw [← hprod]
    refine le_trans hmain ?_
    linarith
  linarith

end HalfBound
