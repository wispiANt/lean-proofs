module

public import FixedProof.Compose.LayerB
public import FixedProof.Compose.Tail

@[expose] public section

/-! A row with a fixed start: `P E F(x, T/P)` against the mean given the central score of the row. -/
open Finset MeasureTheory
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy LastTools
variable {M M' r : ℕ}

theorem smo_lin {ι : Type*} [Fintype ι] {G₁ G₂ : (ι → ℝ) → ℝ} {C : ℝ} {n : ℕ} (h₁ : Bw (n + 1) G₁ C) (h₂ : Bw (n + 1) G₂ C) (P s : ℝ) (u v : ι → ℝ) :
    smo s u (fun x => P * (G₁ x - G₂ x)) v = P * (smo s u G₁ v - smo s u G₂ v) := by
  unfold smo
  rw [integral_const_mul, integral_sub (smo_int h₁.2.1.continuous h₁.le v) (smo_int h₂.2.1.continuous h₂.le v)]

theorem GG_lin {ι : Type*} [Fintype ι] {G₁ G₂ : (ι → ℝ) → ℝ} {C : ℝ} {n : ℕ} (h₁ : Bw (n + 1) G₁ C) (h₂ : Bw (n + 1) G₂ C) (P : ℝ) (w : ℕ → ι → ℝ) (Q : ℝ) :
    ∀ m, GG w r Q (fun x => P * (G₁ x - G₂ x)) m = fun v => P * (GG w r Q G₁ m v - GG w r Q G₂ m v)
  | 0 => rfl
  | m + 1 => by
    funext v
    change smo _ _ (GG w r Q (fun x => P * (G₁ x - G₂ x)) m) v = _
    rw [GG_lin h₁ h₂ P w Q m, smo_lin (GG_bw h₁ m) (GG_bw h₂ m)]; rfl

theorem bar_lin {hr : 0 < r} {i : Fin r} {Q C : ℝ} {G₁ G₂ : (Fin r → ℝ) → ℝ} {n : ℕ} (h₁ : Bw (n + 1) G₁ C) (h₂ : Bw (n + 1) G₂ C) (P y : ℝ) :
    bar hr i Q (fun x => P * (G₁ x - G₂ x)) y = P * (bar hr i Q G₁ y - bar hr i Q G₂ y) := by
  unfold bar; rw [GG_lin h₁ h₂]

/-- the bounds for a function of the scores and of a cutoff -/
structure Smo {r : ℕ} (F : ℝ → (Fin r → ℝ) → ℝ) (C : ℝ) : Prop where
  z : Wt 3 (F 0) C
  d : ∀ z z', Wt 3 (fun x => F z x - F z' x) (C * |z - z'|)

theorem Bw.add {ι : Type*} [Fintype ι] {C C' : ℝ} : ∀ {n : ℕ} {H H' : (ι → ℝ) → ℝ}, Bw n H C → Bw n H' C' → Bw n (fun x => H x + H' x) (C + C')
  | 0, _, _, h, h' => fun x => (abs_add_le _ _).trans (add_le_add (h x) (h' x))
  | n + 1, H, H', h, h' => ⟨fun x => (abs_add_le _ _).trans (add_le_add (h.1 x) (h'.1 x)), h.2.1.add h'.2.1, fun ν hν => by
      have : (fun x => fderiv ℝ (fun x => H x + H' x) x ν) = fun x => fderiv ℝ H x ν + fderiv ℝ H' x ν := by
        funext x; rw [fderiv_fun_add (h.2.1 x) (h'.2.1 x)]; rfl
      rw [this]; exact (h.2.2 ν hν).add (h'.2.2 ν hν)⟩

theorem Smo.mono {F : ℝ → (Fin r → ℝ) → ℝ} {C C' : ℝ} (h : Smo F C) (hC : C ≤ C') : Smo F C' :=
  ⟨h.z.mono hC, fun z z' => (h.d z z').mono (mul_le_mul_of_nonneg_right hC (abs_nonneg _))⟩

theorem Smo.bw {F : ℝ → (Fin r → ℝ) → ℝ} {C : ℝ} (h : Smo F C) (z : ℝ) : Bw 3 (F z) (C + C * |z|) := by
  have := h.z.bw.add (h.d z 0).bw
  simpa using this

theorem Smo.step {F : ℝ → (Fin r → ℝ) → ℝ} {C P : ℝ} (h : Smo F C) (hP : 0 < P) (l : ℤ) : Wt 3 (fun x => P * (F (l / P) x - F (((l - 1 : ℤ) : ℝ) / P) x)) C := by
  have := (h.d (l / P) (((l - 1 : ℤ) : ℝ) / P)).smul P
  have e : |P| * (C * |(l : ℝ) / P - ((l - 1 : ℤ) : ℝ) / P|) = C := by
    rw [← sub_div, show (l : ℝ) - ((l - 1 : ℤ) : ℝ) = 1 by push_cast; ring, abs_div, abs_one, abs_of_pos hP]; field_simp
  rwa [e] at this

theorem ind_tele (φ : ℤ → ℝ) {B L : ℕ} {T : ℤ} (h1 : -(B : ℤ) ≤ T) (h2 : T ≤ L) : φ T = φ 0 + ∑ l ∈ Ioc (-(B : ℤ)) L, ind l T * (φ l - φ (l - 1)) := by
  have := telescope φ (A := -(B : ℤ)) (A' := L) h1 h2 (by omega) (by omega)
  unfold ind; linarith

theorem Ew_abs {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} (h0 : ∀ δ, 0 ≤ ω δ) {Φ : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ} {b : Δ → ℝ} (h : ∀ δ, ω δ ≠ 0 → |Av (Φ δ)| ≤ b δ) :
    |Ew M M' ω Φ| ≤ ∑ δ, ω δ * b δ := by
  rw [Ew_Av]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun δ _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 δ)]
  by_cases hδ : ω δ = 0
  · simp [hδ]
  · exact mul_le_mul_of_nonneg_left (h δ hδ) (h0 δ)

variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {d : Δ → Fin M → ℝ} {d' : Δ → Fin M' → ℝ} {Qf : Δ → ℝ} {A s R Q₀ p e₀ C P S Q : ℝ} {B L : ℕ}

/-- a cutoff read from the sets `D l`, `D' l` -/
structure Cut (T : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℤ) (ω : Δ → ℝ) (ρ : Fin M → Fin r) (ρ' : Fin M' → Fin r) (i : Fin r) (D : ℤ → Finset (Fin M)) (D' : ℤ → Finset (Fin M'))
    (p e₀ : ℝ) (B L : ℕ) (S Q : ℝ) : Prop where
  ge : ∀ δ π π', -(B : ℤ) ≤ T δ π π'
  le : ∀ δ π π', T δ π π' ≤ L
  acc : ∃ G : Δ → ℤ → Finset (Fin M) → Finset (Fin M') → Prop, ∀ δ, ω δ ≠ 0 → ∀ π π' l, -(B : ℤ) < l → l ≤ L → (l ≤ T δ π π' ↔ G δ l (π • D l) (π' • D' l))
  lay : ∀ l, -(B : ℤ) ≤ l → l ≤ L → Lay ρ i (D l) (D 0) p e₀ (|(l : ℝ)| + 1)
  lay' : ∀ l, -(B : ℤ) ≤ l → l ≤ L → Lay ρ' i (D' l) (D' 0) p e₀ (|(l : ℝ)| + 1)
  mom : Ew M M' ω (fun δ π π' => (T δ π π' : ℝ) ^ 16) ≤ Q * S ^ 16

/-- the error of a layer without `|l|` -/
noncomputable def gz (R e₀ Q₀ : ℝ) : ℝ := (2 / R + e₀) * (√Q₀ + Q₀)

theorem row_fixed {T : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℤ} {ρ : Fin M → Fin r} {ρ' : Fin M' → Fin r} {i : Fin r} {D : ℤ → Finset (Fin M)} {D' : ℤ → Finset (Fin M')}
    (c : Cut T ω ρ ρ' i D D' p e₀ B L S Q) (h0 : ∀ δ, 0 ≤ ω δ) (h1 : ∑ δ, ω δ ≤ 1) (hS : 1 ≤ S) (hQ : 0 ≤ Q) (hP : 0 < P) (hr3 : 3 ≤ r) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ e₀) (Q00 : 0 ≤ Q₀) (he : e₀ ≤ 1 / (16 * r ^ 2)) (Lb : ∀ δ, ω δ ≠ 0 → Lab (d δ) (d' δ) A s (Qf δ) R) (hA : 0 ≤ A) (hs : 0 ≤ s) (hQ0 : ∀ δ, ω δ ≠ 0 → Qf δ ≤ Q₀) {F : Δ → ℝ → (Fin r → ℝ) → ℝ}
    (R0 : 0 < R) (hC : 0 ≤ C) (hF : ∀ δ, ω δ ≠ 0 → Smo (F δ) C) :
    |Ew M M' ω fun δ π π' => P * (F δ (T δ π π' / P) (x2 (d δ) (d' δ) (fun q => ev (ρ q)) (fun q => ev (ρ' q)) π π') -
        bar hr i (Qf δ) (F δ (T δ π π' / P)) (sc (d δ) (π • D 0) + sc (d' δ) (π' • D' 0)))| ≤
      C * kl r A s p * (P * (2 / R ^ 2 + gz R e₀ Q₀) + 4 * ct Q * (2 * S ^ 2 * (2 / R ^ 2) + S * gz R e₀ Q₀)) := by
  classical
  obtain ⟨G, hG⟩ := c.acc
  have ct0 := (ct_pos Q).le
  have kl0 : 0 ≤ kl r A s p := by unfold kl; positivity
  set X : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → Fin r → ℝ := fun δ π π' => x2 (d δ) (d' δ) (fun q => ev (ρ q)) (fun q => ev (ρ' q)) π π' with hX
  set Y : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ := fun δ π π' => sc (d δ) (π • D 0) + sc (d' δ) (π' • D' 0) with hY
  set g := gz R e₀ Q₀ with hg
  set y := (2 : ℝ) / R ^ 2 with hy
  have y0 : 0 ≤ y := by positivity
  have g0 : 0 ≤ g := by rw [hg]; unfold gz; positivity
  have gδ : ∀ δ, ω δ ≠ 0 → 0 ≤ (2 / R + e₀) * (√(Qf δ) + Qf δ) ∧ (2 / R + e₀) * (√(Qf δ) + Qf δ) ≤ g := fun δ hδ => by
    have := (Lb δ hδ).Q0
    refine ⟨by positivity, ?_⟩
    rw [hg]; unfold gz
    exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (hQ0 δ hδ)) (hQ0 δ hδ)) (by positivity)
  set H : Δ → ℤ → (Fin r → ℝ) → ℝ := fun δ l x => P * (F δ (l / P) x - F δ (((l - 1 : ℤ) : ℝ) / P) x) with hH
  -- the layers
  have tel : ∀ δ, ω δ ≠ 0 → ∀ π π', P * (F δ (T δ π π' / P) (X δ π π') - bar hr i (Qf δ) (F δ (T δ π π' / P)) (Y δ π π')) =
      P * (1 * (F δ 0 (X δ π π') - bar hr i (Qf δ) (F δ 0) (Y δ π π'))) +
        ∑ l ∈ Ioc (-(B : ℤ)) L, ind l (T δ π π') * (H δ l (X δ π π') - bar hr i (Qf δ) (H δ l) (Y δ π π')) := fun δ hδ π π' => by
    have := ind_tele (fun l : ℤ => P * (F δ (l / P) (X δ π π') - bar hr i (Qf δ) (F δ (l / P)) (Y δ π π'))) (c.ge δ π π') (c.le δ π π')
    simp only [Int.cast_zero, zero_div] at this
    rw [this, one_mul]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    have b1 := (hF δ hδ).bw (l / P); have b2 := (hF δ hδ).bw (((l - 1 : ℤ) : ℝ) / P)
    have m1 : Bw 3 (F δ (l / P)) (max (C + C * |(l : ℝ) / P|) (C + C * |((l - 1 : ℤ) : ℝ) / P|)) := b1.mono (le_max_left _ _)
    have m2 : Bw 3 (F δ (((l - 1 : ℤ) : ℝ) / P)) (max (C + C * |(l : ℝ) / P|) (C + C * |((l - 1 : ℤ) : ℝ) / P|)) := b2.mono (le_max_right _ _)
    simp only [hH]
    rw [bar_lin m1 m2]; ring
  have E1 : Ew M M' ω (fun δ π π' => P * (F δ (T δ π π' / P) (X δ π π') - bar hr i (Qf δ) (F δ (T δ π π' / P)) (Y δ π π'))) =
      P * Ew M M' ω (fun δ π π' => 1 * (F δ 0 (X δ π π') - bar hr i (Qf δ) (F δ 0) (Y δ π π'))) +
        ∑ l ∈ Ioc (-(B : ℤ)) L, Ew M M' ω fun δ π π' => ind l (T δ π π') * (H δ l (X δ π π') - bar hr i (Qf δ) (H δ l) (Y δ π π')) := by
    rw [← Ew_sum, ← Ew_mul, ← Ew_add]
    unfold Ew
    refine sum_congr rfl fun δ _ => ?_
    by_cases hδ : ω δ = 0
    · rw [hδ, zero_mul, zero_mul]
    · simp only [tel δ hδ]
  rw [E1]
  have base : |Ew M M' ω (fun δ π π' => 1 * (F δ 0 (X δ π π') - bar hr i (Qf δ) (F δ 0) (Y δ π π')))| ≤ C * kl r A s p * (y + g) := by
    have m1 : (m4 fun (_ : Equiv.Perm (Fin M)) (_ : Equiv.Perm (Fin M')) => (1 : ℝ)) = 1 := by unfold m4 Av; simp
    refine (Ew_abs h0 (b := fun _ => C * kl r A s p * (y + g)) fun δ hδ => ?_).trans ?_
    · have := layer (Lb δ hδ) hr3 hr hp hp1 he (c.lay 0 (by omega) (by omega)) (c.lay' 0 (by omega) (by omega)) (hF δ hδ).z.bw fun _ _ => 1
      rw [m1, mul_one, Int.cast_zero, abs_zero, zero_add, one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith [(gδ δ hδ).2]) (by positivity))
    · rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) h1
  have lays : ∀ l ∈ Ioc (-(B : ℤ)) L, |Ew M M' ω fun δ π π' => ind l (T δ π π') * (H δ l (X δ π π') - bar hr i (Qf δ) (H δ l) (Y δ π π'))| ≤
      C * kl r A s p * ((|(l : ℝ)| + 1) * y + g) * √√(Ew M M' ω fun δ π π' => ind l (T δ π π') ^ 4) := fun l hl => by
    rw [mem_Ioc] at hl
    refine (Ew_abs h0 (b := fun δ => C * kl r A s p * ((|(l : ℝ)| + 1) * y + g) * m4 fun π π' => ind l (T δ π π')) fun δ hδ => ?_).trans ?_
    · have := layer (Lb δ hδ) hr3 hr hp hp1 he (c.lay l hl.1.le hl.2) (c.lay' l hl.1.le hl.2) ((hF δ hδ).step hP l).bw
        fun Z Z' => (if G δ l Z Z' then 1 else 0) - if l ≤ 0 then 1 else 0
      have e : ∀ π π', ((if G δ l (π • D l) (π' • D' l) then (1 : ℝ) else 0) - if l ≤ 0 then 1 else 0) = ind l (T δ π π') := fun π π' => by
        unfold ind; rw [if_congr (hG δ hδ π π' l hl.1 hl.2) rfl rfl]
      simp only [e] at this
      exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [(gδ δ hδ).2]) (by positivity)) (m4_nonneg _))
    · simp only [mul_left_comm (ω _)]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_m4 h0 h1 fun δ π π' => ind l (T δ π π')) (by positivity)
  obtain ⟨s1, s2⟩ := sum_ind h0 h1 hS hQ T c.mom B L
  set x : ℤ → ℝ := fun l => √√(Ew M M' ω fun δ π π' => ind l (T δ π π') ^ 4) with hx
  have tot : ∑ l ∈ Ioc (-(B : ℤ)) L, C * kl r A s p * ((|(l : ℝ)| + 1) * y + g) * x l ≤ C * kl r A s p * (4 * ct Q * (2 * S ^ 2 * y + S * g)) := by
    have e : ∑ l ∈ Ioc (-(B : ℤ)) L, C * kl r A s p * ((|(l : ℝ)| + 1) * y + g) * x l =
        C * kl r A s p * (y * ∑ l ∈ Ioc (-(B : ℤ)) L, |(l : ℝ)| * x l + (y + g) * ∑ l ∈ Ioc (-(B : ℤ)) L, x l) := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ y * (4 * ct Q * S ^ 2) + (y + g) * (4 * ct Q * S) := by gcongr
      _ = 4 * ct Q * (S ^ 2 * y + S * y + S * g) := by ring
      _ ≤ _ := by
        have : S * y ≤ S ^ 2 * y := by gcongr; nlinarith
        gcongr; linarith
  refine (abs_add_le _ _).trans ((add_le_add ((abs_mul _ _).trans_le ?_) ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum lays).trans tot))).trans_eq (?_ : P * (C * kl r A s p * (y + g)) + _ = _))
  · rw [abs_of_pos hP]; exact mul_le_mul_of_nonneg_left base hP.le
  · ring

end Last.Comp
