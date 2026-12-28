module

public import FixedProof.Packets.Center
public import FixedProof.Packets.Lift

@[expose] public section

/-!
# The part of low degree

The projection of the conditional mean `zeta` to functions of single letters is bounded by the one of `d`.
-/

open Finset LastTools

namespace Packets

lemma sq_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
lemma sq_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]

lemma cnd_add (f g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : cnd (fun x => f x + g x) p j = cnd f p j + cnd g p j := by
  unfold cnd; rw [← mul_add, ← um_add]; congr 2; funext x; split_ifs <;> simp

lemma degOne_add (f g : (ι → Fin r) → ℝ) : degOne (fun x => f x + g x) ≤ 2 * degOne f + 2 * degOne g := by
  unfold degOne
  have h : ∀ p, (∑ j, (cnd (fun x => f x + g x) p j - um fun x => f x + g x) ^ 2) / r ≤
      2 * ((∑ j, (cnd f p j - um f) ^ 2) / r) + 2 * ((∑ j, (cnd g p j - um g) ^ 2) / r) := fun p => by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg r)
    rw [cnd_add, um_add]
    have := sq_two (cnd f p j - um f) (cnd g p j - um g)
    refine le_trans (le_of_eq ?_) this; ring
  have h2 := sum_le_sum fun p (_ : p ∈ univ) => h p
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
  have h3 : um (fun x => f x + g x) ^ 2 ≤ 2 * um f ^ 2 + 2 * um g ^ 2 := by rw [um_add]; exact sq_two (um f) (um g)
  linarith

/-- the coefficients of the part of degree one -/
noncomputable def c1 (g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : ℝ := cnd g p j - um g

lemma sum_cnd (g : (ι → Fin r) → ℝ) (p : ι) : ∑ j, cnd g p j = r * um g := by
  unfold cnd; rw [← mul_sum, ← um_sum]; congr 2; funext x; simp

lemma sum_c1 (g : (ι → Fin r) → ℝ) (p : ι) : ∑ j, c1 g p j = 0 := by
  unfold c1; rw [sum_sub_distrib, sum_cnd]; simp

/-- pairing with a sum of centred functions of letters -/
lemma um_add_fun (g : (ι → Fin r) → ℝ) {l : ι → Fin r → ℝ} (hl : ∀ p, ∑ j, l p j = 0) :
    um (fun x => (∑ p, l p (x p)) * g x) = ∑ p, (∑ j, l p j * c1 g p j) / r := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have e : ∀ x : ι → Fin r, (∑ p, l p (x p)) * g x = ∑ p, ∑ j, l p j * (if x p = j then g x else 0) := fun x => by
    rw [sum_mul]; exact sum_congr rfl fun p _ => by simp
  simp only [e, um_sum, um_mul]
  refine sum_congr rfl fun p _ => ?_
  unfold c1 cnd; simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, hl p, zero_mul, sub_zero, sum_div]
  exact sum_congr rfl fun j _ => by field_simp

lemma um_sq_fun {l : ι → Fin r → ℝ} (hl : ∀ p, ∑ j, l p j = 0) :
    um (fun x => (∑ p, l p (x p)) ^ 2) = (∑ p, ∑ j, l p j ^ 2) / r := by
  have := imean_sq_sum (um_prob (ι := ι) (r := r)) l fun p => by simp only [cmean, ← mul_sum, hl p, mul_zero]
  refine (show um _ = _ from this).trans ?_
  rw [sum_div]; refine sum_congr rfl fun p _ => ?_
  unfold cmean; rw [← mul_sum]; ring

/-- the square of the part of degree one -/
noncomputable def sq1 (g : (ι → Fin r) → ℝ) : ℝ := (∑ p, ∑ j, c1 g p j ^ 2) / r

lemma sq1_nonneg (g : (ι → Fin r) → ℝ) : 0 ≤ sq1 g := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg r)
lemma degOne_sq1 (g : (ι → Fin r) → ℝ) : degOne g = um g ^ 2 + sq1 g := by unfold degOne sq1 c1; rw [sum_div]

lemma pair_le (g : (ι → Fin r) → ℝ) {l : ι → Fin r → ℝ} (hl : ∀ p, ∑ j, l p j = 0) :
    |um (fun x => (∑ p, l p (x p)) * g x)| ≤ √(sq1 g) * √((∑ p, ∑ j, l p j ^ 2) / r) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  rw [um_add_fun g hl, ← Real.sqrt_mul (sq1_nonneg g), ← sum_div]
  refine Real.abs_le_sqrt ?_
  have h : (∑ p, ∑ j, l p j * c1 g p j) ^ 2 ≤ (∑ p, ∑ j, c1 g p j ^ 2) * ∑ p, ∑ j, l p j ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × Fin r)) (fun q => c1 g q.1 q.2) fun q => l q.1 q.2
    simp only [Fintype.sum_prod_type] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => mul_comm _ _
  unfold sq1
  rw [div_pow, div_mul_div_comm, ← sq]; gcongr
end

namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ} {D : Finset (X.ι → Fin r)}

/-- constant of the projection bound -/
noncomputable def cJ (r : ℕ) : ℝ := cK + (10 * cG * √(cE r) + 2 * cK + 90 * r ^ 3 * cG * (√(cE r) + 1)) * r

lemma tau_le_one : X.τ ≤ 1 := by
  have h1 := X.small'; have h2 := X.R_ge; have h3 := X.r3; have h4 := X.τ_pos
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  have h5 : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ (by linarith)
  have h6 : (1 : ℝ) ≤ X.R ^ 4 := one_le_pow₀ h2
  calc X.τ ≤ 100000 * 1 * 1 * (X.τ * 1) := by linarith
    _ ≤ 100000 * r ^ 6 * r.factorial * (X.τ * X.R ^ 4) := by gcongr
    _ ≤ 1 := h1

lemma Dm_le (h : X.Test ϑ D) : X.Dm D ≤ √(ϑ * X.Dm D) := by
  have h0 := Dm_nonneg (X := X) (D := D)
  refine Real.le_sqrt_of_sq_le ?_
  have : X.Dm D ≤ ϑ := by
    refine (um_mono fun x => ?_).trans (um_one ϑ).le
    by_cases hd : X.df D x = 0
    · rw [hd]; simpa using h.h0
    · exact (mul_le_of_le_one_left (abs_nonneg _) (df_abs x)).trans (h.df_supp hd)
  rw [sq]; exact mul_le_mul_of_nonneg_right this h0

lemma sqrt_um_Er : √(um fun x => X.Er x ^ 2) ≤ √(cE r) * X.τ := by
  refine (Real.sqrt_le_sqrt X.Er_sq).trans (le_of_eq ?_)
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq X.τ_pos.le]

lemma um_cs' {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : (ι → Fin r) → ℝ} {a b : ℝ} (hf : √(um fun x => f x ^ 2) ≤ a) (hg : √(um fun x => g x ^ 2) ≤ b) :
    um (fun x => |f x| * |g x|) ≤ a * b := by
  have := um_cs (fun x => |f x|) fun x => |g x|
  simp only [sq_abs] at this
  exact (le_abs_self _).trans (this.trans (mul_le_mul hf hg (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hf)))

/-- the density on the support of `d` -/
lemma A_supp (h : X.Test ϑ D) {u : ℤ} (hu : u ∈ X.win) (x : X.ι → Fin r) :
    |X.A (X.η * u) x * X.df D x| ≤ cG * w (X.η * u) ^ 2 * (X.Er x + 1) := by
  have hG := cG_ge; have hw := w_pos (X.η * u); have hE := X.Er_nonneg x
  by_cases hd : X.df D x = 0
  · rw [hd, mul_zero, abs_zero]; positivity
  have hV := (h.df_supp hd).trans h.h1
  have h1 := X.AB (X.win_s hu) x (region hV)
  have h2 : Bd (X.η * u) (X.V x) ≤ cG * w (X.η * u) ^ 2 := by
    have h3 : Bd (X.η * u) (X.V x) ≤ Real.exp (|X.η * u| - (X.η * u) ^ 2 / 12) :=
      Real.exp_le_exp.2 (by have := region (s := X.η * u) hV; nlinarith [sq_nonneg (X.η * u)])
    refine h3.trans ((gauss _).trans ?_)
    have h4 : w (X.η * u) ^ 4 ≤ w (X.η * u) ^ 2 := pow_le_pow_of_le_one hw.le (w_le_one _) (by norm_num)
    calc _ ≤ cG / 2 * w (X.η * u) ^ 2 := by gcongr
      _ ≤ _ := by gcongr; linarith
  have h5 : 0 < Bd (X.η * u) (X.V x) := Real.exp_pos _
  have h6 : |X.A (X.η * u) x| ≤ cG * w (X.η * u) ^ 2 * (X.Er x + 1) := by
    have := abs_add_le (X.A (X.η * u) x - Bd (X.η * u) (X.V x)) (Bd (X.η * u) (X.V x))
    rw [sub_add_cancel, abs_of_pos h5] at this; linarith
  rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (df_abs x)).trans h6

/-- the correlation of a function of letters at time `0` with the change of the cutoff -/
theorem Test.corr (h : X.Test ϑ D) (j : Fin r) {l : X.ι → Fin r → ℝ} (hl : ∀ p, ∑ i, l p i = 0) :
    |X.E (fun ω => (∑ p, l p (X.Y j 0 0 ω p)) * (X.t D j ω - X.t X.B0 j ω))| ≤
      cJ r * (√(sq1 (X.df D)) + √(ϑ * X.Dm D) + X.τ) * √((∑ p, ∑ i, l p i ^ 2) / r) := by
  have hη := X.η_pos; have hτ := X.τ_pos; have hG := cG_ge; have hK := cK_ge; have hr := X.r3
  have hτ1 := tau_le_one (X := X)
  set Λ := √((∑ p, ∑ i, l p i ^ 2) / r) with hΛ
  have Λ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  set S := ∑ p, X.ml l p ^ 2 with hS
  have hSΛ : √S ≤ r * Λ := by
    have e : S = r * ((∑ p, ∑ i, l p i ^ 2) / r) := by rw [hS]; simp only [X.ml_sq]; field_simp
    rw [e, Real.sqrt_mul (by positivity)]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  set lf : (X.ι → Fin r) → ℝ := fun x => ∑ p, l p (x p) with hlf
  have lf2 : √(um fun x => lf x ^ 2) = Λ := by rw [um_sq_fun hl]
  set P := √(sq1 (X.df D)) with hP
  set Θ := √(ϑ * X.Dm D) with hΘ
  have P0 : 0 ≤ P := Real.sqrt_nonneg _
  have Θ0 : 0 ≤ Θ := Real.sqrt_nonneg _
  set q := √(cE r) with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  -- decomposition
  have e1 : X.E (fun ω => lf (X.Y j 0 0 ω) * (X.t D j ω - X.t X.B0 j ω)) =
      um (fun x => X.hA x * (lf x * X.df D x)) + X.cov l * um (fun x => X.hA1 x * X.df D x) +
        X.η * ∑ u ∈ X.win, um fun x => X.A (X.η * u) x * X.df D x * X.Fl l j u x := by
    rw [← law_sum j]
    have e2 : X.cov l * um (fun x => X.hA1 x * X.df D x) = X.η * ∑ u ∈ X.win, um fun x => X.A (X.η * u) x * X.df D x * (X.η * u * X.cov l) := by
      rw [← um_mul, ← um_sum, ← um_mul]; congr 1; funext x
      unfold hA1; rw [mul_sum, sum_mul, mul_sum, mul_sum]; exact sum_congr rfl fun u _ => by ring
    rw [e2, X.E_mul, X.E_sum, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
    have e3 : X.E (fun ω => lf (X.Y j 0 0 ω) * (X.t D j ω - X.t X.B0 j ω)) =
        X.η * ∑ u ∈ X.win, X.E fun ω => lf (X.Y j 0 0 ω) * X.df D (X.Y j 0 u ω) := by
      rw [← X.E_sum, ← X.E_mul]; congr 1; funext ω; rw [t_sub, mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun u _ => by ring
    rw [e3]; congr 1
    refine sum_congr rfl fun u hu => ?_
    have e4 : ∀ ω, lf (X.Y j 0 0 ω) * X.df D (X.Y j 0 u ω) = lf (X.Y j 0 u ω) * X.df D (X.Y j 0 u ω) +
        ∑ p, X.ch l j u p (ω p) * X.df D (X.Y j 0 u ω) := fun ω => by
      rw [← sum_mul, ← add_mul]; congr 1
      simp only [hlf]; rw [← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_
      unfold ch Y; rw [rd_zero]; ring
    simp only [e4]
    rw [X.E_add, X.E_sum, add_assoc]; congr 1
    rw [sum_congr rfl fun p _ => X.lift j hu p (X.ch l j u p) (X.df D), ← um_sum, ← um_add]
    congr 1; funext x
    rw [← mul_sum, ← mul_add]; congr 1
    unfold Fl kk; ring
  -- first term
  have b1 : |um fun x => X.hA x * (lf x * X.df D x)| ≤ (cK * P + (5 * cG * q + cK) * X.τ + cK * Θ) * Λ := by
    have p1 : |um fun x => X.hA x * (lf x * X.df D x) - X.h0 0 * (lf x * X.df D x)| ≤ ((5 * cG * q + cK) * X.τ + cK * Θ) * Λ := by
      refine (um_abs _).trans ?_
      have k : ∀ x, |X.hA x * (lf x * X.df D x) - X.h0 0 * (lf x * X.df D x)| ≤
          5 * cG * (|X.Er x| * |lf x|) + (cK * X.τ * (|(1 : ℝ)| * |lf x|) + cK * (|X.df D x * X.V x ^ 2| * |lf x|)) := by
        intro x
        have hE := X.Er_nonneg x
        by_cases hd : X.df D x = 0
        · rw [hd]; simp only [mul_zero, sub_self, abs_zero, zero_mul, abs_one, one_mul, add_zero]; positivity
        have hV := (h.df_supp hd).trans h.h1
        have h1 := (X.hA_sub x hV).1; have h2 := X.h0_sub hV
        have h3 : |X.hA x - X.h0 0| ≤ 5 * cG * X.Er x + cK * (X.V x ^ 2 + X.τ) := by
          have := abs_add_le (X.hA x - X.h0 (X.V x)) (X.h0 (X.V x) - X.h0 0)
          rw [sub_add_sub_cancel] at this; linarith
        have d1 : |X.df D x| = 1 := by
          have := df_sq (D := D) x; rw [← sq_abs, sq] at this
          have h0 := abs_ne_zero.2 hd
          exact mul_right_cancel₀ h0 (by rw [this, one_mul])
        rw [← sub_mul, abs_mul, abs_mul, d1, mul_one, abs_mul (X.df D x), d1, one_mul, abs_of_nonneg (sq_nonneg (X.V x)), abs_of_nonneg hE, abs_one]
        refine (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans (le_of_eq (by ring))
      refine (um_mono k).trans ?_
      rw [um_add, um_add, um_mul (5 * cG), um_mul (cK * X.τ), um_mul cK]
      have g1 := um_cs' (sqrt_um_Er (X := X)) lf2.le
      have g2 := um_cs' (f := fun _ : X.ι → Fin r => (1 : ℝ)) (a := 1) (by simp [um_one]) lf2.le
      have g3 := um_cs' (f := fun x => X.df D x * X.V x ^ 2) (a := Θ) (by
        refine Real.sqrt_le_sqrt ?_
        unfold Dm; rw [← um_mul]
        refine um_mono fun x => ?_
        rw [mul_pow, df_sq]
        by_cases hd : X.df D x = 0
        · rw [hd]; simp
        have hV := h.df_supp hd
        have hV1 := hV.trans h.h1
        have a0 := abs_nonneg (X.V x); have a1 := abs_nonneg (X.df D x); have ht := h.h0
        have : (X.V x ^ 2) ^ 2 ≤ ϑ * |X.V x| := by
          rw [← sq_abs (X.V x)]
          calc (|X.V x| ^ 2) ^ 2 = |X.V x| * |X.V x| * |X.V x| ^ 2 := by ring
            _ ≤ ϑ * |X.V x| * 1 := by gcongr; exact pow_le_one₀ a0 hV1
            _ = _ := mul_one _
        calc _ ≤ |X.df D x| * (ϑ * |X.V x|) := by gcongr
          _ = _ := by ring) lf2.le
      calc _ ≤ 5 * cG * (q * X.τ * Λ) + (cK * X.τ * (1 * Λ) + cK * (Θ * Λ)) :=
            add_le_add (mul_le_mul_of_nonneg_left g1 (by positivity))
              (add_le_add (mul_le_mul_of_nonneg_left g2 (by positivity)) (mul_le_mul_of_nonneg_left g3 (by positivity)))
        _ = _ := by ring
    have p2 : |X.h0 0 * um (fun x => lf x * X.df D x)| ≤ cK * (P * Λ) := by
      have h1 := X.h0_zero_le; have h2 := X.h0_ge (V := 0) (by simp)
      rw [abs_mul, abs_of_nonneg (by linarith)]
      gcongr; exact pair_le (X.df D) hl
    rw [um_sub, um_mul] at p1
    have := abs_add_le (um (fun x => X.hA x * (lf x * X.df D x)) - X.h0 0 * um (fun x => lf x * X.df D x)) (X.h0 0 * um (fun x => lf x * X.df D x))
    rw [sub_add_cancel] at this
    linarith
  -- second term
  have b2 : |X.cov l * um (fun x => X.hA1 x * X.df D x)| ≤ (cK * Θ + (cK + 5 * cG * q) * X.τ) * (r * Λ) := by
    have p1 : |um (fun x => X.hA1 x * X.df D x)| ≤ cK * Θ + (cK + 5 * cG * q) * X.τ := by
      refine (um_abs _).trans ?_
      have k : ∀ x, |X.hA1 x * X.df D x| ≤ cK * (|X.df D x| * |X.V x|) + (cK * X.τ + 5 * cG * X.Er x) := by
        intro x
        have hE := X.Er_nonneg x
        by_cases hd : X.df D x = 0
        · rw [hd]; simp only [mul_zero, abs_zero, zero_mul, zero_add]; positivity
        have hV := (h.df_supp hd).trans h.h1
        have h1 := (X.hA_sub x hV).2; have h2 := X.h1_le hV
        have h3 : |X.hA1 x| ≤ 5 * cG * X.Er x + cK * (|X.V x| + X.τ) := by
          have := abs_add_le (X.hA1 x - X.h1 (X.V x)) (X.h1 (X.V x))
          rw [sub_add_cancel] at this; linarith
        have h4 := df_abs (D := D) x
        rw [abs_mul]
        calc _ ≤ (5 * cG * X.Er x + cK * (|X.V x| + X.τ)) * |X.df D x| := by gcongr
          _ = cK * (|X.df D x| * |X.V x|) + (cK * X.τ + 5 * cG * X.Er x) * |X.df D x| := by ring
          _ ≤ _ := by gcongr; exact mul_le_of_le_one_right (by positivity) h4
      refine (um_mono k).trans ?_
      rw [um_add, um_mul, um_add, um_one, um_mul]
      have g1 := um_Er (X := X); have g2 := Dm_le h
      have g3 : X.Dm D = um fun x => |X.df D x| * |X.V x| := rfl
      rw [← g3]
      calc _ ≤ cK * Θ + (cK * X.τ + 5 * cG * (q * X.τ)) := by gcongr
        _ = _ := by ring
    have p2 := (X.cov_le l).trans hSΛ
    rw [abs_mul, mul_comm]
    exact mul_le_mul p1 p2 (abs_nonneg _) (by positivity)
  -- fluctuations
  have b3 : |X.η * ∑ u ∈ X.win, um fun x => X.A (X.η * u) x * X.df D x * X.Fl l j u x| ≤ 90 * r ^ 3 * cG * (q + 1) * X.τ * (r * Λ) := by
    rw [mul_sum]
    have k : ∀ u ∈ X.win, |X.η * um fun x => X.A (X.η * u) x * X.df D x * X.Fl l j u x| ≤
        18 * r ^ 3 * cG * (q + 1) * X.τ * (r * Λ) * (X.η * w (X.η * u)) := by
      intro u hu
      set s := X.η * (u : ℝ) with hs
      have hw := w_pos s
      have f1 : √(um fun x => X.Fl l j u x ^ 2) ≤ 9 * r ^ 3 * X.τ * (|s| + s ^ 2) * (r * Λ) := by
        refine (Real.sqrt_le_sqrt (X.Fl_sq l j hu)).trans ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; gcongr
      have f2 : |um fun x => X.A s x * X.df D x * X.Fl l j u x| ≤ cG * w s ^ 2 * ((q * X.τ + 1) * (9 * r ^ 3 * X.τ * (|s| + s ^ 2) * (r * Λ))) := by
        refine (um_abs _).trans ?_
        have k2 : ∀ x, |X.A s x * X.df D x * X.Fl l j u x| ≤ cG * w s ^ 2 * (|X.Er x| * |X.Fl l j u x| + |(1 : ℝ)| * |X.Fl l j u x|) := fun x => by
          rw [abs_mul, abs_one, ← add_mul, ← mul_assoc, abs_of_nonneg (X.Er_nonneg x)]
          exact mul_le_mul_of_nonneg_right (A_supp h hu x) (abs_nonneg _)
        refine (um_mono k2).trans ?_
        rw [um_mul, um_add]
        have g1 := um_cs' (sqrt_um_Er (X := X)) f1
        have g2 := um_cs' (f := fun _ : X.ι → Fin r => (1 : ℝ)) (a := 1) (by simp [um_one]) f1
        gcongr; rw [add_mul]; exact add_le_add g1 g2
      have f3 : w s ^ 2 * (|s| + s ^ 2) ≤ 2 * w s := by
        have h1 := abs_mul_w s; have h2 := sq_mul_w s
        calc _ = w s * (|s| * w s + s ^ 2 * w s) := by ring
          _ ≤ w s * (1 + 1) := by gcongr
          _ = _ := by ring
      have f4 : q * X.τ + 1 ≤ q + 1 := by nlinarith
      rw [abs_mul, abs_of_pos hη]
      calc _ ≤ X.η * (cG * w s ^ 2 * ((q * X.τ + 1) * (9 * r ^ 3 * X.τ * (|s| + s ^ 2) * (r * Λ)))) := by gcongr
        _ = X.η * cG * (q * X.τ + 1) * (9 * r ^ 3 * X.τ * (r * Λ)) * (w s ^ 2 * (|s| + s ^ 2)) := by ring
        _ ≤ X.η * cG * (q + 1) * (9 * r ^ 3 * X.τ * (r * Λ)) * (2 * w s) := by gcongr
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum k).trans ?_)
    rw [← mul_sum]
    have := sum_w hη X.η_le_one X.win
    calc _ ≤ 18 * r ^ 3 * cG * (q + 1) * X.τ * (r * Λ) * 5 := by gcongr
      _ = _ := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  have e : cJ r = cK + (10 * cG * q + 2 * cK + 90 * r ^ 3 * cG * (q + 1)) * r := rfl
  rw [e]
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have z1 : 0 ≤ cG * q := by positivity
  have t1 : cK * P + (5 * cG * q + cK) * X.τ + cK * Θ + (cK * Θ + (cK + 5 * cG * q) * X.τ) * r + 90 * r ^ 3 * cG * (q + 1) * X.τ * r ≤
      (cK + (10 * cG * q + 2 * cK + 90 * r ^ 3 * cG * (q + 1)) * r) * (P + Θ + X.τ) := by
    have u1 : 0 ≤ (10 * cG * q + 2 * cK + 90 * r ^ 3 * cG * (q + 1)) * r * P := by positivity
    have u2 : 0 ≤ (10 * cG * q + 90 * r ^ 3 * cG * (q + 1)) * r * Θ := by positivity
    have u3 : 0 ≤ cK * r * Θ := by positivity
    have u4 : 5 * cG * q * X.τ * 1 ≤ 5 * cG * q * X.τ * r := by gcongr
    have u5 : 0 ≤ cK * r * X.τ := by positivity
    linarith
  calc _ = (cK * P + (5 * cG * q + cK) * X.τ + cK * Θ + (cK * Θ + (cK + 5 * cG * q) * X.τ) * r + 90 * r ^ 3 * cG * (q + 1) * X.τ * r) * Λ := by ring
    _ ≤ _ := by gcongr

/-- constant of the part of low degree -/
noncomputable def cM (r : ℕ) : ℝ := 2 * (4 * (cK ^ 2 + cA r ^ 2) + 3 * cJ r ^ 2) + 2 * cT r

/-- **The part of low degree of the conditional mean** -/
theorem Test.low (h : X.Test ϑ D) (j : Fin r) :
    degOne (X.zeta D j) ≤ cM r * (degOne (X.df D) + ϑ * X.Dm D + X.τ) := by
  have hτ := X.τ_pos; have hτ1 := tau_le_one (X := X); have hK := cK_ge; have hG := cG_ge
  have hD := Dm_nonneg (X := X) (D := D); have hϑ := h.h0
  set z : (X.ι → Fin r) → ℝ := fun x => X.zeta D j x - X.zeta X.B0 j x with hz
  have e0 : ∀ l : (X.ι → Fin r) → ℝ, um (fun x => l x * z x) = X.E fun ω => l (X.Y j 0 0 ω) * (X.t D j ω - X.t X.B0 j ω) := by
    intro l
    have h1 := zeta_spec (X := X) D j l; have h2 := zeta_spec (X := X) X.B0 j l
    have h3 := X.word_zero j fun x => l x * z x
    rw [U_um] at h3
    rw [← h3]
    simp only [hz, mul_sub, X.E_sub]; rw [h1, h2, ← X.E_sub, ← X.E_sub]; congr 1; funext ω
    unfold Zj; ring
  -- the mean
  have m1 : um z ^ 2 ≤ 4 * (cK ^ 2 + cA r ^ 2) * (degOne (X.df D) + ϑ * X.Dm D + X.τ) := by
    have h1 := e0 fun _ => 1
    simp only [one_mul] at h1
    have h1' : um z = X.E fun ω => X.t D j ω - X.t X.B0 j ω := h1
    have h2 := h.mean_sub j
    rw [← h1'] at h2
    have h3 := X.h0_zero_le; have h4 := X.h0_ge (V := 0) (by simp)
    have h5 : um z ^ 2 ≤ 2 * (X.h0 0 * um (X.df D)) ^ 2 + 2 * (cA r * (ϑ * X.Dm D + X.τ)) ^ 2 := by
      have a := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at a
      have := sq_two (um z - X.h0 0 * um (X.df D)) (X.h0 0 * um (X.df D))
      rw [sub_add_cancel] at this; linarith
    have h6 : (ϑ * X.Dm D + X.τ) ^ 2 ≤ 2 * (ϑ * X.Dm D + X.τ) := by
      have : X.Dm D ≤ 1 := by
        refine (um_mono fun x => ?_).trans (um_one 1).le
        by_cases hd : X.df D x = 0
        · rw [hd]; simp
        · exact mul_le_one₀ (df_abs x) (abs_nonneg _) ((h.df_supp hd).trans h.h1)
      have : ϑ * X.Dm D ≤ 1 := mul_le_one₀ h.h1 hD this
      have : 0 ≤ ϑ * X.Dm D := by positivity
      nlinarith
    have h7 : um (X.df D) ^ 2 ≤ degOne (X.df D) := by rw [degOne_sq1]; linarith [sq1_nonneg (X.df D)]
    have h8 : (X.h0 0) ^ 2 ≤ cK ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    have h9 := degOne_nonneg (X.df D)
    have h10 : 0 ≤ ϑ * X.Dm D := by positivity
    calc _ ≤ 2 * (cK ^ 2 * degOne (X.df D)) + 2 * (cA r ^ 2 * (2 * (ϑ * X.Dm D + X.τ))) := by
          refine h5.trans ?_
          rw [mul_pow, mul_pow]; gcongr
      _ ≤ _ := by
          have w1 : 0 ≤ cK ^ 2 * degOne (X.df D) := by positivity
          have w2 : 0 ≤ cK ^ 2 * (ϑ * X.Dm D + X.τ) := by positivity
          have w3 : 0 ≤ cA r ^ 2 * degOne (X.df D) := by positivity
          linarith
  -- degree one
  have m2 : sq1 z ≤ 3 * cJ r ^ 2 * (degOne (X.df D) + ϑ * X.Dm D + X.τ) := by
    have h1 := um_add_fun z (l := c1 z) (sum_c1 z)
    have h2 : um (fun x => (∑ p, c1 z p (x p)) * z x) = sq1 z := by
      rw [h1, ← sum_div]; unfold sq1; simp only [sq]
    have h3 := h.corr j (sum_c1 z)
    rw [← e0 fun x => ∑ p, c1 z p (x p), h2] at h3
    have h4 : √((∑ p, ∑ i, c1 z p i ^ 2) / r) = √(sq1 z) := rfl
    rw [h4, abs_of_nonneg (sq1_nonneg z)] at h3
    have s0 := sq1_nonneg z
    set B := cJ r * (√(sq1 (X.df D)) + √(ϑ * X.Dm D) + X.τ) with hB
    have h5 : √(sq1 z) ≤ B := by
      by_cases c : √(sq1 z) = 0
      · rw [c]; have hr := X.r3; unfold cJ at hB; rw [hB]; positivity
      · have c' : 0 < √(sq1 z) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm c)
        refine le_of_mul_le_mul_right ?_ c'
        rw [← sq, Real.sq_sqrt s0]; exact h3
    have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    rw [Real.sq_sqrt s0, hB, mul_pow] at h6
    refine h6.trans ?_
    have h7 := sq_three (√(sq1 (X.df D))) (√(ϑ * X.Dm D)) X.τ
    rw [Real.sq_sqrt (sq1_nonneg _), Real.sq_sqrt (by positivity)] at h7
    have h8 : sq1 (X.df D) ≤ degOne (X.df D) := by rw [degOne_sq1]; linarith [sq_nonneg (um (X.df D))]
    have h9 : X.τ ^ 2 ≤ X.τ := by nlinarith
    calc _ ≤ cJ r ^ 2 * (3 * (degOne (X.df D) + ϑ * X.Dm D + X.τ)) := by gcongr; linarith
      _ = _ := by ring
  have m3 : degOne (X.zeta X.B0 j) ≤ cT r * X.τ := (degOne_le _).trans ((zeta_norm X.B0 j).trans (t0_sub j))
  have m4 := degOne_add z (X.zeta X.B0 j)
  have m5 : (fun x => z x + X.zeta X.B0 j x) = X.zeta D j := by funext x; simp only [hz]; ring
  rw [m5, degOne_sq1 z] at m4
  have h9 := degOne_nonneg (X.df D)
  have h10 : 0 ≤ ϑ * X.Dm D := by positivity
  have hT := cT_nonneg (r := r)
  have m6 : cT r * X.τ ≤ cT r * (degOne (X.df D) + ϑ * X.Dm D + X.τ) := by gcongr; linarith
  unfold cM; linarith

end World
end Packets
