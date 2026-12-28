module

public import FixedProof.Locate.Regress

@[expose] public section

/-! Lemma 51 (regression), the statements. `f` is any test with values in `[0, 1]`. `kap n d = √(vf / 2π)`. -/

open Finset LastTools
open scoped BigOperators

namespace Locate
variable {n d : ℕ}

/-- `‖m_f‖`, the number `k` of the paper -/
noncomputable def knorm (d : ℕ) (f : Finset (Fin n) → ℝ) : ℝ := √(∑ x, cen d f x ^ 2)

/-- the unit vector `a` of the paper, `k a = m_f` -/
noncomputable def dir (d : ℕ) (f : Finset (Fin n) → ℝ) (x : Fin n) : ℝ := cen d f x / knorm d f

/-- `D = E |f - H_c| |c(X)|` -/
noncomputable def defect (d : ℕ) (f : Finset (Fin n) → ℝ) (c : Fin n → ℝ) : ℝ := E d fun X => |f X - half c X| * |Last.lin c X|

lemma knorm_nonneg (f : Finset (Fin n) → ℝ) : 0 ≤ knorm d f := Real.sqrt_nonneg _

lemma knorm_mul_dir (f : Finset (Fin n) → ℝ) (x : Fin n) : knorm d f * dir d f x = cen d f x := by
  unfold dir
  by_cases h : knorm d f = 0
  · have h1 : ∑ x, cen d f x ^ 2 = 0 := (Real.sqrt_eq_zero (sum_nonneg fun _ _ => sq_nonneg _)).1 h
    have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (cen d f x)).1 h1 x (mem_univ x)
    rw [h, zero_mul]; exact (pow_eq_zero_iff (by norm_num)).1 h2 ▸ rfl
  · field_simp

lemma knorm_le_one (h0 : 0 < d) (h : d < n) {f : Finset (Fin n) → ℝ} (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) : knorm d f ≤ 1 := by
  refine Real.sqrt_le_one.2 ((sum_cen_sq_le (by omega) h.le (by omega) f).trans ?_)
  have h1 : E d (fun X => f X ^ 2) ≤ 1 := E_le h.le fun X _ => pow_le_one₀ (hf X).1 (hf X).2
  have h2 := E_nonneg (d := d) (f := fun X => f X ^ 2) fun X _ => sq_nonneg _
  exact mul_le_one₀ (vf_le_one h.le (by omega)) h2 h1

lemma defect_nonneg (f : Finset (Fin n) → ℝ) (c : Fin n → ℝ) : 0 ≤ defect d f c := E_nonneg fun X _ => by positivity

/-- `E (f - H_c) c(X) = -D` -/
lemma inner_defect {c : Fin n → ℝ} (hc : ∑ x, c x = 0) {f : Finset (Fin n) → ℝ} (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
    ∑ x, c x * (cen d f x - cen d (half c) x) = -defect d f c := by
  have h1 : ∑ x, c x * (cen d f x - cen d (half c) x) = ∑ x, c x * cen d (fun X => f X - half c X) x :=
    sum_congr rfl fun x _ => by rw [cen_sub]
  rw [h1, inner_cen hc, E_congr fun X _ => sub_half_mul c hf X]
  have := E_mul (d := d) (-1) fun X => |f X - half c X| * |Last.lin c X|
  simp only [neg_one_mul] at this; exact this

/-- **Lemma 51**, first part, with squares: `‖k a - κ₁ c‖² ≤ 6498 γ + 2 ζ`, `ζ = Pr(f ≠ H_c)`. -/
theorem regression (h0 : 0 < d) (h : d < n) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hγ : γ ≤ 1) {f : Finset (Fin n) → ℝ}
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
    ∑ x, (cen d f x - kap n d * c x) ^ 2 ≤ 6498 * γ + 2 * E d fun X => |f X - half c X| := by
  have h1 := cen_half h0 h hc hγ
  have h2 := sum_cen_sq_le (d := d) (by omega) h.le (by omega) fun X => f X - half c X
  have h3 : E d (fun X => (f X - half c X) ^ 2) ≤ E d fun X => |f X - half c X| := E_mono fun X _ => by
    have := half_mem c X
    have h4 : |f X - half c X| ≤ 1 := abs_le.2 ⟨by linarith [(hf X).1], by linarith [(hf X).2]⟩
    rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg _) h4
  have h5 := vf_le_one h.le (by omega : 2 ≤ n)
  have h6 := E_nonneg (d := d) (f := fun X => (f X - half c X) ^ 2) fun X _ => sq_nonneg _
  have h7 : ∑ x, (cen d f x - kap n d * c x) ^ 2 ≤
      2 * ∑ x, cen d (fun X => f X - half c X) x ^ 2 + 2 * ∑ x, (cen d (half c) x - kap n d * c x) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [cen_sub]
    nlinarith [sq_nonneg (cen d f x - cen d (half c) x - (cen d (half c) x - kap n d * c x))]
  nlinarith

/-- `|k - κ₁|² ≤ ‖k a - κ₁ c‖²` -/
lemma knorm_sub_sq {c : Fin n → ℝ} (hc : ∑ x, c x ^ 2 = 1) (f : Finset (Fin n) → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (knorm d f - κ) ^ 2 ≤ ∑ x, (cen d f x - κ * c x) ^ 2 := by
  have h1 := sum_mul_le_norm univ (fun x => cen d f x) c
  rw [hc, Real.sqrt_one, mul_one] at h1
  have h2 : ∑ x, (cen d f x - κ * c x) ^ 2 = ∑ x, cen d f x ^ 2 - 2 * κ * ∑ x, cen d f x * c x + κ ^ 2 * ∑ x, c x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  have h3 : knorm d f ^ 2 = ∑ x, cen d f x ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rw [h2, hc, ← h3]
  change _ ≤ knorm d f at h1
  nlinarith

/-- `κ₁² ‖a - c‖² ≤ 4 ‖k a - κ₁ c‖²` -/
lemma dir_sub_sq {c : Fin n → ℝ} (hc : ∑ x, c x ^ 2 = 1) (f : Finset (Fin n) → ℝ) (hk : 0 < knorm d f) {κ : ℝ} (hκ : 0 ≤ κ) :
    κ ^ 2 * ∑ x, (dir d f x - c x) ^ 2 ≤ 4 * ∑ x, (cen d f x - κ * c x) ^ 2 := by
  have h1 := knorm_sub_sq (d := d) hc f hκ
  have h3 : knorm d f ^ 2 = ∑ x, cen d f x ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : ∑ x, dir d f x ^ 2 = 1 := by simp only [dir, div_pow, ← sum_div]; rw [← h3, div_self (by positivity)]
  have h5 : κ ^ 2 * ∑ x, (dir d f x - c x) ^ 2 ≤
      2 * ((knorm d f - κ) ^ 2 * ∑ x, dir d f x ^ 2) + 2 * ∑ x, (cen d f x - κ * c x) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← knorm_mul_dir f x]
    nlinarith only [sq_nonneg ((knorm d f - κ) * dir d f x + (knorm d f * dir d f x - κ * c x))]
  rw [h4] at h5; linarith

/-- **Lemma 51**, (17.2), linear part. `η = ‖a - c‖`. -/
lemma linear_part (h0 : 0 < d) (h : d < n) {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hγ : γ ≤ 1) {f : Finset (Fin n) → ℝ}
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
    ∑ x, cen d (fun X => f X - half c X) x ^ 2 ≤ defect d f c ^ 2 + 2 * ∑ x, (dir d f x - c x) ^ 2 + 6498 * γ := by
  set u : Fin n → ℝ := fun x => cen d f x - cen d (half c) x with hu
  set D := defect d f c
  have hcu : ∑ x, c x * u x = -D := inner_defect hc.sum hf
  set u' : Fin n → ℝ := fun x => u x + D * c x with hu'
  have a1 : ∑ x, c x * u' x = 0 := by
    have : ∀ x, c x * u' x = c x * u x + D * c x ^ 2 := fun x => by simp only [hu']; ring
    simp only [this, sum_add_distrib, ← mul_sum, hcu, hc.norm]; ring
  have a2 : ∑ x, u x ^ 2 = D ^ 2 + ∑ x, u' x ^ 2 := by
    have : ∀ x, u x ^ 2 = u' x ^ 2 - 2 * D * (c x * u' x) + D ^ 2 * c x ^ 2 := fun x => by simp only [hu']; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, a1, hc.norm]; ring
  have k0 := knorm_nonneg (d := d) f
  have k1 := knorm_le_one h0 h hf
  set A := √(∑ x, (dir d f x - c x) ^ 2) with hA
  set B := √(∑ x, (cen d (half c) x - kap n d * c x) ^ 2) with hB
  have A2 : A ^ 2 = ∑ x, (dir d f x - c x) ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have B2 : B ^ 2 = ∑ x, (cen d (half c) x - kap n d * c x) ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have a3 : ∑ x, u' x ^ 2 ≤ (A + B) ^ 2 := by
    refine sq_le_of_inner (by positivity) ?_
    set U := √(∑ x, u' x ^ 2)
    have U0 : 0 ≤ U := Real.sqrt_nonneg _
    have b1 := sum_mul_le_norm univ (fun x => dir d f x - c x) u'
    have b2 := sum_mul_le_norm univ (fun x => -(cen d (half c) x - kap n d * c x)) u'
    simp only [neg_sq] at b2
    have b3 : ∑ x, u' x * u' x = knorm d f * ∑ x, (dir d f x - c x) * u' x + ∑ x, -(cen d (half c) x - kap n d * c x) * u' x := by
      have : ∀ x, u' x * u' x = knorm d f * ((dir d f x - c x) * u' x) + -(cen d (half c) x - kap n d * c x) * u' x +
          (knorm d f - kap n d + D) * (c x * u' x) := fun x => by
        have e := knorm_mul_dir (d := d) f x
        have : u' x = knorm d f * dir d f x - cen d (half c) x + D * c x := by rw [e]
        nth_rewrite 1 [this]; ring
      simp only [this, sum_add_distrib, ← mul_sum, a1]; ring
    rw [b3]
    change _ ≤ A * U at b1
    change _ ≤ B * U at b2
    have b4 : knorm d f * ∑ x, (dir d f x - c x) * u' x ≤ A * U :=
      (mul_le_mul_of_nonneg_left b1 k0).trans (mul_le_of_le_one_left (by positivity) k1)
    linarith
  have a4 := cen_half h0 h hc hγ
  have a5 : ∑ x, cen d (fun X => f X - half c X) x ^ 2 = ∑ x, u x ^ 2 := sum_congr rfl fun x _ => by rw [cen_sub]
  rw [a5, a2]
  nlinarith [sq_nonneg (A - B)]

/-- **Lemma 51**, (17.2). `p₀` bounds `d/n` and `1 - d/n` from below. -/
theorem layerSq_sub_half (h0 : 0 < d) (h : d < n) {p₀ : ℝ} (hp0 : 0 < p₀) (hp : p₀ ≤ (d : ℝ) / n) (hp' : (d : ℝ) / n ≤ 1 - p₀)
    {c : Fin n → ℝ} {γ : ℝ} (hc : Dir c γ) (hγ : γ ≤ 1) {f : Finset (Fin n) → ℝ} (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) :
    layerSq d (fun X => f X - half c X) ≤
      6698 / p₀ ^ 2 * (defect d f c ^ 2 + (E d f - 1 / 2) ^ 2 + γ + ∑ x, (dir d f x - c x) ^ 2) := by
  have g0 := (hc.entries hγ).1
  have pq : p₀ ^ 2 ≤ (d : ℝ) / n * (1 - d / n) := by nlinarith
  have vv : p₀ ^ 2 ≤ vf n d := by
    refine pq.trans ?_
    have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hd : (d : ℝ) ≤ n := by exact_mod_cast h.le
    have e : (d : ℝ) / n * (1 - d / n) = (d : ℝ) * (n - d) / (n * n) := by field_simp
    rw [e]; unfold vf
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (by linarith)) (by nlinarith) (by nlinarith)
  have p1 : p₀ ^ 2 ≤ 1 := by nlinarith [show (0 : ℝ) ≤ (d : ℝ) / n by positivity]
  have h1 := E_half h0 h hc
  have h2 : 10 * γ / √((d : ℝ) / n * (1 - d / n)) ≤ 10 * γ / p₀ :=
    div_le_div_of_nonneg_left (by positivity) hp0 (Real.le_sqrt_of_sq_le pq)
  have h3 := abs_le.1 (h1.trans h2)
  have hh := E_nonneg (d := d) (f := half c) fun X _ => (half_mem c X).1
  have hh' := E_le h.le (f := half c) (a := 1) fun X _ => (half_mem c X).2
  have h4 : (E d (half c) - 1 / 2) ^ 2 ≤ 100 * γ / p₀ ^ 2 := by
    calc _ ≤ (10 * γ / p₀) ^ 2 := sq_le_sq' h3.1 h3.2
      _ = 100 * (γ * γ) / p₀ ^ 2 := by ring
      _ ≤ _ := by gcongr; nlinarith
  have h5 := linear_part h0 h hc hγ hf
  set S := ∑ x, (dir d f x - c x) ^ 2
  set D := defect d f c
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h6 : (∑ x, cen d (fun X => f X - half c X) x ^ 2) / vf n d ≤ (D ^ 2 + 2 * S + 6498 * γ) / p₀ ^ 2 :=
    div_le_div₀ (by positivity) h5 (by positivity) vv
  have h7 : (E d (fun X => f X - half c X)) ^ 2 ≤ 2 * (E d f - 1 / 2) ^ 2 + 2 * (E d (half c) - 1 / 2) ^ 2 := by
    rw [E_sub]; nlinarith [sq_nonneg (E d f - 1 / 2 + (E d (half c) - 1 / 2))]
  unfold layerSq
  have h8 : 2 * (E d f - 1 / 2) ^ 2 ≤ 2 * (E d f - 1 / 2) ^ 2 / p₀ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (E d f - 1 / 2)]
  have h9 : 6698 / p₀ ^ 2 * (D ^ 2 + (E d f - 1 / 2) ^ 2 + γ + S) - (2 * (E d f - 1 / 2) ^ 2 / p₀ ^ 2 + 2 * (100 * γ / p₀ ^ 2) +
      (D ^ 2 + 2 * S + 6498 * γ) / p₀ ^ 2) = (6697 * D ^ 2 + 6696 * (E d f - 1 / 2) ^ 2 + 6696 * S) / p₀ ^ 2 := by
    field_simp; ring
  have h10 : 0 ≤ (6697 * D ^ 2 + 6696 * (E d f - 1 / 2) ^ 2 + 6696 * S) / p₀ ^ 2 := by positivity
  linarith

/-- **Lemma 51** for `c = a`: `k = κ₁ - D + O(γ)`. -/
theorem knorm_eq (h0 : 0 < d) (h : d < n) {f : Finset (Fin n) → ℝ} (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) {γ : ℝ} (hc : Dir (dir d f) γ)
    (hγ : γ ≤ 1) : |knorm d f - kap n d + defect d f (dir d f)| ≤ 6 * γ := by
  have h1 := posPart_dir h.le hc hγ
  have h2 := inner_defect (d := d) hc.sum hf
  have h3 : ∑ x, dir d f x * cen d f x = knorm d f := by
    have : ∀ x, dir d f x * cen d f x = knorm d f * dir d f x ^ 2 := fun x => by rw [← knorm_mul_dir f x]; ring
    simp only [this, ← mul_sum, hc.norm, mul_one]
  have h4 : ∑ x, dir d f x * cen d (half (dir d f)) x = E d fun X => max (Last.lin (dir d f) X) 0 := by
    rw [inner_cen hc.sum]; exact E_congr fun X _ => half_mul _ X
  simp only [mul_sub, sum_sub_distrib, h3, h4] at h2
  rwa [show knorm d f - kap n d + defect d f (dir d f) = (E d fun X => max (Last.lin (dir d f) X) 0) - kap n d by linarith]

end Locate
