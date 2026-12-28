module

public import Joined.LastTools.SlicePos
public import Joined.Location.ProjectionEnvelope
public import Joined.Window.Defs

@[expose] public section

namespace Location

open Filter Finset LastTools

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem score_perturbation {X : Finset α} (v w : α → ℝ) (t : ℝ) :
    (∑ i ∈ X, (v i + t * w i)) = (∑ i ∈ X, v i) + t * ∑ i ∈ X, w i := by
  rw [sum_add_distrib, mul_sum]

private theorem halfspace_pairing_shift (M : Finset α) (k : ℕ)
    (v w : α → ℝ) (t : ℝ) :
    t * smean M k (fun X => if 0 ≤ ∑ i ∈ X, v i then ∑ i ∈ X, w i else 0) ≤
      smean M k (fun X => max (∑ i ∈ X, (v i + t * w i)) 0) -
        smean M k (fun X => max (∑ i ∈ X, v i) 0) := by
  rw [← smean_mul_left, ← smean_sub]
  apply smean_mono
  intro X _ _
  rw [score_perturbation]
  split_ifs with h
  · rw [max_eq_left h, le_sub_iff_add_le, add_comm]
    exact le_max_left _ _
  · rw [max_eq_right (le_of_not_ge h), sub_zero, mul_zero]
    exact le_max_right _ _

/-- The uniform positive-part errors at the three scores in §19.3,
together with the exact orthogonal variance increment, suffice to bound
the squared directional pairing. -/
theorem halfspace_slice_projection_bound (M : Finset α) (k : ℕ)
    (v w : α → ℝ) (t E : ℝ) (ht : 0 < t)
    (hvw : ∑ i ∈ M, v i * w i = 0)
    (hv2 : vfac M k * ∑ i ∈ M, v i^2 = 1)
    (hw2 : vfac M k * ∑ i ∈ M, w i^2 ≤ 1)
    (hErr : ∀ u ∈ ({0, t, -t} : Finset ℝ),
      |smean M k (fun X => max (∑ i ∈ X, (v i + u * w i)) 0) -
        √(vfac M k * ∑ i ∈ M, (v i + u * w i)^2) * phi 0| ≤ E) :
    (smean M k (fun X => if 0 ≤ ∑ i ∈ X, v i then ∑ i ∈ X, w i else 0))^2 ≤
      ((t^2 * phi 0 + 2*E)/t)^2 := by
  classical
  let c := smean M k (fun X => if 0 ≤ ∑ i ∈ X, v i then ∑ i ∈ X, w i else 0)
  let m (u : ℝ) := smean M k (fun X => max (∑ i ∈ X, (v i + u * w i)) 0)
  have hφ : 0 ≤ phi 0 := by unfold phi; positivity
  have hvf : 0 ≤ vfac M k := by
    by_contra! h
    nlinarith only [hv2, mul_nonpos_of_nonpos_of_nonneg h.le
      (show 0 ≤ ∑ i ∈ M, v i^2 from sum_nonneg fun _ _ => sq_nonneg _)]
  have hσ (u : ℝ) : vfac M k * ∑ i ∈ M, (v i + u * w i)^2 =
      1 + u^2 * (vfac M k * ∑ i ∈ M, w i^2) := by
    calc
      _ = vfac M k * ((∑ i ∈ M, v i^2) +
          (2*u) * (∑ i ∈ M, v i * w i) + u^2 * ∑ i ∈ M, w i^2) := by
        congr 1
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hvw, mul_zero, add_zero, mul_add, hv2]; ring
  have hErr₀ := hErr 0 (by simp)
  change |m 0 - _| ≤ E at hErr₀
  rw [hσ, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, Real.sqrt_one, one_mul] at hErr₀
  have hshift (u : ℝ) (hu : u ∈ ({0, t, -t} : Finset ℝ)) :
      u*c ≤ u^2 * phi 0 + 2*E := by
    have hErru := hErr u hu
    change |m u - _| ≤ E at hErru
    have hq₀ : 0 ≤ vfac M k * ∑ i ∈ M, w i^2 :=
      mul_nonneg hvf (sum_nonneg fun _ _ => sq_nonneg _)
    have hroot := sqrt_increment_le 1 (u^2 * (vfac M k * ∑ i ∈ M, w i^2))
      zero_lt_one (by positivity)
    rw [one_pow, div_one, ← hσ] at hroot
    have hnorm := mul_le_mul_of_nonneg_right
      (hroot.trans (mul_le_of_le_one_right (sq_nonneg u) hw2)) hφ
    have hdir := halfspace_pairing_shift M k v w u
    have hEq : m 0 = smean M k (fun X => max (∑ i ∈ X, v i) 0) := by simp [m]
    rw [← hEq] at hdir
    change u*c ≤ m u - m 0 at hdir
    linarith only [hdir, hnorm, (abs_le.mp hErr₀).1, (abs_le.mp hErru).2]
  have hup := hshift t (by simp)
  have hdn := hshift (-t) (by simp)
  rw [neg_sq] at hdn
  have habs : |c| ≤ (t^2*phi 0+2*E)/t := abs_le.mpr ⟨by
    rw [← neg_div, div_le_iff₀ ht]
    linarith only [hdn], by
    rw [le_div_iff₀ ht]
    linarith only [hup]⟩
  rw [← sq_abs c]
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg c).trans habs)).2 habs


/-- Uniform errors negligible on the scale of the square of the perturbation
give the uniform little-o conclusion of the envelope argument. -/
theorem halfspace_slice_projection_littleO_indexed {A : ℕ → Type*} [∀ i, DecidableEq (A i)]
    (M : (i : ℕ) → Finset (A i)) (k : ℕ → ℕ) (v : (i : ℕ) → A i → ℝ) (b : ℕ → ℝ)
    (eligible : (i : ℕ) → (A i → ℝ) → Prop)
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (hv : ∀ᶠ i in atTop, vfac (M i) (k i) * ∑ x ∈ M i, v i x ^ 2 = 1)
    (hErr : ∀ γ ε : ℝ, 0 < γ → 0 < ε → ∀ᶠ i in atTop, ∀ w : A i → ℝ,
      eligible i w → (∑ x ∈ M i, v i x * w x) = 0 →
      vfac (M i) (k i) * ∑ x ∈ M i, w x ^ 2 ≤ 1 →
      ∀ u ∈ ({0, γ*√(b i), -(γ*√(b i))} : Finset ℝ),
      |smean (M i) (k i) (fun X => max (∑ x ∈ X, (v i x + u * w x)) 0) -
        √(vfac (M i) (k i) * ∑ x ∈ M i, (v i x + u * w x)^2) * phi 0| ≤ ε*b i) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ w : A i → ℝ,
      eligible i w → (∑ x ∈ M i, v i x * w x) = 0 →
      vfac (M i) (k i) * ∑ x ∈ M i, w x ^ 2 ≤ 1 →
      (smean (M i) (k i) (fun X => if 0 ≤ ∑ x ∈ X, v i x then ∑ x ∈ X, w x else 0))^2 ≤
        e*b i := by
  classical
  intro e he
  have hφ := phi_pos 0
  let a := √e
  let γ := a / (2*(1+phi 0))
  have ha : 0 < a := Real.sqrt_pos.mpr he
  have hγ : 0 < γ := by dsimp [γ]; positivity
  filter_upwards [hb, hv, hErr γ (γ*a/4) hγ (by positivity)]
    with i hbi hvi hEi w hgood hw hw2
  let t := γ*√(b i)
  have hroot : 0 < √(b i) := Real.sqrt_pos.2 hbi
  have ht : 0 < t := mul_pos hγ hroot
  refine (halfspace_slice_projection_bound (M i) (k i) (v i) w t (γ*a/4*b i)
    ht hw hvi hw2 (hEi w hgood hw hw2)).trans ?_
  have hγφ : γ*phi 0 ≤ a/2 := by
    unfold γ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*(1+phi 0))]
    nlinarith only [ha]
  have htSq : t^2 = γ^2 * b i := by dsimp [t]; rw [mul_pow, Real.sq_sqrt hbi.le]
  have ht' : (t^2*phi 0+2*(γ*a/4*b i))/t = (γ*phi 0+a/2)*√(b i) := by
    apply (div_eq_iff ht.ne').2
    rw [htSq]
    dsimp only [t]
    rw [show (γ*phi 0+a/2)*√(b i)*(γ*√(b i)) =
      (γ*phi 0+a/2)*γ*(√(b i))^2 by ring, Real.sq_sqrt hbi.le]
    ring
  rw [ht', ← Real.sq_sqrt he.le, mul_pow, Real.sq_sqrt hbi.le]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (by positivity) ha.le).2
    (by linarith only [hγφ])) hbi.le

theorem halfspace_slice_projection_littleO
    (M : ℕ → Finset α) (k : ℕ → ℕ) (v : ℕ → α → ℝ) (b : ℕ → ℝ)
    (eligible : ℕ → (α → ℝ) → Prop)
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (hv : ∀ᶠ i in atTop, vfac (M i) (k i) * ∑ x ∈ M i, v i x ^ 2 = 1)
    (hErr : ∀ γ ε : ℝ, 0 < γ → 0 < ε → ∀ᶠ i in atTop, ∀ w : α → ℝ,
      eligible i w → (∑ x ∈ M i, v i x * w x) = 0 →
      vfac (M i) (k i) * ∑ x ∈ M i, w x ^ 2 ≤ 1 →
      ∀ u ∈ ({0, γ*√(b i), -(γ*√(b i))} : Finset ℝ),
      |smean (M i) (k i) (fun X => max (∑ x ∈ X, (v i x + u * w x)) 0) -
        √(vfac (M i) (k i) * ∑ x ∈ M i, (v i x + u * w x)^2) * phi 0| ≤ ε*b i) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ w : α → ℝ,
      eligible i w → (∑ x ∈ M i, v i x * w x) = 0 →
      vfac (M i) (k i) * ∑ x ∈ M i, w x ^ 2 ≤ 1 →
      (smean (M i) (k i) (fun X => if 0 ≤ ∑ x ∈ X, v i x then ∑ x ∈ X, w x else 0))^2 ≤
        e*b i :=
  halfspace_slice_projection_littleO_indexed (A := fun _ => α) M k v b eligible hb hv hErr


end Location
