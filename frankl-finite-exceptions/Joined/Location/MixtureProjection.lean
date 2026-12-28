module

public import Joined.Location.CellProjection
public import Joined.Location.EndMixBounds

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

/-- A regression parallel to the reference score vanishes on every
centered linear statistic orthogonal to it. -/
theorem parallel_regression_pairing_zero (M : Finset α) (k : ℕ) (hk₀ : 0 < k)
    (hk : k < M.card) (f : Finset α → ℝ) (v w : α → ℝ) (p : ℝ)
    (hPar : ∀ x ∈ M, regressionCoeff M k f x = p*v x)
    (hw : ∑ x ∈ M, w x = 0) (hvw : ∑ x ∈ M, v x*w x = 0) :
    smean M k (fun X => f X*∑ x ∈ X, w x) = 0 := by
  have h := regression_pairing M k hk₀ hk f w
  dsimp only at h
  rw [hw,mul_zero,mul_zero,sub_zero,
    show (∑ x ∈ M, regressionCoeff M k f x*w x) = p*(∑ x ∈ M, v x*w x) by
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by rw [hPar x hx,mul_assoc],
    hvw,mul_zero,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'

/-- After clipping the reference direction, its former parallel
regression has squared orthogonal pairing at most a constant times the
squared coefficient displacement. -/
theorem parallel_regression_clip_error (M : Finset α) (k : ℕ) (hk₀ : 0 < k)
    (hk : k < M.card) (hdense : 2*k ≤ M.card) (f : Finset α → ℝ)
    (u v w : α → ℝ) (a E : ℝ) (hPar : ∀ x ∈ M, regressionCoeff M k f x = a*u x)
    (hw : ∑ x ∈ M, w x = 0) (hvw : ∑ x ∈ M, v x*w x = 0)
    (hw₂ : vfac M k * ∑ x ∈ M, w x^2 ≤ 1)
    (hE : ((k:ℝ)/M.card)*∑ x ∈ M, (u x-v x)^2 ≤ E) :
    (smean M k (fun X => f X*∑ x ∈ X, w x))^2 ≤ 2*a^2*E := by
  let p := (k:ℝ)/M.card
  let C := √(2*Real.pi)
  let L := smean M k (fun X => f X*∑ x ∈ X, w x)
  let I := ∑ x ∈ M, (u x-v x)*w x
  let A := ∑ x ∈ M, (u x-v x)^2
  let B := ∑ x ∈ M, w x^2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hN : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  have hp' : p ≤ 1/2 := by
    apply (div_le_iff₀ hN).mpr
    have h : (2:ℝ)*(k:ℝ) ≤ M.card := by exact_mod_cast hdense
    linarith only [h]
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hVar := mul_le_mul_of_nonneg_right (vfac_ge hk₀ hk) hB
  change p*(1-p)*B ≤ _ at hVar
  change _ * B ≤ 1 at hw₂
  have hB' : p*B ≤ 2 := by
    nlinarith only [hVar,hw₂,mul_nonneg (show 0 ≤ 1/2-p by linarith) (mul_nonneg hp hB)]
  have hI : I^2 ≤ A*B := sum_mul_sq_le_sq_mul_sq M (fun x => u x-v x) w
  have h : C*L = p*a*I := by
    have h := regression_pairing M k hk₀ hk f w
    dsimp only at h
    rw [hw,mul_zero,mul_zero,sub_zero] at h
    change C*L = _ at h
    rw [h]
    unfold I
    rw [mul_assoc]
    congr 1
    simp only [sub_mul,sum_sub_distrib,hvw,sub_zero,mul_sum]
    exact sum_congr rfl fun x hx => by rw [hPar x hx,mul_assoc]
  have hC : 1 ≤ C^2 := by
    dsimp [C]
    rw [Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_three]
  have hE' : p*A ≤ E := hE
  have hh : (p*A)*(p*B) ≤ 2*E := by
    have he : 0 ≤ E := (mul_nonneg hp hA).trans hE'
    nlinarith only [mul_le_mul hE' hB' (mul_nonneg hp hB) he]
  calc
    L^2 ≤ (C*L)^2 := by rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) hC
    _ = a^2*(p^2*I^2) := by rw [h]; ring
    _ ≤ a^2*((p*A)*(p*B)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_left hI (sq_nonneg p)]
    _ ≤ 2*a^2*E := by nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

/-- Section 19.9(1), expressed in the exact slice variance norm. The
threshold projection is tested only after reducing to a cell-constant
regression direction. -/
theorem cell_mixture_projection_bound {ι : Type*} [DecidableEq ι] (M : Finset α)
    (k : ℕ) (hk₀ : 0 < k) (hk : k < M.card) (hdense : 2*k ≤ M.card)
    (cell : α → ι) (v : α → ℝ) (hv : ∑ x ∈ M, v x = 0) (hv₂ : 0 < ∑ x ∈ M, v x^2)
    (f g : Finset α → ℝ) (m E F : ℝ) (hm : 0 < m) (hE : 0 ≤ E)
    (hcell : ∀ x ∈ M, m ≤ vfac M k * ((M.filter fun y => cell y = cell x).card : ℝ))
    (hvC : ∀ x ∈ M, ∀ y ∈ M, cell x = cell y → v x = v y)
    (hInv : ∀ x ∈ M, ∀ y ∈ M, cell x = cell y → ∀ X,
      g (X.map (Equiv.swap x y).toEmbedding) = g X)
    (hDiff : ∀ X, 0 ≤ g X-f X ∧ g X-f X ≤ 1)
    (hLin : ∀ w : α → ℝ, (∑ x ∈ M, w x) = 0 → (∑ x ∈ M, v x*w x) = 0 →
      vfac M k * ∑ x ∈ M, w x^2 ≤ 1 →
      (smean M k (fun X => f X*∑ x ∈ X, w x))^2 ≤ F)
    (hProj : ∀ w : α → ℝ, (∑ x ∈ M, w x) = 0 → (∑ x ∈ M, v x*w x) = 0 →
      vfac M k * ∑ x ∈ M, w x^2 ≤ 1 →
      (smean M k (fun X => if 0 ≤ ∑ x ∈ X, v x then ∑ x ∈ X, w x else 0))^2 ≤ E) :
    ∀ w : α → ℝ, (∑ x ∈ M, w x) = 0 → (∑ x ∈ M, v x*w x) = 0 →
      vfac M k * ∑ x ∈ M, w x^2 ≤ 1 →
      (smean M k (fun X => (g X-(if 0 ≤ ∑ x ∈ X, v x then 1 else 0))*∑ x ∈ X, w x))^2 ≤
        2*F + 4*E + 4*(smean M k (fun X => g X-f X))^(3/2 : ℝ) *
          (momC 4*(4+2/m))^(1/2 : ℝ) := by
  intro w hw hwv hw₂
  let H (X : Finset α) := if 0 ≤ ∑ x ∈ X, v x then (1:ℝ) else 0
  let U := fun X => g X-H X
  let R := orthogonalRegression M k U v
  let σ := √(vfac M k * ∑ x ∈ M, R x^2)
  let e (x : α) := R x/σ
  have hred := projection_direction_reduction M k hk₀ hk U v w hv hv₂ hw hwv hw₂
  change (∑ x ∈ M, e x) = 0 ∧ (∑ x ∈ M, v x*e x) = 0 ∧
    vfac M k * ∑ x ∈ M, e x^2 ≤ 1 ∧ _ at hred
  have hC (x : α) (hx : x ∈ M) (y : α) (hy : y ∈ M) (hxy : cell x = cell y) :
      e x = e y := by
    let π := Equiv.swap x y
    have hv' (z : α) : v (π z) = v z := by
      have he := hvC x hx y hy hxy
      simp only [π,Equiv.swap_apply_def]
      split_ifs with hx' hy'
      · rwa [hx',eq_comm]
      · rwa [hy']
      · rfl
    have hU (X : Finset α) : U (X.map π.toEmbedding) = U X := by
      change g (X.map π.toEmbedding)-H (X.map π.toEmbedding) = _
      have hH : H (X.map π.toEmbedding) = H X :=
        threshold_preserves_swap v (hvC x hx y hy hxy) X
      rw [hInv x hx y hy hxy, hH]
    have h := orthogonal_regression_cell_constant M k U v π
      (swap_preserves_population M hx hy) hU hv' x
    change R (π x) = R x at h
    rw [show π x = y from Equiv.swap_apply_left x y] at h
    simp [e,h]
  have hB := cell_score_bound M k hk₀ hk cell e m hm hcell hC hred.2.2.1
  have hf := hLin e hred.1 hred.2.1 hred.2.2.1
  have hH := hProj e hred.1 hred.2.1 hred.2.2.1
  have hHM : smean M k (fun X => H X*∑ x ∈ X, e x) =
    smean M k (fun X => if 0 ≤ ∑ x ∈ X, v x then ∑ x ∈ X, e x else 0) := by
    apply smean_congr
    intro X _ _
    unfold H
    split_ifs <;> simp
  have hh := mixture_orthogonal_pair_sq M k (fun _ => 0) (fun X => g X-f X) H e E hE
    (by simpa using hDiff) (by simp [smean]) (by rwa [hHM])
  simp only [sub_zero] at hh
  let a := smean M k (fun X => f X*∑ x ∈ X, e x)
  let b := smean M k (fun X => (g X-f X-H X)*∑ x ∈ X, e x)
  have hab : smean M k (fun X => U X*(∑ x ∈ X, e x)) = a+b := by
    rw [← smean_add]
    apply smean_congr
    intro X _ _
    dsimp [U]
    ring
  have hab₂ : (smean M k (fun X => U X*(∑ x ∈ X, e x)))^2 ≤
      2*F + 4*E + 4*(smean M k (fun X => g X-f X))^(3/2 : ℝ) *
        (smean M k (fun X => (∑ x ∈ X, e x)^4))^(1/2 : ℝ) := by
    rw [hab]
    change a^2 ≤ F at hf
    change b^2 ≤ _ at hh
    nlinarith only [hh,hf,sq_nonneg (a-b)]
  have hFourth := slice_unit_fourth_bound M k hk₀ hk e hred.1 hred.2.2.1 (√(1/m))
    (Real.sqrt_nonneg _) hB hdense
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1/m), mul_one_div] at hFourth
  refine hred.2.2.2.trans (hab₂.trans ?_)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Real.rpow_nonneg
    (smean_nonneg fun X _ _ => (hDiff X).1) _))
  exact Real.rpow_le_rpow (smean_nonneg fun _ _ _ => by positivity) hFourth (by norm_num)

end Location
