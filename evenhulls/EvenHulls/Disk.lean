module

public import EvenHulls.Normalize
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Set

theorem alpha_trig {m : ℕ} (hm : 4 ≤ m) :
    0 < sin (alpha m) ∧ 0 < cos (alpha m) := by
  obtain ⟨h,k⟩ := alpha_bounds hm
  exact ⟨sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],k⟩⟩

theorem supporting_vertex {m : ℕ} (hm : 4 ≤ m) (t : ℝ) (f : StrongDual ℝ Point) :
    ∃ x : ℝ, unit x ∈ grid m t 0 ∧
      (cos (alpha m) * f (turn (unit x)))^2 ≤ (sin (alpha m) * f (unit x))^2 ∧
      0 ≤ f (unit x) := by
  have hc : IsCompact (grid m t 0) := ((finite_Iio (2*m)).image _).isCompact
  have hn : (grid m t 0).Nonempty := ⟨_,0,show 0 < 2*m by omega,rfl⟩
  obtain ⟨v,hv,hf⟩ := hc.exists_isMaxOn hn f.continuous.continuousOn
  obtain ⟨i,hi,rfl⟩ := hv
  let x := t + i * (π/m)
  have hx : grid m x 0 = grid m t 0 := grid_shift hm t 0 i
  have hu : unit x ∈ grid m t 0 := by
    rw [← hx]
    exact ⟨0,show 0 < 2*m by omega,by simp⟩
  simp only [add_zero] at hf
  have ha : π / m = 2 * alpha m := by unfold alpha; ring
  have hp : unit (x + 2*alpha m) ∈ grid m t 0 := by
    rw [← hx,← ha,← grid_next hm x 0]
    exact ⟨0,show 0 < 2*m by omega,by simp⟩
  have hq : unit (x - 2*alpha m) ∈ grid m t 0 := by
    rw [← hx,← ha]
    have he := grid_next hm (x-π/m) 0
    rw [sub_add_cancel] at he
    rw [he]
    exact ⟨0,show 0 < 2*m by omega,by simp⟩
  have hu₁ := hf hp
  have hu₂ := hf hq
  change f _ ≤ f (unit x) at hu₁ hu₂
  have ep : unit (x+2*alpha m) = cos (2*alpha m) • unit x +
      sin (2*alpha m) • turn (unit x) := by
    ext <;> simp [unit,turn,sin_add,cos_add] <;> ring
  have eq : unit (x-2*alpha m) = cos (2*alpha m) • unit x -
      sin (2*alpha m) • turn (unit x) := by
    ext <;> simp [unit,turn,sin_sub,cos_sub] <;> ring
  have hc2 : cos (2*alpha m) = 1 - 2*sin (alpha m)^2 := by rw [cos_two_mul]; linarith [sin_sq_add_cos_sq (alpha m)]
  rw [ep,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hc2,sin_two_mul] at hu₁
  rw [eq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hc2,sin_two_mul] at hu₂
  have hs := (alpha_trig hm).1
  have h₁ : cos (alpha m) * f (turn (unit x)) ≤ sin (alpha m) * f (unit x) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hu₁]
  have h₂ : -(sin (alpha m) * f (unit x)) ≤ cos (alpha m) * f (turn (unit x)) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hu₂]
  refine ⟨x,hu,?_,?_⟩
  · exact sq_le_sq.mpr ((abs_le.mpr ⟨h₂,h₁⟩).trans (le_abs_self _))
  · apply nonneg_of_mul_nonneg_right _ hs
    linarith only [h₁,h₂]

theorem dual_sq (f : StrongDual ℝ Point) (x : ℝ) (y : Point) :
    (f y)^2 ≤ dot y y * ((f (unit x))^2 + (f (turn (unit x)))^2) := by
  let a := f (1,0)
  let b := f (0,1)
  have h (w : Point) : f w = w.1*a + w.2*b := by
    conv_lhs => rw [show w = w.1 • ((1,0) : Point) + w.2 • ((0,1) : Point) by ext <;> simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have he : (f (unit x))^2 + (f (turn (unit x)))^2 = a^2+b^2 := by
    rw [h,h (turn _)]
    simp only [unit,turn]
    calc
      _ = (sin x ^ 2 + cos x ^ 2) * (a^2+b^2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq,one_mul]
  rw [he,h]
  unfold dot
  nlinarith only [sq_nonneg (y.1*b-y.2*a)]

theorem disk_subset_cell {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r)
    (p : Point) (t : ℝ) {y : Point}
    (hy : dot (y-p) (y-p) ≤ (r*cos (alpha m))^2) : y ∈ cell m r p t := by
  have hk : IsCompact (cell m r p t) :=
    ((finite_Iio (2*m)).image _).isCompact_convexHull ℝ
  by_contra hn
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point
    (show Convex ℝ (cell m r p t) from convex_convexHull ℝ _) hk.isClosed hn
  obtain ⟨x,hx,hw,hv⟩ := supporting_vertex hm t f
  have hmem : p + r • unit x ∈ cell m r p t := by
    rw [cell_grid]
    exact subset_convexHull ℝ _ ⟨_,hx,rfl⟩
  have hlt := (hf _ hmem).trans hu
  rw [map_add,map_smul,smul_eq_mul] at hlt
  have hgt : r*f (unit x) < f (y-p) := by rw [map_sub]; linarith
  have hb : (cos (alpha m))^2 * ((f (unit x))^2 + (f (turn (unit x)))^2) ≤ (f (unit x))^2 := by
    have he := congrArg (fun z : ℝ => z * f (unit x)^2) (sin_sq_add_cos_sq (alpha m))
    linarith only [he,hw]
  apply (pow_lt_pow_left₀ hgt (by positivity) (show (2:ℕ) ≠ 0 by decide)).not_ge
  refine (dual_sq f x _).trans ((mul_le_mul_of_nonneg_right hy (by positivity)).trans ?_)
  rw [mul_pow,mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem open_disk_subset {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 0 < r)
    (p : Point) (t : ℝ) {y : Point}
    (hy : dot (y-p) (y-p) < (r*cos (alpha m))^2) : y ∈ interior (cell m r p t) := by
  have ho : IsOpen {x | dot (x-p) (x-p) < (r*cos (alpha m))^2} :=
    isOpen_lt (by unfold dot; fun_prop) continuous_const
  exact interior_maximal (fun _ hx => disk_subset_cell hm hr p t (le_of_lt hx)) ho hy

theorem packing_distances {m n : ℕ} (hm : 4 ≤ m) {r : ℝ} {p : Fin n → Point} {t : Fin n → ℝ}
    (hp : packing m r p t) :
    (∀ a b, a ≠ b → (2*r*cos (alpha m))^2 ≤ dot (p a - p b) (p a - p b)) ∧
    (∀ a b, adjacent m r p t a b →
      dot (p a - p b) (p a - p b) ≤ (2*r*cos (alpha m))^2) := by
  constructor
  · intro a b h
    by_contra! hl
    let y := (1/2 : ℝ) • (p a + p b)
    refine disjoint_left.mp (hp.2.1 a b h) (show y ∈ interior (cell m r (p a) (t a)) from ?_) ?_
    · apply open_disk_subset hm hp.1
      simp [y,dot] at hl ⊢
      linarith
    · apply open_disk_subset hm hp.1
      simp [y,dot] at hl ⊢
      linarith
  · intro a b hab
    by_cases h : a = b
    · simp [h,dot,sq_nonneg]
    obtain ⟨_,⟨i,_,rfl⟩,he⟩ := (packing_normalize hm hp a).2.2 a b h hab
    rw [he]
    let x := t a + i * (π / m) + alpha m
    have he' := congrArg (fun z : ℝ => (2*r*cos (alpha m))^2 * z) (sin_sq_add_cos_sq x)
    simp [dot,unit]
    unfold x at he'
    linarith only [he']

end EvenHulls
