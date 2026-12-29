module

public import Myers.TriangleScalar

@[expose] public section

open Finset
namespace Myers.Three.Tri

variable {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
variable (Y : Finset (Fin n))
def edges (f : Fin n → Fin n → ℤ) :=
  ∑ x ∈ Y, ∑ y ∈ Y, if r x y then f x y else 0

def gain (a d : Fin n → ℤ) :=
  (∑ x ∈ Y, a x * d x) + edges r Y (fun x y => 1 - (a x-1)*(d y-1))

theorem reverse (a d : Fin n → ℤ) : gain r Y a d = gain (fl r) Y d a := by
  unfold gain edges fl
  rw [sum_comm (f := fun x y => if r x y then (1 - (a x-1)*(d y-1)) else (0:ℤ))]
  simp only [mul_comm]

def coeff (d : Fin n → ℤ) (x : Fin n) :=
  d x - ∑ y ∈ Y, if r x y then d y-1 else 0

theorem affine (a d : Fin n → ℤ) :
    gain r Y a d =
      (∑ x ∈ Y, ((a x-1)*coeff r Y d x + d x)) + edges r Y (fun _ _ => 1) := by
  unfold gain edges coeff
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sub, mul_sum]
  have e : (∑ y ∈ Y, if r x y then (1 - (a x-1)*(d y-1)) else (0:ℤ)) =
      (∑ y ∈ Y, if r x y then (1:ℤ) else 0) -
      (∑ y ∈ Y, (a x-1)*(if r x y then d y-1 else 0)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by split <;> simp
  rw [e]
  ring

theorem maximize (a d : Fin n → ℤ) (h : ℤ)
    (ha : ∀ x ∈ Y, 1 ≤ a x ∧ a x ≤ h) :
    ∃ b : Fin n → ℤ, (∀ x, b x = 1 ∨ b x = h) ∧ gain r Y a d ≤ gain r Y b d := by
  let b x := if 0 ≤ coeff r Y d x then h else 1
  refine ⟨b, fun x => by unfold b; split <;> simp, ?_⟩
  rw [affine, affine]
  refine add_le_add_left (sum_le_sum fun x hx => ?_) _
  refine add_le_add_left ?_ _
  unfold b
  split
  · exact mul_le_mul_of_nonneg_right (by have := ha x hx; omega) (by assumption)
  · exact mul_le_mul_of_nonpos_right (by have := ha x hx; omega) (by omega)

theorem endpoints (a d : Fin n → ℤ) (h k : ℤ)
    (ha : ∀ x ∈ Y, 1 ≤ a x ∧ a x ≤ h) (hd : ∀ x ∈ Y, 1 ≤ d x ∧ d x ≤ k) :
    ∃ b e : Fin n → ℤ, (∀ x, b x = 1 ∨ b x = h) ∧ (∀ x, e x = 1 ∨ e x = k) ∧
      gain r Y a d ≤ gain r Y b e := by
  obtain ⟨b,hb,le⟩ := maximize r Y a d h ha
  obtain ⟨e,he,le'⟩ := maximize (fl r) Y d b k hd
  rw [← reverse r Y b d, ← reverse r Y b e] at le'
  exact ⟨b,e,hb,he,le.trans le'⟩

def pairs (Y : Finset (Fin n)) := edges r Y (fun _ _ => 1)

theorem pair_count (W : Finset (Fin n)) :
    pairs r W = ∑ y ∈ W, (deg r W y : ℤ) := by
  unfold pairs edges deg
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem pair_restrict (C : Finset (Fin n)) (hs : C ⊆ Y) :
    edges r Y (fun x y => if x ∈ C ∧ y ∈ C then 1 else 0) = pairs r C := by
  unfold pairs edges
  rw [← sum_subset hs]
  · refine sum_congr rfl fun x hx => ?_
    rw [← sum_subset hs]
    · exact sum_congr rfl fun y hy => by simp [hx,hy]
    · intro y _ hy
      simp [hy]
  · intro x _ hx
    simp [hx]

end Myers.Three.Tri
