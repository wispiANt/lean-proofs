module

public import EvenHulls.Side

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Set
open scoped Pointwise

def grid (m : ℕ) (t z : ℝ) : Set Point :=
  (fun i : ℕ => unit (t + i * (π / m) + z)) '' Iio (2*m)

theorem grid_next {m : ℕ} (hm : 4 ≤ m) (t z : ℝ) :
    grid m (t + π/m) z = grid m t z := by
  let u (i : ℕ) := unit (t + i * (π / m) + z)
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he : u (2*m) = u 0 := by
    simp only [u,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero,
      mul_assoc,mul_div_cancel₀ _ h]
    rw [add_right_comm]
    simp [unit]
  have hn (i : ℕ) : unit (t + π/m + i * (π/m) + z) = u (i+1) := by
    unfold u
    push_cast
    congr 1
    ring
  unfold grid
  simp_rw [hn]
  change (fun i => u (i+1)) '' Iio (2*m) = u '' Iio (2*m)
  ext y
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i < 2*m at hi
    rcases lt_or_eq_of_le (show i+1 ≤ 2*m by omega) with hlt|heq
    · exact ⟨i+1,hlt,rfl⟩
    · exact ⟨0,show 0 < 2*m by omega,by simp [heq,he]⟩
  · rintro ⟨i,hi,rfl⟩
    change i < 2*m at hi
    cases i with
    | zero => exact ⟨2*m-1,show 2*m-1 < 2*m by omega,by
        simpa only [show 2*m-1+1 = 2*m by omega] using he⟩
    | succ i => exact ⟨i,show i < 2*m by omega,rfl⟩

theorem grid_shift {m : ℕ} (hm : 4 ≤ m) (t z : ℝ) (i : ℕ) :
    grid m (t + i * (π / m)) z = grid m t z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,grid_next hm,ih]

theorem grid_normal {m : ℕ} (hm : 4 ≤ m) {t s : ℝ} {i j : ℕ}
    (hn : normal m s j = -normal m t i) (z : ℝ) : grid m t z = grid m s z := by
  rw [← grid_shift hm t z (i+m),← grid_shift hm s z j]
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he : unit (t + ((i+m : ℕ) : ℝ) * (π/m) + alpha m) =
      unit (s + j * (π/m) + alpha m) := by
    rw [Nat.cast_add,add_mul,mul_div_cancel₀ _ h,← add_assoc,add_right_comm,unit_pi]
    exact hn.symm
  have aux {x y : ℝ} (e : unit (x + alpha m) = unit (y + alpha m)) (a : ℝ) :
      unit (x+a+z) = unit (y+a+z) := by
    rw [show x+a+z = x+alpha m+(a+z-alpha m) by ring,
        show y+a+z = y+alpha m+(a+z-alpha m) by ring]
    have ec : cos (x+alpha m) = cos (y+alpha m) := congrArg Prod.fst e
    have es : sin (x+alpha m) = sin (y+alpha m) := congrArg Prod.snd e
    unfold unit
    rw [cos_add (x+alpha m),sin_add (x+alpha m),ec,es,← cos_add,← sin_add]
  unfold grid
  simp_rw [aux he]

theorem cell_grid (m : ℕ) (r : ℝ) (p : Point) (t : ℝ) :
    cell m r p t = convexHull ℝ ((fun v => p + r • v) '' grid m t 0) := by
  simp [grid,image_image,cell,vertex]
  rfl

def adjacent {n : ℕ} (m : ℕ) (r : ℝ) (p : Fin n → Point) (t : Fin n → ℝ)
    (a b : Fin n) : Prop :=
  ∃ i < 2*m, ∃ j < 2*m, side m r (p a) (t a) i = side m r (p b) (t b) j

theorem packing_grid {m n : ℕ} (hm : 4 ≤ m) {r : ℝ} {p : Fin n → Point} {t : Fin n → ℝ}
    (hp : packing m r p t) (a b : Fin n) (z : ℝ) : grid m (t a) z = grid m (t b) z := by
  have h : Relation.ReflTransGen (adjacent m r p t) a b := hp.2.2 a b
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    by_cases e : b = c
    · exact e ▸ ih
    obtain ⟨i,hi,j,hj,hij⟩ := hbc
    exact ih.trans (grid_normal hm (adjacent_centers hm hp.1 hi hj (hp.2.1 b c e) hij).1 z)

theorem packing_normalize {m n : ℕ} (hm : 4 ≤ m) {r : ℝ} {p : Fin n → Point} {t : Fin n → ℝ}
    (hp : packing m r p t) (o : Fin n) :
    (∀ a, cell m r (p a) (t a) = {p a} + cell m r 0 (t o)) ∧
    convexHull ℝ (⋃ a, cell m r (p a) (t a)) =
      convexHull ℝ (range p) + cell m r 0 (t o) ∧
    ∀ a b, a ≠ b → adjacent m r p t a b →
      ∃ u ∈ grid m (t o) (alpha m), p b = p a + (2*r*cos (alpha m)) • u := by
  have h (a : Fin n) : cell m r (p a) (t a) = {p a} + cell m r 0 (t o) := by
    rw [← cell_translate,cell_grid,packing_grid hm hp a o,← cell_grid]
  refine ⟨h,?_,?_⟩
  · simp_rw [h]
    exact hull_translates p (convex_convexHull ℝ _)
  · rintro a b e ⟨i,hi,j,hj,hij⟩
    rw [packing_grid hm hp o a]
    exact ⟨normal m (t a) i,⟨i,hi,rfl⟩,(adjacent_centers hm hp.1 hi hj (hp.2.1 a b e) hij).2⟩

end EvenHulls
