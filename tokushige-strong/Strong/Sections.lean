module

public import Strong.Tails

@[expose] public section

open EF Finset
noncomputable section
namespace Tokushige
variable {n t : ℕ} {p : ℝ}

def Up (A : Family n) := ∀ ⦃X Y⦄, X ∈ A → X ⊆ Y → Y ∈ A

def lift (x : Fin (n+1)) (Y : PointSet n) := Y.map x.succAboveEmb

def proj (x : Fin (n+1)) (X : PointSet (n+1)) : PointSet n :=
  univ.filter fun y => x.succAbove y ∈ X

@[simp] theorem in_proj (x : Fin (n+1)) (X : PointSet (n+1)) (y : Fin n) :
    y ∈ proj x X ↔ x.succAbove y ∈ X := by simp [proj]

@[simp] theorem in_lift (x : Fin (n+1)) (Y : PointSet n) (y : Fin n) :
    x.succAbove y ∈ lift x Y ↔ y ∈ Y := mem_map' x.succAboveEmb

@[simp] theorem out_lift (x : Fin (n+1)) (Y : PointSet n) : x ∉ lift x Y := by
  intro h
  obtain ⟨y,_,e⟩ := mem_map.mp h
  exact Fin.succAbove_ne x y e

@[simp] theorem lift_size (x : Fin (n+1)) (Y : PointSet n) :
    (lift x Y).card = Y.card := card_map _

theorem project (x : Fin (n+1)) (X : PointSet (n+1)) : lift x (proj x X) = X.erase x := by
  ext z
  by_cases e : z = x
  · simp [e]
  obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq e
  simp [Fin.succAbove_ne]

theorem avg_lift (x : Fin (n+1)) (p : ℝ) (f : PointSet (n+1) → ℝ) :
    avg p (lift x univ) f = avg p univ (fun X => f (lift x X)) := by
  have e : (lift x univ).powerset = (univ : PointSet n).powerset.image (lift x) := by
    ext X
    simp only [lift,mem_powerset,subset_map_iff,mem_image]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  unfold avg
  rw [e,sum_image (show Function.Injective (lift x) from map_injective x.succAboveEmb).injOn]
  simp only [lift_size]

theorem bit (x : Fin (n+1)) (p : ℝ) (f : PointSet (n+1) → ℝ) :
    avg p univ f = (1-p)*avg p univ (fun X => f (lift x X)) +
      p*avg p univ (fun X => f (insert x (lift x X))) := by
  have e : insert x (lift x univ) = univ := by
    ext z
    by_cases h : z = x
    · simp [h]
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq h
    simp
  conv_lhs => rw [← e]
  rw [split p (out_lift x _),avg_lift,avg_lift]

def lo (x : Fin (n+1)) (A : Family (n+1)) : Family n :=
  univ.filter fun X => lift x X ∈ A
def hi (x : Fin (n+1)) (A : Family (n+1)) : Family n :=
  univ.filter fun X => insert x (lift x X) ∈ A

@[simp] theorem in_lo (x : Fin (n+1)) (A : Family (n+1)) (X : PointSet n) :
    X ∈ lo x A ↔ lift x X ∈ A := by simp [lo]
@[simp] theorem in_hi (x : Fin (n+1)) (A : Family (n+1)) (X : PointSet n) :
    X ∈ hi x A ↔ insert x (lift x X) ∈ A := by simp [hi]

theorem mix (p : ℝ) (x : Fin (n+1)) (A : Family (n+1)) :
    μ p A = (1-p)*μ p (lo x A) + p*μ p (hi x A) := by
  rw [mass,bit x,mass,mass]
  simp only [avg,ind,in_lo,in_hi]

theorem nested (x : Fin (n+1)) {A : Family (n+1)} (h : Up A) : lo x A ⊆ hi x A :=
  fun _ hx => (in_hi ..).mpr (h ((in_lo ..).mp hx) (subset_insert _ _))

def chooseRows (x : Fin (n+1)) (F : Fin 3 → Family (n+1)) (j i : Fin 3) :=
  if i = j then lo x (F i) else hi x (F i)

theorem up_rows (x : Fin (n+1)) {F : Fin 3 → Family (n+1)} (h : ∀ i, Up (F i))
    (j i : Fin 3) : Up (chooseRows x F j i) := by
  unfold chooseRows
  split
  · intro X Y hx hs
    exact (in_lo ..).mpr (h i ((in_lo ..).mp hx) (map_subset_map.mpr hs))
  intro X Y hx hs
  exact (in_hi ..).mpr (h i ((in_hi ..).mp hx) (insert_subset_insert x (map_subset_map.mpr hs)))

theorem cross_rows (x : Fin (n+1)) {F : Fin 3 → Family (n+1)} (h : Cross t F)
    (j : Fin 3) : Cross t (chooseRows x F j) := by
  intro X hx
  let Y := fun i => if i = j then lift x (X i) else insert x (lift x (X i))
  have hy (i) : Y i ∈ F i := by
    have := hx i
    by_cases e : i = j <;> simpa [Y,chooseRows,e] using this
  apply (h Y hy).trans
  rw [← lift_size x]
  apply card_le_card
  intro z hz
  have mem := (mem_filter.mp hz).2
  have ne : z ≠ x := by
    rintro rfl
    have := mem j
    simp [Y] at this
  obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq ne
  refine (in_lift ..).mpr (mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩)
  have := mem i
  by_cases e : i = j <;> simpa [Y,e,Fin.succAbove_ne] using this

theorem other_rows {F : Fin 3 → Family (n+1)} (h : Cross t F) (x : Fin (n+1))
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {X : PointSet (n+1)} (hx : X ∈ F i) :
    ∀ Y ∈ lo x (F j), ∀ Z ∈ lo x (F k), t ≤ (proj x X ∩ Y ∩ Z).card := by
  intro Y hy Z hz
  let W := fun l => if l = i then X else if l = j then lift x Y else lift x Z
  have hw (l) : W l ∈ F l := by
    have e : l = i ∨ l = j ∨ l = k := by omega
    rcases e with rfl|rfl|rfl
    · simp [W,hx]
    · simpa [W,Ne.symm ij] using (in_lo ..).mp hy
    · simpa [W,Ne.symm ik,Ne.symm jk] using (in_lo ..).mp hz
  apply (h W hw).trans
  rw [← lift_size x]
  apply card_le_card
  intro z hmem
  have m := (mem_filter.mp hmem).2
  have y : z ∈ lift x Y := by simpa [W,Ne.symm ij] using m j
  have z' : z ∈ lift x Z := by simpa [W,Ne.symm ik,Ne.symm jk] using m k
  have u : z ∈ X := by simpa [W] using m i
  obtain ⟨w,hw',rfl⟩ := mem_map.mp y
  exact (in_lift ..).mpr (mem_inter.mpr ⟨mem_inter.mpr ⟨(in_proj ..).mpr u,hw'⟩,
    (in_lift ..).mp z'⟩)
end Tokushige
