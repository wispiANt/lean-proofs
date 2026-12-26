module

public import CrossBiased.Flat

@[expose] public section

open Finset
open scoped Classical
namespace CrossBiased
noncomputable section
variable {d n t L : ℕ} {f : Heights d} {X Z : Point d} {a i : Fin d}

def adj (t L : ℕ) (f : Heights d) (X Y : Point d) :=
  Recorded t L f X ∧ Recorded t L f Y ∧ f X = f Y ∧
    (X \ Y).card + (Y \ X).card = 1

def component (t L : ℕ) (f : Heights d) (Z : Point d) : Family d :=
  (univ.filter (Recorded t L f)).filter (Relation.ReflTransGen (adj t L f) Z)

theorem component_count (t L : ℕ) (f : Heights d) :
    components t L f = ((univ.filter (Recorded t L f)).image (component t L f)).card := by
  simp only [components,mem_filter,mem_univ,true_and]
  rfl

theorem component_height (h : X ∈ component t L f Z) :
    Recorded t L f X ∧ f Z = f X := by
  obtain ⟨hv,hr⟩ := mem_filter.mp h
  refine ⟨(mem_filter.mp hv).2,?_⟩
  clear hv h
  induction hr with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.2.2.1

theorem recorded_at (ha : a.val = 0) (h : Recorded t L f X) :
    a ∉ X ∧ f X = f (insert a X) ∧ -(t : ℤ) < f X ∧ f X < L := by
  obtain ⟨b,hb,h⟩ := h
  rwa [show a = b by omega]

theorem propagate (ha : a.val = 0) (h : X ∈ component t L f Z)
    {Y : Point d} (hY : a ∉ Y) (he : f X = f Y) (hf : f Y = f (insert a Y))
    (hne : (X \ Y).card + (Y \ X).card = 1) : Y ∈ component t L f Z := by
  have hx := (component_height h).1
  have hr := (recorded_at ha hx).2.2
  have hy : Recorded t L f Y := ⟨a,ha,hY,hf,he ▸ hr⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,
    (mem_filter.mp h).2.tail ⟨hx,hy,he,hne⟩⟩

def raise (f : Heights d) (a : Fin d) (D : Family d) (X : Point d) : ℤ :=
  if a ∈ X ∧ X.erase a ∈ D then f X + 1 else f X

def lower (f : Heights d) (D : Family d) (X : Point d) : ℤ :=
  if X ∈ D then f X - 1 else f X

def Earlier (f : Heights d) :=
  ∀ X u v, u < v → u ∉ X → v ∈ X → f X ≤ f (insert u (X.erase v))

theorem raise_edges (ha : a.val = 0) (hf : Edges f) (ho : Earlier f)
    (Z : Point d) : Edges (raise f a (component t L f Z)) := by
  intro X i hi
  have h := hf X i hi
  unfold raise
  split <;> split
  · omega
  · rename_i h₁ h₂
    obtain ⟨hx,hd⟩ := h₁
    have hne : i ≠ a := by rintro rfl; contradiction
    have hk := (recorded_at ha (component_height hd).1).2.1
    rw [insert_erase hx] at hk
    by_cases he : f X = f (insert i X)
    · exfalso
      apply h₂
      rw [erase_insert_of_ne hne]
      refine ⟨mem_insert_of_mem hx,?_⟩
      have hi' : i ∉ X.erase a := by simp [hi]
      have hle := (hf _ _ hi').1
      have hu : a ∉ insert i (X.erase a) := by simp [hne.symm]
      have hge := (hf _ _ hu).1
      rw [insert_comm,insert_erase hx] at hge
      apply propagate ha hd hu (by omega)
      · rw [insert_comm,insert_erase hx]; omega
      · simp [sdiff_insert_of_notMem hi',insert_sdiff_of_notMem _ hi']
    omega
  · rename_i h₁ h₂
    obtain ⟨hx,hd⟩ := h₂
    have hk := (recorded_at ha (component_height hd).1).2.1
    rw [insert_erase hx] at hk
    by_cases he : i = a
    · subst i
      rw [erase_insert hi] at hk
      omega
    have hx' := (mem_insert.mp hx).resolve_left (Ne.symm he)
    rw [erase_insert_of_ne he] at hk
    have hle := ho _ a i (by omega) (notMem_erase a (insert i X))
      (mem_erase.mpr ⟨he,mem_insert_self _ _⟩)
    rw [erase_insert_of_ne he,erase_insert (by simp [hi]),insert_erase hx'] at hle
    omega
  · omega

theorem lower_edges (ha : a.val = 0) (hf : Edges f) (ho : Earlier f)
    (Z : Point d) : Edges (lower f (component t L f Z)) := by
  intro X i hi
  have h := hf X i hi
  unfold lower
  split <;> split
  · omega
  · rename_i hd _
    obtain ⟨hx,hk,_⟩ := recorded_at ha (component_height hd).1
    by_cases he : i = a
    · subst i; omega
    have hle := ho (insert i X) a i (by omega) (by simp [Ne.symm he,hx]) (mem_insert_self _ _)
    rw [erase_insert hi] at hle
    omega
  · rename_i h₁ hd
    obtain ⟨hx,hk,_⟩ := recorded_at ha (component_height hd).1
    have haX : a ∉ X := fun h => hx (mem_insert_of_mem h)
    have hne : i ≠ a := by rintro rfl; simp at hx
    by_cases he : f X = f (insert i X)
    · exfalso
      have hle := (hf (insert a X) i (by simp [hne,hi])).1
      rw [insert_comm] at hle
      have := (hf X a haX).1
      apply h₁
      apply propagate ha hd haX he.symm (by omega)
      simp [sdiff_insert_of_notMem hi,insert_sdiff_of_notMem _ hi]
    omega
  · omega
end
end CrossBiased
