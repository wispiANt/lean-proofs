module
public import Loom.Attainment
public import Loom.Projective
public import Loom.Normalize

public section
namespace Loom
variable {V : Type} [DecidableEq V] {r m : ℕ}

/-- Swapping a single index into a fixed subtuple preserves a common
reference family. The classification therefore gives the same plane
for every index, including repeated families. -/
theorem extend_classification [Fintype V] (_hr : 2 ≤ r) (hm : r+2 ≤ m)
    (H : Fin m → Family V) (hs : System r H) (h : ∀ i, Lower (H i) (threshold r))
    (base : ∀ A : Fin (r+2) → Family V, System r A →
      (∀ i, Lower (A i) (threshold r)) → ∃ L, Plane r L ∧ ∀ i, A i = L) :
    ∃ L, Plane r L ∧ ∀ i, H i = L := by
  have sub (f : Fin (r+2) ↪ Fin m) : ∃ L, Plane r L ∧ ∀ i, H (f i) = L :=
    base (fun i => H (f i)) ⟨fun i => hs.1 (f i),
      fun i j hij => hs.2 _ _ (f.injective.ne hij)⟩ (fun i => h (f i))
  let f := Fin.castLEEmb hm
  let a : Fin (r+2) := ⟨0, by omega⟩
  let b : Fin (r+2) := ⟨1, by omega⟩
  have hba : f b ≠ f a := f.injective.ne (by simp [a, b])
  obtain ⟨L, hL, he⟩ := sub f
  refine ⟨L, hL, ?_⟩
  intro i
  by_cases hi : f b = i
  · exact hi ▸ he b
  let g := f.trans (Equiv.swap (f a) i).toEmbedding
  obtain ⟨K, _, hk⟩ := sub g
  have ga : g a = i := Equiv.swap_apply_left (f a) i
  have gb : g b = f b := Equiv.swap_apply_of_ne_of_ne hba hi
  exact (congrArg H ga.symm).trans ((hk a).trans
    ((hk b).symm.trans ((congrArg H gb).trans (he b))))

/-- Attainment turns equality of the supremum into an actual classified
tuple. Conversely a single plane can be repeated any number of times. -/
theorem conjecture_of_classification (hr : 2 ≤ r) (hm : r+2 ≤ m)
    (classify : ∀ (n : ℕ) (H : Fin m → Family (Fin n)), System r H →
      (∀ i, Lower (H i) (threshold r)) → ∃ L, Plane r L ∧ ∀ i, H i = L) :
    sSup (values r m) ≤ threshold r ∧ (sSup (values r m) = threshold r ↔ HasPlane r) := by
  have hm' : 2 ≤ m := by omega
  have upper : sSup (values r m) ≤ threshold r := by
    apply csSup_le (nonempty_values r m)
    rintro b ⟨n, H, hs, h⟩
    obtain ⟨i, y, hy, hc, ht⟩ := bound_of_classification hr (by omega : 0 < m)
      (classify n H hs)
    exact (h i y hy hc).trans ht
  refine ⟨upper, ?_, fun h => le_antisymm upper
    (le_csSup (bdd_values r hm') (h.mem_values hr m))⟩
  intro eq
  have gt : (r : ℝ)-1 < sSup (values r m) := by
    rw [eq, threshold]
    exact lt_add_of_pos_right _ (by positivity)
  have mem := (attainment hr hm' gt).1
  rw [eq] at mem
  obtain ⟨n, H, hs, h⟩ := mem
  obtain ⟨L, hL, _⟩ := classify n H hs h
  exact ⟨n, L, hL⟩

end Loom
