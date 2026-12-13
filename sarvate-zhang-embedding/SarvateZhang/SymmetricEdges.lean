module

public import SarvateZhang.MixedLocal
public import SarvateZhang.Leave

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- A canonical orientation for counting unordered pairs once. -/
def StrictEdge (s : ℕ) := {e : Fin s × Fin s // e.1 < e.2}

noncomputable instance (s : ℕ) : Fintype (StrictEdge s) :=
  inferInstanceAs (Fintype {e : Fin s × Fin s // e.1 < e.2})

/-- Each edge contributes twice to the ordered sum of a symmetric
multiplicity function. -/
theorem twice_strictEdge_sum {s : ℕ} (G : Fin s → Fin s → ℕ)
    (hsym : ∀ x y, G x y = G y x) :
    2 * (∑ e : StrictEdge s, G e.val.1 e.val.2) =
      ∑ x : Fin s, ∑ y : Fin s, (if x = y then 0 else G x y) := by
  classical
  let f (e : Fin s × Fin s) := if e.1 < e.2 then G e.1 e.2 else 0
  have hf : (∑ e : Fin s × Fin s, f e) = ∑ e : StrictEdge s, G e.val.1 e.val.2 := by
    change (∑ e : Fin s × Fin s, if e.1 < e.2 then G e.1 e.2 else 0) = _
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun e he => (⟨e, (Finset.mem_filter.mp he).2⟩ : StrictEdge s))
      (fun e _ => e.val) ?_ ?_ ?_ ?_ ?_
    · intro e _
      exact Finset.mem_univ _
    · intro e _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩
    · simp
    · intro e _
      exact Subtype.ext rfl
    · simp
  have hswap : (∑ e : Fin s × Fin s, f (e.2, e.1)) = ∑ e : Fin s × Fin s, f e :=
    Equiv.sum_comp (Equiv.prodComm (Fin s) (Fin s)) f
  rw [← hf, two_mul]
  calc
    _ = (∑ e, f e) + (∑ e : Fin s × Fin s, f (e.2, e.1)) :=
      congrArg (fun z => (∑ e, f e) + z) hswap.symm
    _ = ∑ e : Fin s × Fin s, (if e.1 = e.2 then 0 else G e.1 e.2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      rintro ⟨x, y⟩ _
      rcases lt_trichotomy x y with h | rfl | h
      · simp [f, h, not_lt_of_ge h.le, ne_of_lt h]
      · simp [f]
      · simp [f, h, not_lt_of_ge h.le, (ne_of_lt h).symm, hsym y x]
    _ = _ := Fintype.sum_prod_type _

/-- Reindex the copies of the residual edges by the allocation indices.
Each unordered edge receives its prescribed multiplicity. -/
theorem exists_doubledEdge_indexing {s m : ℕ} (G : Fin s → Fin s → ℕ)
    (hsym : ∀ x y, G x y = G y x)
    (hcard : ∑ x : Fin s, ∑ y : Fin s, (if x = y then 0 else G x y) = 2 * m) :
    ∃ e : Fin m → StrictEdge s, ∀ {x y : Fin s}, x ≠ y →
      (∑ i, doubleEdgeQuota (e i).val.1 (e i).val.2 x y) = 2 * G x y := by
  classical
  let I := Σ a : StrictEdge s, Fin (G a.val.1 a.val.2)
  have hi : Fintype.card I = m := by
    have h := twice_strictEdge_sum G hsym
    rw [hcard] at h
    simp [I, Fintype.card_sigma]
    omega
  let f : Fin m ≃ I := Fintype.equivOfCardEq (by simp [hi])
  refine ⟨fun i => (f i).1, ?_⟩
  intro x y hxy
  have hsum : (∑ i : I, doubleEdgeQuota i.1.val.1 i.1.val.2 x y) =
      ∑ a : StrictEdge s, (G a.val.1 a.val.2) * doubleEdgeQuota a.val.1 a.val.2 x y := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    simp [Finset.sum_const, smul_eq_mul]
  rw [Equiv.sum_comp f (fun i => doubleEdgeQuota i.1.val.1 i.1.val.2 x y), hsum]
  rcases lt_or_gt_of_ne hxy with h | h
  · let z : StrictEdge s := ⟨(x, y), h⟩
    have he (a : StrictEdge s) :
        (x = a.val.1 ∧ y = a.val.2) ∨ (x = a.val.2 ∧ y = a.val.1) ↔ a = z := by
      constructor
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact Subtype.ext (Prod.ext hx.symm hy.symm)
        · have hh := a.property
          rw [← hx, ← hy] at hh
          exact ((not_lt_of_ge h.le) hh).elim
      · rintro rfl
        exact Or.inl ⟨rfl, rfl⟩
    simp only [doubleEdgeQuota, he]
    rw [Finset.sum_eq_single z]
    · rw [ite_eq_left rfl]
      exact Nat.mul_comm _ _
    · intro a _ ha
      simp [ha]
    · simp
  · let z : StrictEdge s := ⟨(y, x), h⟩
    have he (a : StrictEdge s) :
        (x = a.val.1 ∧ y = a.val.2) ∨ (x = a.val.2 ∧ y = a.val.1) ↔ a = z := by
      constructor
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · have hh := a.property
          rw [← hx, ← hy] at hh
          exact ((not_lt_of_ge h.le) hh).elim
        · exact Subtype.ext (Prod.ext hy.symm hx.symm)
      · rintro rfl
        exact Or.inr ⟨rfl, rfl⟩
    simp only [doubleEdgeQuota, he]
    rw [Finset.sum_eq_single z]
    · rw [ite_eq_left rfl]
      change G y x * 2 = 2 * G x y
      rw [hsym y x, Nat.mul_comm]
    · intro a _ ha
      simp [ha]
    · simp

#print axioms exists_doubledEdge_indexing

end SarvateZhang
