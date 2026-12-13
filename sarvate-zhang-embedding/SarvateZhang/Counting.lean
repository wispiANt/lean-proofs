module

public import SarvateZhang.LowerBounds
public import SarvateZhang.Challenge2

/-!
The counting lower bound for the open class.

`countingBound m n lam` is the least size in `1 .. (m - 1) * n + 2` passing the test
`CountingPred`. Every working size passes the test (`works_imp_counting_pred`), the
upper end passes it (from the universal upper bound), so the bound is a lower bound for
every working size (`countingBound_le`) and is the minimum once it works (`isMinimum_of_works`).
-/

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

variable {m n lam s : ℕ}

/-- The test inside `countingBound`, as a proposition. -/
abbrev CountingPred (m n lam s : ℕ) : Prop :=
  s % 2 = 0 ∧ ((m * n + s) % 6 = 1 ∨ (m * n + s) % 6 = 3) ∧
    m * countingGroupPairs n lam s ≤ lam * s.choose 2 ∧
    (s ≠ 2 ∨ m * (lam % 6) ≤ lam)

theorem countingBound_eq (m n lam : ℕ) :
    countingBound m n lam =
      ((List.range' 1 ((m - 1) * n + 2)).find?
        fun s => decide (CountingPred m n lam s)).getD 0 := rfl

/-- The first hit of a test along an interval is at most any hit. -/
private theorem find_range'_le (p : ℕ → Bool) :
    ∀ (k a y : ℕ), a ≤ y → y < a + k → p y = true →
      ∃ x, (List.range' a k).find? p = some x ∧ a ≤ x ∧ x ≤ y ∧ p x = true := by
  intro k
  induction k with
  | zero => intro a y h1 h2 _; omega
  | succ k ih =>
    intro a y h1 h2 hp
    rw [List.range'_succ]
    by_cases ha : p a = true
    · exact ⟨a, by simp [List.find?_cons, ha], le_refl a, h1, ha⟩
    · have hne : a ≠ y := by
        rintro rfl
        exact ha hp
      obtain ⟨x, hx, h3, h4, h5⟩ := ih (a + 1) y (by omega) (by omega) hp
      refine ⟨x, ?_, by omega, h4, h5⟩
      simp only [List.find?_cons, Bool.not_eq_true] at ha ⊢
      simp only [ha]
      exact hx

private theorem works_leave' (h : OpenClass m n lam) (hw : Works m n lam s) :
    ∃ D : Blocks (OldNew m n s), IsLeave lam D :=
  (works_iff_exists_leave (gdd_exists h)).mp hw

/-- Every group carries at least
    `countingGroupPairs n lam s` leave triples with two new points. -/
theorem countingGroupPairs_le_groupEdges {D : Blocks (OldNew m n s)} (hD : IsLeave lam D)
    (h : OpenClass m n lam) (i : Fin m) : countingGroupPairs n lam s ≤ groupEdges D i := by
  have h1 := group_edges_lower hD h i
  have h2 := old_pair_budget hD i
  have h3 := group_pair_congruence hD i
  have hsub : lam * n * (s - (n - 1)) = lam * n * s - lam * n * (n - 1) :=
    Nat.mul_sub_left_distrib _ _ _
  have hassoc : lam * (n * (n - 1)) = lam * n * (n - 1) := (Nat.mul_assoc _ _ _).symm
  have hb : max (s / 2) ((lam * n * (s - (n - 1)) + 1) / 2) ≤ groupEdges D i :=
    max_le (by omega) (by omega)
  simp only [countingGroupPairs]
  generalize max (s / 2) ((lam * n * (s - (n - 1)) + 1) / 2) = base at hb ⊢
  generalize lam * (n.choose 2 + n * s) = K at h3 ⊢
  omega

/-- Every working size passes the counting test. -/
theorem works_imp_counting_pred (h : OpenClass m n lam) (hw : Works m n lam s) :
    CountingPred m n lam s := by
  have hn := h.2.2.1
  have hr := works_extra_residues h hw
  refine ⟨works_even_extra h hw, ?_, ?_, ?_⟩
  · rcases h.2.1 with hm | hm
    · have := hr.2 hm
      rw [Nat.add_mod, Nat.mul_mod, hm, hn]
      omega
    · have := hr.1 hm
      rw [Nat.add_mod, Nat.mul_mod, hm, hn]
      omega
  · obtain ⟨D, hD⟩ := works_leave' h hw
    calc
      m * countingGroupPairs n lam s = ∑ _ : Fin m, countingGroupPairs n lam s := by simp
      _ ≤ ∑ i, groupEdges D i :=
        Finset.sum_le_sum fun i _ => countingGroupPairs_le_groupEdges hD h i
      _ ≤ lam * s.choose 2 := new_edge_budget hD
  · by_cases hs : s = 2
    · subst hs
      exact Or.inr (two_point_necessary h hw).2
    · exact Or.inl hs

/-- The upper end of the search range passes the test. -/
theorem counting_pred_upper (h : OpenClass m n lam) :
    CountingPred m n lam ((m - 1) * n + 2) :=
  works_imp_counting_pred h (universal_upper_bound_from_inputs h)

/-- What `countingBound` is in the open class: it passes the test, lies in
    `1 .. (m - 1) * n + 2`, and is at most every positive size passing the test. -/
theorem countingBound_spec (h : OpenClass m n lam) :
    CountingPred m n lam (countingBound m n lam) ∧ 1 ≤ countingBound m n lam ∧
      countingBound m n lam ≤ (m - 1) * n + 2 ∧
      ∀ t, 0 < t → CountingPred m n lam t → countingBound m n lam ≤ t := by
  set U := (m - 1) * n + 2 with hUdef
  let p : ℕ → Bool := fun s => decide (CountingPred m n lam s)
  have hpU : p U = true := decide_eq_true (counting_pred_upper h)
  obtain ⟨x, hx, hx1, hxU, hpx⟩ := find_range'_le p U 1 U (by omega) (by omega) hpU
  have hc : countingBound m n lam = x := by
    rw [countingBound_eq]
    change ((List.range' 1 U).find? p).getD 0 = x
    rw [hx]
    rfl
  rw [hc]
  refine ⟨of_decide_eq_true hpx, hx1, hxU, fun t ht hpt => ?_⟩
  by_cases htU : t ≤ U
  · obtain ⟨x', hx', _, hx't, _⟩ :=
      find_range'_le p U 1 t (by omega) (by omega) (decide_eq_true hpt)
    rw [hx] at hx'
    have he := Option.some.inj hx'
    omega
  · omega

/-- The counting bound is below every working size. -/
theorem countingBound_le (h : OpenClass m n lam) (hw : Works m n lam s) :
    countingBound m n lam ≤ s := by
  have hs : 0 < s := by
    by_contra hz
    have : s = 0 := by omega
    subst this
    exact not_works_zero h hw
  exact (countingBound_spec h).2.2.2 s hs (works_imp_counting_pred h hw)

/-- Once the counting bound works, it is the minimum. -/
theorem isMinimum_of_works (h : OpenClass m n lam)
    (hw : Works m n lam (countingBound m n lam)) :
    IsMinimum m n lam (countingBound m n lam) :=
  ⟨hw, fun _ ht => countingBound_le h ht⟩

#print axioms countingGroupPairs_le_groupEdges
#print axioms works_imp_counting_pred
#print axioms counting_pred_upper
#print axioms countingBound_spec
#print axioms countingBound_le
#print axioms isMinimum_of_works

end SarvateZhang
