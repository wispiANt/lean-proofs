module

public import TreeSwitchZero.Assembly

@[expose] public section


/-! Trace arithmetic for the exceptional branch, after grouping nonzero
eigenvalues via their squares. See the reviewed census/README.md. -/

namespace TreeSwitchZero.CensusCheck
open Finset

/-- One index for each distinct irreducible g of the positive squared roots.
The trace is w, the multiplicity is r, and c counts the distinct rational
factors of g(X²). The inequalities on n and M allow upper bounds in place
of the exact second moment and factor count. -/
structure TraceData (I : Type) [Fintype I] (n M : ℕ) where
  w : I → ℕ
  r : I → ℕ
  c : I → ℕ
  positive : ∀ i, 1 ≤ w i
  occurs : ∀ i, 1 ≤ r i
  lifts : ∀ i, c i ≤ 2
  trace_bound : (∑ i, r i * w i) + 1 ≤ n
  count_bound : M ≤ (∑ i, c i) + 1
  low_unique : ∀ {i j}, w i ≤ 2 → w i = w j → i = j
  no_split_two : ∀ i, w i = 2 → c i ≤ 1
  split_unique : ∀ {i j}, 3 ≤ w i → w i ≤ 5 → w i = w j → c i = 2 → c j = 2 → i = j

variable {I : Type} [Fintype I] {n M : ℕ}

private theorem bonus_bound {p : I → Prop} [DecidablePred p] (k : ℕ)
    (hu : ∀ i j, p i → p j → i = j) :
    (∑ i, if p i then k else 0) ≤ k := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i), ite_eq_left hi]
    exact fun j _ ne => ite_eq_right (fun hj => ne (hu j i hj hi))
  · simp [not_exists.mp h]

namespace TraceData
variable (t : TraceData I n M)

private theorem low (a k : ℕ) (ha : a ≤ 2) :
    (∑ i, if t.w i = a then k else 0) ≤ k := by
  apply bonus_bound
  intro i j hi hj
  exact t.low_unique (hi.symm ▸ ha) (hi.trans hj.symm)

private theorem split (a k : ℕ) (hl : 3 ≤ a) (hu : a ≤ 5) :
    (∑ i, if t.w i = a ∧ t.c i = 2 then k else 0) ≤ k := by
  apply bonus_bound
  intro i j hi hj
  exact t.split_unique (hi.1.symm ▸ hl) (hi.1.symm ▸ hu) (hi.1.trans hj.1.symm) hi.2 hj.2

private theorem weighted (i : I) : t.w i ≤ t.r i * t.w i :=
  Nat.le_mul_of_pos_left _ (t.occurs i)

/-- Charge three units for each rational factor. Only traces 1 and 2 and
the split cases at traces 3 through 5 can need a subsidy. -/
theorem count (t : TraceData I n M) : 3 * M ≤ n + 14 := by
  have point (i : I) :
      3 * t.c i ≤ t.r i * t.w i +
        (if t.w i = 1 then 5 else 0) +
        (if t.w i = 2 then 1 else 0) +
        (if t.w i = 3 ∧ t.c i = 2 then 3 else 0) +
        (if t.w i = 4 ∧ t.c i = 2 then 2 else 0) +
        (if t.w i = 5 ∧ t.c i = 2 then 1 else 0) := by
    have := t.positive i
    have := t.lifts i
    have := t.no_split_two i
    have := t.weighted i
    split_ifs <;> omega
  have h := sum_le_sum (s := univ) fun i _ => point i
  simp only [sum_add_distrib, ← mul_sum] at h
  have := t.trace_bound
  have := t.count_bound
  have := t.low 1 5 (by decide)
  have := t.low 2 1 (by decide)
  have := t.split 3 3 (by decide) (by decide)
  have := t.split 4 2 (by decide) (by decide)
  have := t.split 5 1 (by decide) (by decide)
  omega

theorem cutoff (t : TraceData I n M) (h : n + 1 < 2 * M) : M ≤ 12 ∧ n ≤ 22 := by
  have := t.count
  omega

/-- The first copy costs only the excess over twice its factor count.
Every further copy costs its entire trace. -/
def cost (t : TraceData I n M) (i : I) : ℕ :=
  (t.w i - 2 * t.c i) + (t.r i - 1) * t.w i

private theorem cost_eq (i : I) :
    t.cost i = t.r i * t.w i - min (t.w i) (2 * t.c i) := by
  unfold cost
  rw [Nat.sub_mul, one_mul]
  have := t.weighted i
  omega

/-- The census budget for first copies and repeats combined. -/
theorem budget (t : TraceData I n M) (h : n + 1 < 2 * M) :
    (∑ i, t.cost i) ≤ 3 := by
  have point (i : I) :
      t.cost i + 2 * t.c i ≤ t.r i * t.w i +
        (if t.w i = 1 then 3 else 0) +
        (if t.w i = 3 ∧ t.c i = 2 then 1 else 0) := by
    rw [cost_eq]
    have := t.positive i
    have := t.lifts i
    have := t.no_split_two i
    have := t.weighted i
    split_ifs <;> omega
  have hs := sum_le_sum (s := univ) fun i _ => point i
  simp only [sum_add_distrib, ← mul_sum] at hs
  have := t.trace_bound
  have := t.count_bound
  have := t.low 1 3 (by decide)
  have := t.split 3 1 (by decide) (by decide)
  omega

theorem trace_le_seven (t : TraceData I n M) (h : n + 1 < 2 * M) (i : I) :
    t.w i ≤ 7 := by
  have hh : t.cost i ≤ 3 :=
    (single_le_sum (f := t.cost)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (t.budget h)
  rw [cost_eq] at hh
  have := t.weighted i
  have := t.lifts i
  omega

end TraceData
end TreeSwitchZero.CensusCheck
