module

public import Mathlib

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {A R B : Type*} [DecidableEq A]

/-- The indices in S that request pair a. Equal requests may have distinct
indices and contribute separately to this count. -/
def pairRequests (req : R → Finset A) (S : Finset R) (a : A) : Finset R :=
  S.filter fun i => a ∈ req i

/-- Choose a set of requests to delete for each pair separately and
then delete their union. Overlap can only reduce the number lost. -/
theorem delete_deficits [Fintype A] (req : R → Finset A) (S : Finset R)
    (supply : A → ℕ) :
    ∃ T ⊆ S, S.card - (∑ a, ((pairRequests req S a).card - supply a)) ≤ T.card ∧
      ∀ a, (pairRequests req T a).card ≤ supply a := by
  classical
  have h (a : A) : ∃ D ⊆ pairRequests req S a,
      D.card = (pairRequests req S a).card - supply a :=
    exists_subset_card_eq (Nat.sub_le _ _)
  choose D hD hcard using h
  let U := univ.biUnion D
  have hU : U ⊆ S := by
    intro i hi
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (hD a ha)).1
  have hcost : U.card ≤ ∑ a, ((pairRequests req S a).card - supply a) := by
    calc
      U.card ≤ ∑ a, (D a).card := card_biUnion_le
      _ = _ := sum_congr rfl fun a _ => hcard a
  refine ⟨S \ U, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset hU]
    omega
  · intro a
    have hsub : pairRequests req (S \ U) a ⊆ pairRequests req S a \ D a := by
      intro i hi
      obtain ⟨hi', hai⟩ := mem_filter.mp hi
      obtain ⟨his, hiu⟩ := mem_sdiff.mp hi'
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨his, hai⟩,
        fun hd => hiu (mem_biUnion.mpr ⟨a, mem_univ _, hd⟩)⟩
    apply (card_le_card hsub).trans
    rw [card_sdiff_of_subset (hD a), hcard a]
    omega

/-- Each occurrence records its request index and a pair requested by it. -/
abbrev RequestOccurrence (req : R → Finset A) (T : Finset R) :=
  (i : ↥T) × ↥(req i.val)

/-- Supplies are indexed by B. Each supply has one pair label. -/
def pairSupply [Fintype B] (label : B → A) (a : A) : Finset B :=
  univ.filter fun b => label b = a

/-- Per-pair feasibility is equivalent to a single injective assignment
of all occurrences to supplies respecting pair labels. -/
theorem request_assignment_iff [Fintype B] (req : R → Finset A) (T : Finset R)
    (label : B → A) :
    (∀ a, (pairRequests req T a).card ≤ (pairSupply label a).card) ↔
    ∃ f : RequestOccurrence req T ↪ B, ∀ z, label (f z) = z.2.val := by
  classical
  constructor
  · intro h
    have he (a : A) : Nonempty (↥(pairRequests req T a) ↪ ↥(pairSupply label a)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h a)
    let e := fun a => Classical.choice (he a)
    let f (z : RequestOccurrence req T) :=
      (e z.2.val ⟨z.1.val, mem_filter.mpr ⟨z.1.property, z.2.property⟩⟩).val
    have hf (z : RequestOccurrence req T) : label (f z) = z.2.val :=
      (mem_filter.mp (e z.2.val
        ⟨z.1.val, mem_filter.mpr ⟨z.1.property, z.2.property⟩⟩).property).2
    refine ⟨⟨f, ?_⟩, hf⟩
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩⟩ ⟨⟨j,hj⟩,⟨b,hb⟩⟩ hEq
    have hab : a = b := (hf _).symm.trans ((congrArg label hEq).trans (hf _))
    subst b
    have hij : i = j := congrArg Subtype.val ((e a).injective
      (show e a ⟨i, mem_filter.mpr ⟨hi, ha⟩⟩ = e a ⟨j, mem_filter.mpr ⟨hj, hb⟩⟩
        from Subtype.ext hEq))
    subst j
    rfl
  · rintro ⟨f, hf⟩ a
    let occ (i : ↥(pairRequests req T a)) : RequestOccurrence req T :=
      ⟨⟨i.val, (mem_filter.mp i.property).1⟩, ⟨a, (mem_filter.mp i.property).2⟩⟩
    let e (i : ↥(pairRequests req T a)) : ↥(pairSupply label a) :=
      ⟨f (occ i), mem_filter.mpr ⟨mem_univ _, hf (occ i)⟩⟩
    have hinj : Function.Injective e := by
      intro i j hij
      have h : occ i = occ j := f.injective (congrArg Subtype.val hij)
      exact Subtype.ext (congrArg (fun z => z.1.val) h)
    simpa using Fintype.card_le_of_injective e hinj

/-- Delete at most the sum of positive pair deficits from a finite family
of requests and assign every surviving occurrence to a distinct supply. -/
theorem delete_and_assign [Fintype A] [Fintype R] [Fintype B]
    (req : R → Finset A) (label : B → A) :
    ∃ T : Finset R,
      Fintype.card R - (∑ a, ((pairRequests req univ a).card -
        (pairSupply label a).card)) ≤ T.card ∧
      (∀ a, (pairRequests req T a).card ≤ (pairSupply label a).card) ∧
      ∃ f : RequestOccurrence req T ↪ B, ∀ z, label (f z) = z.2.val := by
  obtain ⟨T, _, hT, hfeasible⟩ := delete_deficits req univ (fun a => (pairSupply label a).card)
  exact ⟨T, by simpa using hT, hfeasible, (request_assignment_iff req T label).mp hfeasible⟩

/-- Real-valued loss bound for use before taking expectations. The active
request set S may depend on the outcome of rounding. -/
theorem delete_and_assign_real [Fintype A] [Fintype B]
    (req : R → Finset A) (S : Finset R) (label : B → A) :
    ∃ T ⊆ S, (S.card : ℝ) - (∑ a, max ((pairRequests req S a).card -
      ((pairSupply label a).card : ℝ)) 0) ≤ T.card ∧
      ∃ f : RequestOccurrence req T ↪ B, ∀ z, label (f z) = z.2.val := by
  obtain ⟨T, hsub, hT, hfeasible⟩ := delete_deficits req S (fun a => (pairSupply label a).card)
  refine ⟨T, hsub, ?_, (request_assignment_iff req T label).mp hfeasible⟩
  have hcast (m n : ℕ) : ((m - n : ℕ) : ℝ) = max ((m : ℝ) - n) 0 := by
    rcases le_total n m with h | h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr
        (by exact_mod_cast h))]
  have hnat := Nat.sub_le_iff_le_add.mp hT
  apply sub_le_iff_le_add.mpr
  simp_rw [← hcast]
  exact_mod_cast hnat

end BipartiteFeedback
