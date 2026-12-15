module

public import Brualdi.Packing

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {r c : ℕ}

theorem arc_of_cycle_member {P N : Fin c → Finset (Fin r)}
    (Z : ↥(cycleFamily P N)) {u v : Fin r ⊕ Fin c} (h : (u,v) ∈ Z.val) :
    Arc P N u v := by
  classical
  have hz := Z.property
  unfold cycleFamily at hz
  obtain ⟨n, p, _, _, _, hp, he⟩ := (mem_filter.mp hz).2
  rw [he] at h
  obtain ⟨k, hk, heq⟩ := mem_image.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact hp k (mem_range.mp hk)

private theorem single_request_bound {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] (q : Prop) [Decidable q]
    (t : ℝ) (ht : 0 ≤ t) (hu : ∀ i j, p i → p j → i = j)
    (hq : ∀ i, p i → q) :
    (∑ i, if p i then t else 0) ≤ if q then t else 0 := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i), ite_eq_left hi, ite_eq_left (hq i hi)]
    intro j _ hji
    exact ite_eq_right fun hj => hji (hu j i hj hi)
  · push Not at h
    simp only [ite_eq_right (h _), sum_const_zero]
    split
    · exact ht
    · exact le_rfl

/-- Group the weight of requested row pairs by the column realizing each passage.
Injectivity on the requests of one cycle prevents counting its weight twice in
a single row or column of any of the resulting matrices. -/
theorem projected_mass (P N : Fin c → Finset (Fin r))
    (w : ↥(cycleFamily P N) → ℝ) (hw : ∀ Z, 0 ≤ w Z)
    (hcap : ∀ e, (∑ Z, if e ∈ Z.val then w Z else 0) ≤ 1)
    (req : ↥(cycleFamily P N) → Finset (Fin r × Fin r))
    (f : ↥(cycleFamily P N) → Fin r × Fin r → Fin c)
    (hedge : ∀ Z, ∀ a ∈ req Z,
      (Sum.inl a.1, Sum.inr (f Z a)) ∈ Z.val ∧
      (Sum.inr (f Z a), Sum.inl a.2) ∈ Z.val)
    (hinj : ∀ Z, Set.InjOn (f Z) (↑(req Z) : Set _)) :
    ∃ M : Fin c → Matrix (Fin r) (Fin r) ℝ,
      (∀ x i j, 0 ≤ M x i j) ∧
      (∀ x i, (∑ j, M x i j) ≤ 1) ∧
      (∀ x j, (∑ i, M x i j) ≤ 1) ∧
      (∀ x i j, 0 < M x i j → i ∈ P x ∧ j ∈ N x) ∧
      (∀ a : Fin r × Fin r, (∑ Z, if a ∈ req Z then w Z else 0) =
        ∑ x, M x a.1 a.2) := by
  refine ⟨fun x => Matrix.of fun i j =>
    ∑ Z, if (i,j) ∈ req Z ∧ f Z (i,j) = x then w Z else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x i j
    simp only [Matrix.of_apply]
    refine sum_nonneg fun Z _ => ?_
    split
    · exact hw Z
    · exact le_rfl
  · intro x i
    simp only [Matrix.of_apply]
    rw [sum_comm]
    apply le_trans _ (hcap (.inl i, .inr x))
    refine sum_le_sum fun Z _ => single_request_bound _ _ _ (hw Z) ?_ ?_
    · intro j k hj hk
      exact congrArg Prod.snd (hinj Z hj.1 hk.1 (hj.2.trans hk.2.symm))
    · intro j hj
      rw [← hj.2]
      exact (hedge Z (i,j) hj.1).1
  · intro x j
    simp only [Matrix.of_apply]
    rw [sum_comm]
    apply le_trans _ (hcap (.inr x, .inl j))
    refine sum_le_sum fun Z _ => single_request_bound _ _ _ (hw Z) ?_ ?_
    · intro i k hi hk
      exact congrArg Prod.fst (hinj Z hi.1 hk.1 (hi.2.trans hk.2.symm))
    · intro i hi
      rw [← hi.2]
      exact (hedge Z (i,j) hi.1).2
  · intro x i j hm
    simp only [Matrix.of_apply] at hm
    by_contra hbad
    apply hm.ne'
    refine sum_eq_zero fun Z _ => ite_eq_right ?_
    rintro ⟨ha, rfl⟩
    obtain ⟨h₁, h₂⟩ := hedge Z (i,j) ha
    exact hbad ⟨arc_of_cycle_member Z h₁, arc_of_cycle_member Z h₂⟩
  · rintro ⟨i,j⟩
    simp only [Matrix.of_apply]
    rw [sum_comm (s := univ) (t := univ) (f := fun x Z =>
      if (i,j) ∈ req Z ∧ f Z (i,j) = x then w Z else 0)]
    apply sum_congr rfl
    intro Z _
    by_cases ha : (i,j) ∈ req Z <;> simp [ha]

end BipartiteFeedback
