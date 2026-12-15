module

public import Lee.Mean

@[expose] public section

namespace Lee
open Finset

variable {α : Type} [DecidableEq α] {H P : Finset (Finset α)}

def residual (H P : Finset (Finset α)) :=
  (H \ P).filter fun e => ∀ f ∈ P, Disjoint f e

lemma extend {Q : Finset (Finset α)} (hP : P ∈ matchings H)
    (hQ : Q ∈ matchings (residual H P)) :
    P ∪ Q ∈ matchings H ∧ Disjoint P Q := by
  obtain ⟨hp, hp'⟩ := mem_matchings.mp hP
  obtain ⟨hq, hq'⟩ := mem_matchings.mp hQ
  refine ⟨mem_matchings.mpr ⟨union_subset hp (fun e he =>
    (mem_sdiff.mp (mem_filter.mp (hq he)).1).1), ?_⟩,
    disjoint_left.mpr fun e he he' => (mem_sdiff.mp (mem_filter.mp (hq he')).1).2 he⟩
  rw [coe_union, Set.pairwise_union]
  refine ⟨hp', hq', fun f hf e he _ => ?_⟩
  have hd := (mem_filter.mp (hq he)).2 f hf
  exact ⟨hd, hd.symm⟩

lemma restrict {M : Finset (Finset α)} (hm : M ∈ matchings H) (hp : P ⊆ M) :
    M \ P ∈ matchings (residual H P) := by
  obtain ⟨hs, hd⟩ := mem_matchings.mp hm
  refine mem_matchings.mpr ⟨?_, hd.mono (coe_subset.mpr sdiff_subset)⟩
  intro e he
  obtain ⟨he, hn⟩ := mem_sdiff.mp he
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs he, hn⟩, fun f hf =>
    hd (hp hf) he (by rintro rfl; contradiction)⟩

lemma extensions (hP : P ∈ matchings H) (b : ℝ) :
    Z (residual H P) b =
      ∑ M ∈ (matchings H).filter (P ⊆ ·), b ^ (M.card - P.card) := by
  unfold Z
  refine sum_bij (fun Q _ => P ∪ Q) (fun Q hQ =>
    mem_filter.mpr ⟨(extend hP hQ).1, subset_union_left⟩) ?_ ?_ ?_
  · intro Q hQ R hR he
    have h₁ := (extend hP hQ).2
    have h₂ := (extend hP hR).2
    ext e
    have he' := Finset.ext_iff.mp he e
    simp only [mem_union] at he'
    by_cases h : e ∈ P
    · simp [disjoint_left.mp h₁ h, disjoint_left.mp h₂ h]
    · simpa [h] using he'
  · intro M hM
    obtain ⟨hm, hp⟩ := mem_filter.mp hM
    exact ⟨M \ P, restrict hm hp, union_sdiff_of_subset hp⟩
  · intro Q hQ
    rw [card_union_of_disjoint (extend hP hQ).2, Nat.add_sub_cancel_left]

/-- Split the activity among prefix and continuation. Any subfamily of
prefixes is allowed, including those selected by final residual energy. -/
theorem prefix_weight {F : Finset (Finset (Finset α))} (hf : F ⊆ matchings H)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ P ∈ F, a ^ P.card * Z (residual H P) b ≤ Z H (a + b) := by
  calc
    _ = ∑ P ∈ F, ∑ M ∈ matchings H,
        if P ⊆ M then a ^ P.card * b ^ (M.card - P.card) else 0 := by
      apply sum_congr rfl
      intro P hp
      rw [extensions (hf hp), mul_sum, sum_filter]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro M _
      rw [← sum_filter, ← sum_pow_mul_eq_add_pow]
      exact sum_le_sum_of_subset_of_nonneg
        (fun P hp => mem_powerset.mpr (mem_filter.mp hp).2)
        (fun P _ _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))

end Lee
