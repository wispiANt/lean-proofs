module

public import FT.Family

@[expose] public section

/-! Incidence bound along partial transversals (informal-proof.md §1). -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {C : Submodule K V} {i j : ι}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

lemma incidence_bound {a l : ℕ} (G : Finset (Gr K V a)) (ha : 0 < a) (hn : a ≤ n)
    (hm : ∀ A ∈ G, l ≤ finrank K (C ⊓ A.val : Submodule K V)) :
    ratio G * qnum q l ≤ qnum q (finrank K C) := by
  obtain ⟨P⟩ := gr_nonempty (ha.trans_le hn)
  rw [ratio_card G hn P, div_mul_eq_mul_div, div_le_iff₀ (star_pos P ha hn)]
  calc
    _ = ∑ _A ∈ G, qnum q l := by simp
    _ ≤ ∑ A ∈ G, ∑ R ∈ inside 1 C, if R.val ≤ A.val then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro A hA
      apply (qnum_mono (field_gt_one K) (hm A hA)).trans
      rw [← points_card, ← sum_filter]
      have he : (inside 1 C).filter (fun R => R.val ≤ A.val) = inside 1 (C ⊓ A.val) := by
        ext; simp [inside,le_inf_iff]
      rw [he]
      simp
    _ ≤ ∑ _R ∈ inside 1 C, ((star a P.val).card : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro R _
      rw [← sum_filter, ← incidence_uniform R.val P.val a (R.property.trans P.property.symm)]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (show G.filter (fun A => R.val ≤ A.val) ⊆ star a R.val from
        fun A h => (star_iff R A).mpr (mem_filter.mp h).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,points_card]


theorem telescope (hc : CrossIn F S C)
    (hr : ∀ i ∈ S, 0 < k i ∧ k i < n) (hne : ∀ i ∈ S, (F i).Nonempty) :
    (∏ i ∈ S, ratio (F i)) ≤ qnum q (finrank K C) := by
  induction S using Finset.induction_on generalizing C with
  | empty =>
    rw [prod_empty, ← qnum_one (field_gt_one K)]
    exact qnum_mono (field_gt_one K) (hc.pos hne)
  | @insert i S hi ih =>
    have hi' := mem_insert_self i S
    obtain ⟨A,ha,hm⟩ := (F i).exists_min_image
      (fun A => finrank K (C ⊓ A.val : Submodule K V)) (hne i hi')
    have hc' := hc.fix hi' ha
    rw [erase_insert hi] at hc'
    have hh := ih hc' (fun j hj => hr j (mem_insert_of_mem hj))
      (fun j hj => hne j (mem_insert_of_mem hj))
    rw [prod_insert hi]
    exact (mul_le_mul_of_nonneg_left hh (ratio_nonneg _)).trans
      (incidence_bound _ (hr _ hi').1 (hr _ hi').2.le hm)

lemma Critical.pair (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i)
    {A : Gr K V (k i)} {B : Gr K V (k j)} (ha : A ∈ F i) (hb : B ∈ F j) :
    CrossIn F ((S.erase i).erase j) (A.val ⊓ B.val) := by
  have hc := (CrossIn.fix H.cross hi ha).fix (mem_erase.mpr ⟨hne,hj⟩) hb
  rwa [top_inf_eq] at hc

lemma Critical.pair_bounds (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i)
    {A : Gr K V (k i)} {B : Gr K V (k j)} (ha : A ∈ F i) (hb : B ∈ F j) :
    0 < finrank K (A.val ⊓ B.val : Submodule K V) ∧
    1 ≤ ratio (F i) * ratio (F j) * qnum q (finrank K (A.val ⊓ B.val : Submodule K V)) := by
  have hp := H.pair hi hj hne ha hb
  have sub : (S.erase i).erase j ⊆ S := (erase_subset ..).trans (erase_subset ..)
  have ne := fun t (ht : t ∈ (S.erase i).erase j) => H.ne (sub ht)
  refine ⟨hp.pos ne, ?_⟩
  have h := H.large
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hne,hj⟩), ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (telescope hp (fun t ht => H.rank t (sub ht)) ne)
    (mul_nonneg (ratio_nonneg _) (ratio_nonneg _)))
end FT
