module

public import Width.Boundary

@[expose] public section

/-! The width theorem on the union side, including the empty-family convention. -/
noncomputable section
open Module Finset FT
open scoped Classical
namespace Width

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r d : ℕ} {j : Fin r → ℕ}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

/-- The unique inverse on [d,n] for a nonempty family of positive rank.
We use zero on empty families and leave rank zero outside the theorem. -/
def width (F : Finset (Gr K V d)) : ℝ :=
  if 0 < d ∧ F.Nonempty then Classical.epsilon (HasWidth F) else 0

lemma width_spec {F : Finset (Gr K V d)} (hd : 0 < d) (hf : F.Nonempty) :
    HasWidth F (width F) := by
  rw [width,ite_eq_left ⟨hd,hf⟩]
  exact Classical.epsilon_spec (exists_width hd hf)

lemma width_unique {F : Finset (Gr K V d)} (hd : 0 < d) {x : ℝ} (h : HasWidth F x) :
    width F = x := by
  have hw := width_spec hd h.ne
  have e := hw.count.trans h.count.symm
  exact le_antisymm (reflect (field_gt_one K) hd h.lo e.le)
    (reflect (field_gt_one K) hd hw.lo e.ge)

omit [FiniteDimensional K V] in
@[simp] lemma width_empty : width (∅ : Finset (Gr K V d)) = 0 := by simp [width]

lemma width_le (F : Finset (Gr K V d)) : width F ≤ ↑(n) := by
  by_cases h : 0 < d ∧ F.Nonempty
  · exact (width_spec h.1 h.2).hi
  · rw [width, ite_eq_right h]; positivity

lemma width_full (hd : 0 < d) (hn : d ≤ n) (F : Finset (Gr K V d)) :
    width F = ↑(n) ↔ F = univ := by
  constructor
  · intro h
    have hf : F.Nonempty := by
      by_contra! he
      rw [he,width_empty] at h
      have : (0:ℝ) < ↑(n) := by exact_mod_cast hd.trans_le hn
      linarith
    have he := (width_spec hd hf).count
    rw [h,total hn] at he
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ]
    exact (Nat.cast_injective (R := ℝ) he).le
  · rintro rfl
    exact width_unique hd ⟨by exact_mod_cast hn,le_rfl,by rw [total hn,card_univ]⟩

variable (F : ∀ i, Finset (Gr K V (j i)))

lemma extremal_cross (hj : ∀ i, j i ≤ n) (h : Extremal F) : CrossUnion F :=
  (dual_cross F hj).mpr (FT.extremal_cross _ ((dual_extremal F hj).mpr h))

lemma extremal_ne (hj : ∀ i, 0 < j i ∧ j i < n) (h : Extremal F) :
    ∀ i, (F i).Nonempty := by
  intro i
  obtain ⟨hp,hl⟩ := hj i
  rcases h with ⟨H,hH,h⟩|⟨_,P,h⟩
  · rw [h i]
    obtain ⟨A,ha,he⟩ := exists_rank_le H (show j i ≤ finrank K H by omega)
    exact ⟨⟨A,he⟩,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  · rw [(h i).2]
    exact card_pos.mp (by exact_mod_cast star_pos P hp hl.le)

/-- All positive, possibly unequal ranks. The dimension test at each slot
is equivalent to n ≤ r times the minimum rank. -/
theorem nonempty (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, n ≤ r*j i) (hc : CrossUnion F) (hf : ∀ i, (F i).Nonempty) :
    (∑ i, width (F i)) ≤ (r:ℝ)*(↑(n)-1) ∧
    ((∑ i, width (F i)) = (r:ℝ)*(↑(n)-1) ↔ Extremal F) ∧
    (Extremal F ↔ ∀ i, width (F i) = ↑(n)-1) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ j
    (show (univ : Finset (Fin r)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
  have hw k := width_spec (hj k).1 (hf k)
  have ht := mixed_tight (hj i).1 (hn i) (fun k => hi k (mem_univ _))
    (boundary K hr (hj i).1) F _ hc hw
  have he := equality hr hj hn hc hw
  have sum (h : ∀ k, width (F k) = ↑(n)-1) :
      (∑ k, width (F k)) = (r:ℝ)*(↑(n)-1) := by simp [h,mul_sub]
  exact ⟨le_of_not_gt fun h => h.ne (sum (ht h.le)).symm,
    ⟨fun h => he.mp (ht h.ge),fun h => sum (he.mpr h)⟩,he.symm⟩

/-- Exact optimum conditional on a specified empty slot. -/
theorem empty_slot (hj : ∀ i, 0 < j i ∧ j i < n) {i : Fin r} (hi : F i = ∅) :
    (∑ k, width (F k)) ≤ ((r:ℝ)-1)*↑(n) ∧
    ((∑ k, width (F k)) = ((r:ℝ)-1)*↑(n) ↔ ∀ k, k ≠ i → F k = univ) := by
  let S := univ.erase i
  have h : (∑ _k ∈ S, (↑(n):ℝ)) = ((r:ℝ)-1)*↑(n) := by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
      Fintype.card_fin,Nat.cast_sub (by have := i.isLt; omega : 1 ≤ r),Nat.cast_one]
  rw [← h,← add_sum_erase _ _ (mem_univ i),hi,width_empty,zero_add]
  refine ⟨sum_le_sum fun k _ => width_le _,?_⟩
  constructor
  · intro he k hk
    apply (width_full (hj k).1 (hj k).2.le _).mp
    apply le_antisymm (width_le _) (le_of_not_gt fun hlt => he.not_lt ?_)
    exact sum_lt_sum (fun l _ => width_le (F l)) ⟨k,mem_erase.mpr ⟨hk,mem_univ k⟩,hlt⟩
  · exact fun h => sum_congr rfl fun k hk =>
      (width_full (hj k).1 (hj k).2.le _).mpr (h k (mem_erase.mp hk).1)

theorem including_empty (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, n ≤ r*j i) (hc : CrossUnion F) (hnr : r ≤ n) :
    (∑ i, width (F i)) ≤ (r:ℝ)*(↑(n)-1) ∧
    ((∑ i, width (F i)) = (r:ℝ)*(↑(n)-1) ↔ Extremal F ∨
      (n = r ∧ ∃ i, F i = ∅ ∧ ∀ k, k ≠ i → F k = univ)) := by
  by_cases hf : ∀ i, (F i).Nonempty
  · obtain ⟨hb,he,_⟩ := nonempty F hr hj hn hc hf
    refine ⟨hb,he.trans ⟨Or.inl,?_⟩⟩
    rintro (h|⟨_,i,hi,_⟩)
    · exact h
    · exact False.elim ((hf i).ne_empty hi)
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  obtain ⟨hb,he⟩ := empty_slot F hj hi
  have hn' : (r:ℝ) ≤ ↑(n) := by exact_mod_cast hnr
  refine ⟨by linarith,?_⟩
  constructor
  · intro h
    have e : (↑(n):ℝ) = r := by linarith
    exact Or.inr ⟨by exact_mod_cast e,i,hi,he.mp (by rw [h,e,mul_comm])⟩
  · rintro (h|⟨e,k,hk,h⟩)
    · exact False.elim ((extremal_ne F hj h i).ne_empty hi)
    · rw [(empty_slot F hj hk).2.mpr h,e]; ring

/-- At n < r the same construction is a counterexample. -/
theorem empty_counterexample (hj : ∀ i, 0 < j i ∧ j i < n) (hn : n < r) (i : Fin r) :
    let G : ∀ k, Finset (Gr K V (j k)) := fun k => if k = i then ∅ else univ
    CrossUnion G ∧ (r:ℝ)*(↑(n)-1) < ∑ k, width (G k) := by
  intro G
  have he : G i = ∅ := ite_eq_left rfl
  refine ⟨fun A ha => False.elim (by have h := ha i; rw [he] at h; simp at h),?_⟩
  rw [(empty_slot G hj he).2.mpr (fun k hk => ite_eq_right hk)]
  have : (↑(n):ℝ) < r := by exact_mod_cast hn
  linarith

/-- Shimizu–Tokushige Theorem 5 without any further lower bound on d. -/
theorem shimizu_tokushige (F : Fin r → Finset (Gr K V d)) (hr : 3 ≤ r)
    (hd : r ≤ d) (hl : d+1 ≤ n) (hu : n ≤ r*d)
    (hc : CrossUnion (j := fun _ => d) F) :
    (∑ i, width (F i)) ≤ (r:ℝ)*(↑(n)-1) ∧
    ((∑ i, width (F i)) = (r:ℝ)*(↑(n)-1) ↔
      ∃ H : Submodule K V, finrank K H + 1 = n ∧ ∀ i, F i = inside d H) := by
  have h := including_empty F (by omega) (fun _ => by constructor <;> omega)
    (fun _ => hu) hc (by omega)
  simpa [Extremal,show r ≠ 2 by omega,show n ≠ r by omega] using h

end Width
