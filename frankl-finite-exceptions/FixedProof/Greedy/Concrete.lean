module

public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import FixedProof.Greedy.Defs
public import FixedProof.Greedy.CoreB

@[expose] public section

/-! Lemma 31 for tests. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Greedy
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}

/-- a division in the sense of `Feas` as a family of sets -/
theorem Feas.parts {G : Acc M M'} : ∀ {a : ℕ} {j : ℤ} {X : Finset (Fin M)} {Y : Finset (Fin M')}, Feas K e G a j X Y →
    ∃ (X' : ℕ → Finset (Fin M)) (Y' : ℕ → Finset (Fin M')) (l : ℕ → ℤ), ∑ i ∈ range a, l i = j ∧
      (∀ i < a, G i (l i) (X' i) (Y' i) ∧ ((X' i).card : ℤ) = K + l i ∧ ((Y' i).card : ℤ) = e i - l i ∧ X' i ⊆ X ∧ Y' i ⊆ Y) ∧
      (∀ x ∈ X, ∃! i, i < a ∧ x ∈ X' i) ∧ ∀ y ∈ Y, ∃! i, i < a ∧ y ∈ Y' i
  | 0, j, X, Y, ⟨h1, h2, h3⟩ => ⟨fun _ => ∅, fun _ => ∅, fun _ => 0, by simp [h1], by simp, by simp [h2], by simp [h3]⟩
  | a + 1, j, X, Y, ⟨X₁, hX, Y₁, hY, l₁, h1, h2, h3, h4⟩ => by
    obtain ⟨X', Y', l, p1, p2, p3, p4⟩ := h4.parts
    have ne : ∀ i < a, i ≠ a := fun i h => by omega
    refine ⟨Function.update X' a X₁, Function.update Y' a Y₁, Function.update l a l₁, ?_, ?_, ?_, ?_⟩
    · rw [sum_range_succ, Function.update_self, sum_congr rfl fun i hi => Function.update_of_ne (ne i (mem_range.mp hi)) _ _, p1]; ring
    · intro i hi
      by_cases h : i = a
      · subst h; simp only [Function.update_self]; exact ⟨h1, h2, h3, hX, hY⟩
      · simp only [Function.update_of_ne h]
        obtain ⟨q1, q2, q3, q4, q5⟩ := p2 i (by omega)
        exact ⟨q1, q2, q3, q4.trans sdiff_subset, q5.trans sdiff_subset⟩
    · intro x hx
      by_cases h : x ∈ X₁
      · refine ⟨a, ⟨by omega, by simpa using h⟩, fun i ⟨hi, hi'⟩ => ?_⟩
        by_contra hne
        rw [Function.update_of_ne hne] at hi'
        exact (mem_sdiff.mp ((p2 i (by omega)).2.2.2.1 hi')).2 h
      · obtain ⟨i, ⟨q1, q2⟩, q3⟩ := p3 x (mem_sdiff.mpr ⟨hx, h⟩)
        refine ⟨i, ⟨by omega, by rw [Function.update_of_ne (ne i q1)]; exact q2⟩, fun i' ⟨h5, h6⟩ => ?_⟩
        by_cases h7 : i' = a
        · subst h7; rw [Function.update_self] at h6; exact absurd h6 h
        · rw [Function.update_of_ne h7] at h6; exact q3 i' ⟨by omega, h6⟩
    · intro x hx
      by_cases h : x ∈ Y₁
      · refine ⟨a, ⟨by omega, by simpa using h⟩, fun i ⟨hi, hi'⟩ => ?_⟩
        by_contra hne
        rw [Function.update_of_ne hne] at hi'
        exact (mem_sdiff.mp ((p2 i (by omega)).2.2.2.2 hi')).2 h
      · obtain ⟨i, ⟨q1, q2⟩, q3⟩ := p4 x (mem_sdiff.mpr ⟨hx, h⟩)
        refine ⟨i, ⟨by omega, by rw [Function.update_of_ne (ne i q1)]; exact q2⟩, fun i' ⟨h5, h6⟩ => ?_⟩
        by_cases h7 : i' = a
        · subst h7; rw [Function.update_self] at h6; exact absurd h6 h
        · rw [Function.update_of_ne h7] at h6; exact q3 i' ⟨by omega, h6⟩

/-! ## Free positions -/

section
variable {n m : ℕ}

/-- the free outside positions -/
def eout (hM' : m + M' ≤ n) : Fin M' ↪ Fin n := ⟨fun x => ⟨m + x.val, by have := x.2; omega⟩, fun x y h => Fin.ext (by simpa using h)⟩

variable (hM : M ≤ m) (hM' : m + M' ≤ n)

/-- the free inside positions -/
def ein : Fin M ↪ Fin n := ⟨fun x => ⟨x.val, by have := x.2; omega⟩, fun x y h => Fin.ext (by simpa using h)⟩

theorem ein_val (x : Fin M) : (ein hM hM' x).val = x.val := rfl
theorem eout_val (x : Fin M') : (eout hM' x).val = m + x.val := rfl

/-- orders of the free labels as permutations of all labels -/
noncomputable def lift (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : Equiv.Perm (Fin n) :=
  π.viaEmbedding (ein hM hM') * π'.viaEmbedding (eout hM')

variable {hM hM'}

theorem out_notMem (x : Fin M') : eout hM' x ∉ Set.range (ein hM hM') := by
  rintro ⟨y, hy⟩
  have := congrArg Fin.val hy; rw [ein_val, eout_val] at this; have := y.2; omega
theorem in_notMem (x : Fin M) : ein hM hM' x ∉ Set.range (eout hM') := by
  rintro ⟨y, hy⟩
  have := congrArg Fin.val hy; rw [ein_val, eout_val] at this; have := x.2; omega

theorem lift_in (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) (x : Fin M) : lift hM hM' π π' (ein hM hM' x) = ein hM hM' (π x) := by
  unfold lift
  rw [Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (in_notMem x), Equiv.Perm.viaEmbedding_apply]

theorem lift_out (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) (x : Fin M') : lift hM hM' π π' (eout hM' x) = eout hM' (π' x) := by
  unfold lift
  rw [Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (out_notMem _)]

theorem lift_fix (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) {x : Fin n} (h : (M ≤ x.val ∧ x.val < m) ∨ m + M' ≤ x.val) :
    lift hM hM' π π' x = x := by
  have h1 : x ∉ Set.range (ein hM hM') := by rintro ⟨y, rfl⟩; rw [ein_val] at h; have := y.2; omega
  have h2 : x ∉ Set.range (eout hM') := by rintro ⟨y, rfl⟩; rw [eout_val] at h; have := y.2; omega
  unfold lift
  rw [Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h2, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h1]

variable (hM hM') in
theorem cases_pos (x : Fin n) : (∃ y, x = ein hM hM' y) ∨ (∃ y, x = eout hM' y) ∨ (M ≤ x.val ∧ x.val < m) ∨ m + M' ≤ x.val := by
  by_cases h1 : x.val < M
  · exact .inl ⟨⟨x.val, h1⟩, rfl⟩
  by_cases h2 : m ≤ x.val ∧ x.val < m + M'
  · exact .inr (.inl ⟨⟨x.val - m, by omega⟩, Fin.ext (by rw [eout_val]; dsimp only; omega)⟩)
  · omega

theorem lift_sides (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : lift hM hM' π π' ∈ sides n m := by
  intro x
  rcases cases_pos hM hM' x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
  · rw [lift_in, ein_val, ein_val]; have := y.2; have := (π y).2; omega
  · rw [lift_out, eout_val, eout_val]; omega
  · rw [lift_fix π π' h]

theorem lift_smul_fix (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) {X : Finset (Fin n)}
    (h : ∀ x ∈ X, (M ≤ x.val ∧ x.val < m) ∨ m + M' ≤ x.val) : lift hM hM' π π' • X = X := by
  rw [smul_eq]
  conv_rhs => rw [← image_id (s := X)]
  exact image_congr fun x hx => lift_fix π π' (h x hx)

/-- the label set of a row -/
def glue (hM : M ≤ m) (hM' : m + M' ≤ n) (R : Finset (Fin n)) (X : Finset (Fin M)) (Y : Finset (Fin M')) : Finset (Fin n) :=
  X.map (ein hM hM') ∪ Y.map (eout hM') ∪ R

theorem glue_in {R : Finset (Fin n)} (hR : ∀ x ∈ R, m + M' ≤ x.val) {X : Finset (Fin M)} {Y : Finset (Fin M')} {x : Fin M} :
    ein hM hM' x ∈ glue hM hM' R X Y ↔ x ∈ X := by
  unfold glue
  rw [mem_union, mem_union, mem_map']
  refine ⟨fun h => h.elim (fun h => h.elim id fun h => ?_) fun h => ?_, fun h => .inl (.inl h)⟩
  · obtain ⟨y, _, hy⟩ := mem_map.mp h; exact absurd ⟨y, hy⟩ (in_notMem x)
  · have := hR _ h; rw [ein_val] at this; have := x.2; omega

theorem glue_out {R : Finset (Fin n)} (hR : ∀ x ∈ R, m + M' ≤ x.val) {X : Finset (Fin M)} {Y : Finset (Fin M')} {x : Fin M'} :
    eout hM' x ∈ glue hM hM' R X Y ↔ x ∈ Y := by
  unfold glue
  rw [mem_union, mem_union, mem_map' (eout hM')]
  refine ⟨fun h => h.elim (fun h => h.elim (fun h => ?_) id) fun h => ?_, fun h => .inl (.inr h)⟩
  · obtain ⟨y, _, hy⟩ := mem_map.mp h; exact absurd ⟨y, hy⟩ (out_notMem x)
  · have := hR _ h; rw [eout_val] at this; have := x.2; omega

theorem glue_rest {R : Finset (Fin n)} {X : Finset (Fin M)} {Y : Finset (Fin M')} {x : Fin n}
    (h : (M ≤ x.val ∧ x.val < m) ∨ m + M' ≤ x.val) : x ∈ glue hM hM' R X Y ↔ x ∈ R := by
  unfold glue
  rw [mem_union, mem_union]
  refine ⟨fun h' => h'.elim (fun h' => h'.elim (fun h' => ?_) fun h' => ?_) id, .inr⟩
  · obtain ⟨y, _, rfl⟩ := mem_map.mp h'; rw [ein_val] at h; have := y.2; omega
  · obtain ⟨y, _, rfl⟩ := mem_map.mp h'; rw [eout_val] at h; have := y.2; omega

theorem glue_card {R : Finset (Fin n)} (hR : ∀ x ∈ R, m + M' ≤ x.val) (X : Finset (Fin M)) (Y : Finset (Fin M')) :
    (glue hM hM' R X Y).card = X.card + Y.card + R.card := by
  unfold glue
  rw [card_union_of_disjoint, card_union_of_disjoint, card_map, card_map]
  · refine disjoint_left.mpr fun x h h' => ?_
    obtain ⟨y, _, rfl⟩ := mem_map.mp h; obtain ⟨z, _, hz⟩ := mem_map.mp h'; exact in_notMem y ⟨z, hz⟩
  · refine disjoint_left.mpr fun x h h' => ?_
    have := hR x h'
    rcases mem_union.mp h with h | h <;> obtain ⟨y, _, rfl⟩ := mem_map.mp h
    · rw [ein_val] at this; have := y.2; omega
    · rw [eout_val] at this; have := y.2; omega

theorem glue_inside {R : Finset (Fin n)} (hR : ∀ x ∈ R, m + M' ≤ x.val) (X : Finset (Fin M)) (Y : Finset (Fin M')) :
    (glue hM hM' R X Y ∩ inside n m).card = X.card := by
  rw [← card_map (ein hM hM')]
  congr 1; ext x
  rw [mem_inter, mem_inside]
  rcases cases_pos hM hM' x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
  · rw [glue_in hR, mem_map', ein_val]; have := y.2; exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  · rw [eout_val]; refine ⟨fun h => by omega, fun h => ?_⟩
    obtain ⟨z, _, hz⟩ := mem_map.mp h; exact absurd ⟨z, hz⟩ (out_notMem y)
  · rw [glue_rest h]; refine ⟨fun ⟨h1, h2⟩ => by have := hR x h1; omega, fun h' => ?_⟩
    obtain ⟨z, _, rfl⟩ := mem_map.mp h'; rw [ein_val] at h; have := z.2; omega

theorem lift_glue (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) {R : Finset (Fin n)} (hR : ∀ x ∈ R, m + M' ≤ x.val)
    (X : Finset (Fin M)) (Y : Finset (Fin M')) : lift hM hM' π π' • glue hM hM' R X Y = glue hM hM' R (π • X) (π' • Y) := by
  ext x
  obtain ⟨x, rfl⟩ := (lift hM hM' π π').surjective x
  rw [mem_smul']
  rcases cases_pos hM hM' x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
  · rw [lift_in, glue_in hR, glue_in hR, mem_smul']
  · rw [lift_out, glue_out hR, glue_out hR, mem_smul']
  · rw [lift_fix π π' h, glue_rest h, glue_rest h]

/-- the mean over a further order of the free labels -/
theorem Ew_lift {W : Equiv.Perm (Fin n) → ℝ} (hW : ∀ σ ∈ sides n m, ∀ π π', W (σ * lift hM hM' π π') = W σ) (Φ : Equiv.Perm (Fin n) → ℝ) :
    Ew M M' (fun σ : sides n m => W σ.1 / Fintype.card (sides n m)) (fun σ π π' => Φ (σ.1 * lift hM hM' π π')) = avg n m fun σ => W σ * Φ σ := by
  have h1 : Ew M M' (fun σ : sides n m => W σ.1 / Fintype.card (sides n m)) (fun σ π π' => Φ (σ.1 * lift hM hM' π π')) =
      avg n m fun σ => avg M 0 fun π => avg M' 0 fun π' => W σ * Φ (σ * lift hM hM' π π') := by
    unfold Ew
    rw [avg, sum_div]
    refine sum_congr rfl fun σ _ => ?_
    simp only [avg_mul]; ring
  rw [h1]
  have h2 : avg n m (fun σ => avg M 0 fun π => avg M' 0 fun π' => W σ * Φ (σ * lift hM hM' π π')) =
      avg M 0 fun π => avg M' 0 fun π' => avg n m fun σ => W σ * Φ (σ * lift hM hM' π π') := by
    simp only [avg_eq]
    rw [expect_comm]
    exact expect_congr rfl fun π _ => expect_comm _ _ _
  rw [h2]
  have h3 : ∀ π π', avg n m (fun σ => W σ * Φ (σ * lift hM hM' π π')) = avg n m fun σ => W σ * Φ σ := fun π π' => by
    rw [← avg_mul_right (lift_sides (hM := hM) (hM' := hM') π π') fun σ => W σ * Φ σ]
    exact avg_congr fun σ hσ => by rw [hW σ hσ]
  simp only [h3, avg_const]

end
end Last.Greedy
