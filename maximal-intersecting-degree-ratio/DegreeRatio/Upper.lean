module

public import DegreeRatio.Basic

@[expose] public section

/-! Minimal covers and the upper bound of Nagy, Özkahya, Patkós and Vizer (Theorem 1.1(i)). -/

set_option linter.unusedSectionVars false

open Finset
open scoped Nat
namespace DegreeRatio
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {F : Finset (Finset V)}

/-- `X` meets every member of `F`. -/
def IsCover (F : Finset (Finset V)) (X : Finset V) : Prop := ∀ S ∈ F, (S ∩ X).Nonempty

lemma IsCover.mono {X Y : Finset V} (h : IsCover F X) (hXY : X ⊆ Y) : IsCover F Y :=
  fun S hS => (h S hS).mono (inter_subset_inter_left hXY)

open Classical in
/-- Inclusion-minimal covers of size at most `r`. -/
noncomputable def minCovers (r : ℕ) (F : Finset (Finset V)) : Finset (Finset V) :=
  univ.filter fun X => X.card ≤ r ∧ IsCover F X ∧ ∀ Y, Y ⊂ X → ¬ IsCover F Y

lemma mem_minCovers {X : Finset V} :
    X ∈ minCovers r F ↔ X.card ≤ r ∧ IsCover F X ∧ ∀ Y, Y ⊂ X → ¬ IsCover F Y := by
  simp [minCovers]

/-- Every cover of size at most `r` contains a minimal one. -/
lemma exists_minCover {X : Finset V} (hX : IsCover F X) (hr : X.card ≤ r) :
    ∃ T ∈ minCovers r F, T ⊆ X := by
  classical
  obtain ⟨T, hT, hmin⟩ := exists_min_image (univ.filter fun T => T ⊆ X ∧ IsCover F T) card
    ⟨X, by simp [hX]⟩
  simp only [mem_filter, mem_univ, true_and] at hT hmin
  refine ⟨T, mem_minCovers.2 ⟨(card_le_card hT.1).trans hr, hT.2, fun Y hY hc => ?_⟩, hT.1⟩
  exact absurd (hmin Y ⟨hY.1.trans hT.1, hc⟩) (not_le.2 (card_lt_card hY))

/-- Branching on missed edges. -/
lemma card_minCovers_above (hF : ∀ S ∈ F, S.card = r) (k : ℕ) :
    ∀ P : Finset V, P.card + k = r → ((minCovers r F).filter fun X => P ⊆ X).card ≤ r ^ k := by
  induction k with
  | zero =>
    intro P hP
    refine card_le_one.2 fun X hX Y hY => ?_
    simp only [mem_filter, mem_minCovers] at hX hY
    rw [← eq_of_subset_of_card_le hX.2 (by omega), ← eq_of_subset_of_card_le hY.2 (by omega)]
  | succ k ih =>
    intro P hP
    by_cases hc : IsCover F P
    · refine le_trans (card_le_one.2 fun X hX Y hY => ?_) (Nat.one_le_pow _ _ (by omega))
      simp only [mem_filter, mem_minCovers] at hX hY
      have h1 : P = X := by
        by_contra h; exact hX.1.2.2 P (hX.2.ssubset_of_ne h) hc
      have h2 : P = Y := by
        by_contra h; exact hY.1.2.2 P (hY.2.ssubset_of_ne h) hc
      rw [← h1, ← h2]
    · simp only [IsCover, not_forall] at hc
      obtain ⟨S, hS, hSP⟩ := hc
      rw [not_nonempty_iff_eq_empty] at hSP
      have hsub : ((minCovers r F).filter fun X => P ⊆ X)
          ⊆ S.biUnion fun x => (minCovers r F).filter fun X => insert x P ⊆ X := by
        intro X hX
        simp only [mem_filter] at hX
        obtain ⟨x, hx⟩ := (mem_minCovers.1 hX.1).2.1 S hS
        rw [mem_inter] at hx
        simp only [mem_biUnion, mem_filter]
        exact ⟨x, hx.1, hX.1, insert_subset hx.2 hX.2⟩
      refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (r ^ k) ?_).trans ?_)
      · intro x hx
        refine ih _ ?_
        rw [card_insert_of_notMem fun h => (notMem_empty x) (hSP ▸ mem_inter.2 ⟨hx, h⟩)]
        omega
      · rw [hF S hS, pow_succ, mul_comm]

lemma card_minCovers (hF : ∀ S ∈ F, S.card = r) : (minCovers r F).card ≤ r ^ r := by
  simpa using card_minCovers_above hF r ∅ (by simp)

lemma card_support_minCovers (hF : ∀ S ∈ F, S.card = r) :
    ((minCovers r F).biUnion id).card ≤ r ^ (r + 1) :=
  (card_biUnion_le_card_mul _ _ r fun _ hX => (mem_minCovers.1 hX).1).trans
    (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (card_minCovers hF))

lemma Admissible.isCover {S : Finset V} (hF : Admissible r F) (hS : S ∈ F) : IsCover F S :=
  fun T hT => hF.intersecting T hT S hS

lemma Admissible.mem_of_cover {S : Finset V} (hF : Admissible r F) (hS : S.card = r)
    (hc : IsCover F S) : S ∈ F := by
  by_contra h
  obtain ⟨A, hA, hAS⟩ := hF.maximal S hS h
  exact (hc A hA).ne_empty hAS

/-- The counting argument of the source. -/
lemma Admissible.card_le (hF : Admissible r F) (hr : 1 ≤ r) (y : V) :
    F.card ≤ (Fintype.card V - r + 1) * degree F y + r ^ r := by
  classical
  have h2 : (F.filter fun S => S ∈ minCovers r F).card ≤ r ^ r :=
    (card_le_card fun S hS => (mem_filter.1 hS).2).trans (card_minCovers hF.uniform)
  have hx : ∀ S, ∃ x, S ∈ F → S ∉ minCovers r F → x ∈ S ∧ IsCover F (S.erase x) := by
    intro S
    by_cases h : S ∈ F ∧ S ∉ minCovers r F
    · have h' := h.2
      rw [mem_minCovers] at h'
      push Not at h'
      obtain ⟨Y, hY, hc⟩ := h' (hF.uniform S h.1).le (hF.isCover h.1)
      obtain ⟨x, hxS, hxY⟩ := exists_of_ssubset hY
      exact ⟨x, fun _ _ => ⟨hxS, hc.mono (subset_erase.2 ⟨hY.1, hxY⟩)⟩⟩
    · exact ⟨y, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose x hx using hx
  let f (S : Finset V) : Finset V := if y ∈ S then S else insert y (S.erase (x S))
  have h1 : (F.filter fun S => S ∉ minCovers r F).card
      ≤ (Fintype.card V - r + 1) * (F.filter fun S => y ∈ S).card := by
    refine card_le_mul_card_image_of_maps_to (f := f) ?_ _ ?_
    · intro S hS
      rw [mem_filter] at hS
      by_cases hy : y ∈ S
      · simp [f, hy, hS.1]
      · obtain ⟨hxS, hc⟩ := hx S hS.1 hS.2
        simp only [f, hy, ite_false, mem_filter, mem_insert_self, and_true]
        refine hF.mem_of_cover ?_ (hc.mono (subset_insert _ _))
        rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)), card_erase_of_mem hxS,
          hF.uniform S hS.1]
        omega
    · intro G hG
      rw [mem_filter] at hG
      have hGc := hF.uniform G hG.1
      have hG' : (G.erase y).card = r - 1 := by rw [card_erase_of_mem hG.2, hGc]
      have := card_ext_one (G.erase y)
      refine le_trans (card_le_card ?_) (this.le.trans (by omega))
      intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      obtain ⟨⟨hSF, -⟩, rfl⟩ := hS
      refine ⟨?_, by rw [hG', hF.uniform S hSF]; omega⟩
      by_cases hy : y ∈ S
      · simp only [f, hy, ite_true]; exact erase_subset _ _
      · simp only [f, hy, ite_false]
        rw [erase_insert (fun h => hy (mem_of_mem_erase h))]
        exact erase_subset _ _
  rw [← card_filter_add_card_filter_not (s := F) (fun S => S ∈ minCovers r F), add_comm]
  exact Nat.add_le_add h1 h2

lemma maxDegree_le_card (F : Finset (Finset V)) : maxDegree F ≤ F.card :=
  Finset.sup_le fun _ _ => card_filter_le _ _

lemma Admissible.maxDegree_le [Nonempty V] (hF : Admissible r F) (hr : 1 ≤ r) :
    maxDegree F ≤ (Fintype.card V - r + 1) * minDegree F + r ^ r := by
  obtain ⟨y, hy⟩ := exists_minDegree F
  exact hy ▸ (maxDegree_le_card F).trans (hF.card_le hr y)

/-- `R(F) ≤ n - r + 1 + r^r/δ`. -/
lemma Admissible.ratio_le [Nonempty V] (hF : Admissible r F) (hr : 1 ≤ r) {n : ℕ}
    (hV : Fintype.card V = n) (hn : r ≤ n) :
    ratio F ≤ (n : ℝ) - r + 1 + (r : ℝ) ^ r / minDegree F := by
  have h3 : (0 : ℝ) < minDegree F := by exact_mod_cast hF.minDegree_pos
  have h := hF.maxDegree_le hr
  rw [hV] at h
  have h' : (maxDegree F : ℝ) ≤ ((n : ℝ) - r + 1) * minDegree F + (r : ℝ) ^ r := by
    rw [← Nat.cast_sub hn]; exact_mod_cast h
  unfold ratio
  rw [div_le_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
  exact h'

lemma isGreatest_M_aux {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    IsGreatest (ratios n r) (M n r) := by
  have : (ratios n r).Nonempty :=
    ⟨_, ratio_mem (Fintype.card_fin n) (star_admissible hr (by simpa using hn) ⟨0, by omega⟩)⟩
  exact ⟨this.csSup_mem (ratios_finite n r), fun x hx =>
    le_csSup (ratios_finite n r).bddAbove hx⟩

/-- A maximizing family. -/
lemma exists_max {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    ∃ F : Finset (Finset (Fin n)), Admissible r F ∧ ratio F = M n r :=
  (isGreatest_M_aux hr hn).1

lemma M_le_aux {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    M n r ≤ ((n : ℝ) - r + 1) + (r : ℝ) ^ r := by
  obtain ⟨F, hF, h⟩ := exists_max hr hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← h]
  refine (hF.ratio_le (by omega) (Fintype.card_fin n) (by omega)).trans ?_
  have h3 : (1 : ℝ) ≤ minDegree F := by exact_mod_cast hF.minDegree_pos
  gcongr
  exact div_le_self (by positivity) h3

lemma M_le_choose {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) : M n r ≤ n.choose r := by
  obtain ⟨F, hF, h⟩ := exists_max hr hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← h]
  have h3 : (1 : ℝ) ≤ minDegree F := by exact_mod_cast hF.minDegree_pos
  have h4 : F.card ≤ n.choose r := by
    have : F ⊆ powersetCard r univ := fun S hS => mem_powersetCard.2 ⟨subset_univ _, hF.uniform S hS⟩
    simpa using card_le_card this
  refine (div_le_self (by positivity) h3).trans ?_
  exact_mod_cast (maxDegree_le_card F).trans h4

end DegreeRatio
