module

public import StarProof.LargeK.Shift
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card

@[expose] public section

open Finset
namespace StarProofLastStretch
open StarProofLargeK
variable {r n d t : ℕ} {x y : Fin n} {F : Family n} {S C : PointSet n}

theorem shift_same (h : x ∈ S ↔ y ∈ S) (hxy : x ≠ y) : S ∈ shift x y F ↔ S ∈ F := by
  constructor
  · intro hS
    obtain ⟨A, hA, he⟩ := mem_image.mp hS
    unfold step at he
    split at he
    · next hs =>
      exfalso
      rw [← he] at h
      simp [move, hxy] at h
    · rwa [← he]
  · intro hS
    exact step_stays hS fun hs => hs.2.1 (h.mp hs.1)

theorem shift_y (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    insert y S ∈ shift x y F ↔ insert y S ∈ F ∨ insert x S ∈ F := by
  have hm : move x y (insert x S) = insert y S := by unfold move; rw [erase_insert hx]
  constructor
  · intro hS
    obtain ⟨A, hA, he⟩ := mem_image.mp hS
    unfold step at he
    split at he
    · next hs =>
      right
      have : A = insert x S := by
        rw [← move_back hs.1 hs.2.1, he]; unfold move; rw [erase_insert hy]
      rwa [← this]
    · left; rwa [← he]
  · rintro (h | h)
    · exact step_stays h fun hs => hs.2.1 (mem_insert_self _ _)
    · rw [← hm]; exact moved_mem h (mem_insert_self _ _) (by simp [hxy.symm, hy])

theorem shift_x (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    insert x S ∈ shift x y F ↔ insert x S ∈ F ∧ insert y S ∈ F := by
  have hm : move x y (insert x S) = insert y S := by unfold move; rw [erase_insert hx]
  have hyn : y ∉ insert x S := by simp [hxy.symm, hy]
  constructor
  · intro hS
    obtain ⟨A, hA, he⟩ := mem_image.mp hS
    unfold step at he
    split at he
    · next hs => exact absurd (he ▸ (mem_insert_self y _ : y ∈ move x y A)) hyn
    · next hs =>
      subst he
      refine ⟨hA, ?_⟩
      by_contra hn
      exact hs ⟨mem_insert_self _ _, hyn, by rwa [hm]⟩
  · rintro ⟨h1, h2⟩
    exact step_stays h1 fun hs => hs.2.2 (by rwa [hm])

/-- Every set is one of: containing both or none of `x,y`; `S + x`; `S + y`. -/
theorem three_cases (x y : Fin n) (S : PointSet n) : (x ∈ S ↔ y ∈ S) ∨
    ∃ T, x ∉ T ∧ y ∉ T ∧ (S = insert x T ∨ S = insert y T) := by
  by_cases h : x ∈ S <;> by_cases h' : y ∈ S
  · exact Or.inl (iff_of_true h h')
  · exact Or.inr ⟨S.erase x, by simp, by simp [h'], Or.inl (insert_erase h).symm⟩
  · exact Or.inr ⟨S.erase y, by simp [h], by simp, Or.inr (insert_erase h').symm⟩
  · exact Or.inl (iff_of_false h h')

/-- covering by `d`-sets inside `W` -/
theorem cover {ι α : Type*} [DecidableEq ι] [DecidableEq α] {W : Finset α} (hd : d ≤ W.card) (J : Finset ι) :
    ∀ U ⊆ W, U.card ≤ J.card * d →
      ∃ Z : ι → Finset α, (∀ j, Z j ⊆ W ∧ (Z j).card = d) ∧ U ⊆ J.biUnion Z := by
  obtain ⟨Z0, h1, h2⟩ := exists_subset_card_eq hd
  induction J using Finset.induction_on with
  | empty =>
    intro U _ hU
    have : U = ∅ := card_eq_zero.mp (by simpa using hU)
    exact ⟨fun _ => Z0, fun _ => ⟨h1, h2⟩, by simp [this]⟩
  | @insert j J hj ih =>
    intro U hUW hU
    rw [card_insert_of_notMem hj, add_mul, one_mul] at hU
    obtain ⟨A, hAU, hA⟩ := exists_subset_card_eq (min_le_right d U.card)
    obtain ⟨B, hAB, hBW, hB⟩ := exists_subsuperset_card_eq (hAU.trans hUW) (hA.le.trans (min_le_left _ _)) hd
    obtain ⟨Z, z1, z2⟩ := ih (U \ A) (sdiff_subset.trans hUW) (by rw [card_sdiff_of_subset hAU, hA]; omega)
    refine ⟨Function.update Z j B, fun i => ?_, fun p hp => ?_⟩
    · by_cases h : i = j
      · subst h; simpa using ⟨hBW, hB⟩
      · simpa [h] using z1 i
    · by_cases hpA : p ∈ A
      · exact mem_biUnion.mpr ⟨j, mem_insert_self _ _, by simpa using hAB hpA⟩
      · obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp (z2 (mem_sdiff.mpr ⟨hp, hpA⟩))
        have : i ≠ j := by rintro rfl; exact hj hi
        exact mem_biUnion.mpr ⟨i, mem_insert_of_mem hi, by simpa [this] using hpi⟩

/-- one step: if all the shifted families consist of the `d`-sets disjoint from `C`, the old ones
consist of the `d`-sets disjoint from one common set `V` of the same size -/
theorem recover {G : Fin r → Family n} (hxy : x ≠ y) (hr : 3 ≤ r) (hd : 1 ≤ d) (ht : 1 ≤ t) (hC : C.card = t)
    (hn : 3*d + t + 1 ≤ n) (hrd : n ≤ r*d) (hu : UnionBound (n-t) G)
    (hG : ∀ i (S : PointSet n), S.card = d → (S ∈ shift x y (G i) ↔ Disjoint S C)) :
    ∃ V : PointSet n, V.card = t ∧ ∀ i (S : PointSet n), S.card = d → (S ∈ G i ↔ Disjoint S V) := by
  by_cases hxC : x ∈ C ∧ y ∉ C
  swap
  · refine ⟨C, hC, fun i S hS => ?_⟩
    rcases three_cases x y S with h1 | ⟨T, hx, hy, h1⟩
    · rw [← hG i S hS, shift_same h1 hxy]
    have hcT : T.card + 1 = d := by
      rcases h1 with rfl | rfl
      · rwa [card_insert_of_notMem hx] at hS
      · rwa [card_insert_of_notMem hy] at hS
    have ix := hG i (insert x T) (by rw [card_insert_of_notMem hx, hcT])
    have iy := hG i (insert y T) (by rw [card_insert_of_notMem hy, hcT])
    rw [shift_x hx hy hxy] at ix
    rw [shift_y hx hy hxy] at iy
    rw [disjoint_insert_left] at ix iy
    rcases h1 with rfl | rfl <;> rw [disjoint_insert_left] <;> tauto
  obtain ⟨hx, hy⟩ := hxC
  set W := (insert y C)ᶜ with hW
  have hWc : W.card = n - t - 1 := by
    rw [hW, card_compl, Fintype.card_fin, card_insert_of_notMem hy, hC]; omega
  have hWm : ∀ T : PointSet n, T ⊆ W ↔ y ∉ T ∧ Disjoint T C := by
    intro T
    constructor
    · intro h
      refine ⟨fun hyT => ?_, disjoint_left.mpr fun p hp hpC => ?_⟩
      · exact (mem_compl.mp (h hyT)) (mem_insert_self _ _)
      · exact (mem_compl.mp (h hp)) (mem_insert_of_mem hpC)
    · rintro ⟨h1, h2⟩ p hp
      refine mem_compl.mpr fun e => ?_
      rcases mem_insert.mp e with rfl | e
      · exact h1 hp
      · exact disjoint_left.mp h2 hp e
  have hxW : ∀ T ⊆ W, x ∉ T := fun T hT h => disjoint_left.mp ((hWm T).mp hT).2 h hx
  have hyW : ∀ T ⊆ W, y ∉ T := fun T hT => ((hWm T).mp hT).1
  have f1 : ∀ i, ∀ S ⊆ W, S.card = d → S ∈ G i := fun i S hS hc =>
    (shift_same (iff_of_false (hxW S hS) (hyW S hS)) hxy).mp ((hG i S hc).mpr ((hWm S).mp hS).2)
  have cx : ∀ T : PointSet n, x ∉ T → T.card = d-1 → (insert x T).card = d := fun T h1 h2 => by
    rw [card_insert_of_notMem h1]; omega
  have cy : ∀ T : PointSet n, y ∉ T → T.card = d-1 → (insert y T).card = d := fun T h1 h2 => by
    rw [card_insert_of_notMem h1]; omega
  have f2 : ∀ i, ∀ T ⊆ W, T.card = d-1 → insert y T ∈ G i ∨ insert x T ∈ G i := fun i T hT hc =>
    (shift_y (hxW T hT) (hyW T hT) hxy).mp ((hG i _ (cy T (hyW T hT) hc)).mpr
      (disjoint_insert_left.mpr ⟨hy, ((hWm T).mp hT).2⟩))
  have f3 : ∀ i, ∀ T ⊆ W, T.card = d-1 → insert x T ∈ G i → insert y T ∉ G i := fun i T hT hc h1 h2 => by
    have := (hG i _ (cx T (hxW T hT) hc)).mp ((shift_x (hxW T hT) (hyW T hT) hxy).mpr ⟨h1, h2⟩)
    exact (disjoint_insert_left.mp this).1 hx
  have clash : ∀ i l, i ≠ l → ∀ S ⊆ W, ∀ T ⊆ W, S.card = d-1 → T.card = d-1 → Disjoint S T →
      insert x S ∈ G i → insert y T ∉ G l := by
    intro i l hil S hS T hT hSc hTc hST h1 h2
    have hJ : ((univ : Finset (Fin r)) \ {i, l}).card = r - 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hil]
    have hrd2 : (r-2)*d + 2*d = r*d := by rw [← add_mul]; congr 1; omega
    obtain ⟨Z, z1, z2⟩ := cover (d := d) (W := W) (by omega) (univ \ {i, l}) (W \ (S ∪ T)) sdiff_subset (by
      rw [card_sdiff_of_subset (union_subset hS hT), card_union_of_disjoint hST, hJ]; omega)
    let X : Fin r → PointSet n := fun j => if j = i then insert x S else if j = l then insert y T else Z j
    have hXi : X i = insert x S := by simp [X]
    have hXl : X l = insert y T := by simp [X, hil.symm]
    have hX : ∀ j, X j ∈ G j := by
      intro j
      by_cases e1 : j = i
      · subst e1; rwa [hXi]
      by_cases e2 : j = l
      · subst e2; rwa [hXl]
      have : X j = Z j := by simp [X, e1, e2]
      rw [this]; exact f1 j _ (z1 j).1 (z1 j).2
    have h3 := hu X hX
    have h4 : insert x (insert y W) ⊆ univ.biUnion X := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact mem_biUnion.mpr ⟨i, mem_univ _, by rw [hXi]; exact mem_insert_self _ _⟩
      rcases mem_insert.mp hp with rfl | hp
      · exact mem_biUnion.mpr ⟨l, mem_univ _, by rw [hXl]; exact mem_insert_self _ _⟩
      by_cases hpS : p ∈ S
      · exact mem_biUnion.mpr ⟨i, mem_univ _, by rw [hXi]; exact mem_insert_of_mem hpS⟩
      by_cases hpT : p ∈ T
      · exact mem_biUnion.mpr ⟨l, mem_univ _, by rw [hXl]; exact mem_insert_of_mem hpT⟩
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (z2 (mem_sdiff.mpr ⟨hp, by simp [hpS, hpT]⟩))
      have hj2 := (mem_sdiff.mp hj).2
      simp only [mem_insert, mem_singleton, not_or] at hj2
      exact mem_biUnion.mpr ⟨j, mem_univ _, by simpa [X, hj2.1, hj2.2] using hpj⟩
    have h5 := card_le_card h4
    rw [card_insert_of_notMem (by
        rw [mem_insert]; exact fun e => e.elim hxy (hxW W Subset.rfl)),
      card_insert_of_notMem (hyW W Subset.rfl), hWc] at h5
    omega
  have third : ∀ S ⊆ W, ∀ T ⊆ W, S.card = d-1 → T.card = d-1 →
      ∃ U ⊆ W, U.card = d-1 ∧ Disjoint S U ∧ Disjoint U T := by
    intro S hS T hT hSc hTc
    have h1 : d - 1 ≤ (W \ (S ∪ T)).card := by
      rw [card_sdiff_of_subset (union_subset hS hT)]
      have := card_union_le S T; omega
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq h1
    refine ⟨U, hU.trans sdiff_subset, hUc, ?_, ?_⟩
    · exact disjoint_right.mpr fun p hp hpS => (mem_sdiff.mp (hU hp)).2 (mem_union_left _ hpS)
    · exact disjoint_left.mpr fun p hp hpT => (mem_sdiff.mp (hU hp)).2 (mem_union_right _ hpT)
  have sW : ∀ i (T : PointSet n), x ∉ T → y ∉ T → T.card = d-1 → (insert y T ∈ G i ∨ insert x T ∈ G i) → T ⊆ W := by
    intro i T h1 h2 h3 h4
    have := (hG i _ (cy T h2 h3)).mp ((shift_y h1 h2 hxy).mpr h4)
    exact (hWm T).mpr ⟨h2, (disjoint_insert_left.mp this).2⟩
  have cT : ∀ {z : Fin n} {T : PointSet n}, z ∉ T → (insert z T).card = d → T.card = d-1 := fun h1 h2 => by
    rw [card_insert_of_notMem h1] at h2; omega
  by_cases H : ∃ i, ∃ S ⊆ W, S.card = d-1 ∧ insert x S ∈ G i
  · obtain ⟨i, S, hS, hSc, hiS⟩ := H
    have step : ∀ i l, i ≠ l → ∀ S ⊆ W, ∀ T ⊆ W, S.card = d-1 → T.card = d-1 → Disjoint S T →
        insert x S ∈ G i → insert x T ∈ G l := fun i l hil S hS T hT hSc hTc hST h =>
      (f2 l T hT hTc).resolve_left (clash i l hil S hS T hT hSc hTc hST h)
    have : NeZero r := ⟨by omega⟩
    have sameI : ∀ T ⊆ W, T.card = d-1 → insert x T ∈ G i := by
      intro T hT hTc
      obtain ⟨U, u1, u2, u3, u4⟩ := third S hS T hT hSc hTc
      obtain ⟨l, hl⟩ : ∃ l : Fin r, l ≠ i := by
        have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
        exact exists_ne i
      exact step l i hl U u1 T hT u2 hTc u4 (step i l hl.symm S hS U u1 hSc u2 u3 hiS)
    have all : ∀ l, ∀ T ⊆ W, T.card = d-1 → insert x T ∈ G l := by
      intro l T hT hTc
      by_cases hl : i = l
      · subst hl; exact sameI T hT hTc
      obtain ⟨U, u1, u2, u3, u4⟩ := third S hS T hT hSc hTc
      exact step i l hl U u1 T hT u2 hTc u4 (sameI U u1 u2)
    have hyn : y ∉ C.erase x := fun e => hy (mem_of_mem_erase e)
    refine ⟨insert y (C.erase x), by rw [card_insert_of_notMem hyn, card_erase_add_one hx, hC], fun l A hA => ?_⟩
    have dis : ∀ T : PointSet n, x ∉ T → (Disjoint T (C.erase x) ↔ Disjoint T C) := by
      intro T hxT
      refine ⟨fun h => disjoint_left.mpr fun p hp hpC => ?_, fun h => h.mono_right (erase_subset _ _)⟩
      exact disjoint_left.mp h hp (mem_erase.mpr ⟨fun e => hxT (e ▸ hp), hpC⟩)
    rcases three_cases x y A with h1 | ⟨T, hxT, hyT, h1⟩
    · rw [← shift_same h1 hxy, hG l A hA, disjoint_insert_right]
      by_cases hxA : x ∈ A
      · exact iff_of_false (fun h => disjoint_left.mp h hxA hx) fun h => h.1 (h1.mp hxA)
      · rw [dis A hxA]; exact ⟨fun h => ⟨fun e => hxA (h1.mpr e), h⟩, fun h => h.2⟩
    rcases h1 with rfl | rfl
    · have hTc := cT hxT hA
      constructor
      · intro h
        have := sW l T hxT hyT hTc (Or.inr h)
        rw [disjoint_insert_left, disjoint_insert_right, dis T hxT]
        refine ⟨?_, hyT, ((hWm T).mp this).2⟩
        rw [mem_insert]; exact fun e => e.elim hxy (notMem_erase _ _)
      · intro h
        rw [disjoint_insert_left, disjoint_insert_right, dis T hxT] at h
        exact all l T ((hWm T).mpr ⟨hyT, h.2.2⟩) hTc
    · have hTc := cT hyT hA
      refine iff_of_false (fun h => ?_) fun h => disjoint_left.mp h (mem_insert_self _ _) (mem_insert_self _ _)
      have hT := sW l T hxT hyT hTc (Or.inl h)
      exact f3 l T hT hTc (all l T hT hTc) h
  · push Not at H
    refine ⟨C, hC, fun l A hA => ?_⟩
    rcases three_cases x y A with h1 | ⟨T, hxT, hyT, h1⟩
    · rw [← shift_same h1 hxy, hG l A hA]
    rcases h1 with rfl | rfl
    · have hTc := cT hxT hA
      refine iff_of_false (fun h => ?_) fun h => disjoint_left.mp h (mem_insert_self _ _) hx
      exact H l T (sW l T hxT hyT hTc (Or.inr h)) hTc h
    · have hTc := cT hyT hA
      constructor
      · intro h
        rw [disjoint_insert_left]
        exact ⟨hy, ((hWm T).mp (sW l T hxT hyT hTc (Or.inl h))).2⟩
      · intro h
        have hT := (hWm T).mpr ⟨hyT, (disjoint_insert_left.mp h).2⟩
        exact (f2 l T hT hTc).resolve_right (H l T hT hTc)

theorem keep {u : ℕ} {F G : Fin r → Family n} (h : Reachable F G) (hu : UnionBound u F)
    (hc : ∀ i, ∀ S ∈ F i, S.card = d) : UnionBound u G ∧ (∀ i, ∀ S ∈ G i, S.card = d) ∧
      ∀ i, (G i).card = (F i).card := by
  induction h with
  | refl => exact ⟨hu, hc, fun _ => rfl⟩
  | @next G x y _ hxy ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1.shift_all hxy, fun i S hS => ?_, fun i => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
      rw [card_step]; exact h2 i A hA
    · rw [← h3 i]; exact card_image_of_injOn (step_inj x y (G i))

theorem back {F G : Fin r → Family n} (h : Reachable F G) (hr : 3 ≤ r) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hn : 3*d + t + 1 ≤ n) (hrd : n ≤ r*d) (hu : UnionBound (n-t) F) (hc : ∀ i, ∀ S ∈ F i, S.card = d)
    (hC : C.card = t) (hG : ∀ i (S : PointSet n), S.card = d → (S ∈ G i ↔ Disjoint S C)) :
    ∃ V : PointSet n, V.card = t ∧ ∀ i (S : PointSet n), S.card = d → (S ∈ F i ↔ Disjoint S V) := by
  induction h generalizing C with
  | refl => exact ⟨C, hC, hG⟩
  | @next G x y h hxy ih =>
    obtain ⟨V, hV, h1⟩ := recover hxy.ne hr hd ht hC hn hrd (keep h hu hc).1 hG
    exact ih hV h1
end StarProofLastStretch
