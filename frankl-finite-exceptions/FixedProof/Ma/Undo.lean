module

public import FixedProof.Ma.Shift
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Ma, arXiv:2612.29659, Lemma 3.2 (2): undoing a shift that led to a model. Adapted from
earlier work on this problem (LargeT.Undo), whose first five lemmas come from
earlier work on this problem (LastStretch.Unshift). New here: `t = 1` and `r d = n` are allowed. As in Ma's
proof the remaining sets are model members without `x` and `y`, which have one more point outside the block. -/
open Finset
namespace Ma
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

/-- a property kept by single exchanges holds for all sets of the same size -/
theorem walk {α : Type*} [DecidableEq α] {W : Finset α} {k : ℕ} {p : Finset α → Prop}
    (hp : ∀ S ⊆ W, ∀ S' ⊆ W, S.card = k → S'.card = k → (S ∪ S').card ≤ k + 1 → p S → p S') :
    ∀ N : ℕ, ∀ S ⊆ W, ∀ S' ⊆ W, S.card = k → S'.card = k → (S' \ S).card = N → p S → p S' := by
  intro N
  induction N with
  | zero =>
    intro S _ S' _ h1 h2 h3 h
    have : S' = S := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h3)) (by omega)
    rwa [this]
  | succ N ih =>
    intro S hS S' hS' h1 h2 h3 h
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (S' \ S).card by omega)
    have h4 : (S \ S').card = (S' \ S).card := by
      have e1 := card_sdiff_add_card_inter S S'
      have e2 := card_sdiff_add_card_inter S' S
      rw [inter_comm] at e2; omega
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (S \ S').card by omega)
    obtain ⟨b1, b2⟩ := mem_sdiff.mp hb
    obtain ⟨a1, a2⟩ := mem_sdiff.mp ha
    have c1 : (insert b (S.erase a)).card = k := by
      rw [card_insert_of_notMem (fun h => b2 (mem_of_mem_erase h)), card_erase_add_one a1, h1]
    have s1 : insert b (S.erase a) ⊆ W := insert_subset (hS' b1) ((erase_subset _ _).trans hS)
    refine ih _ s1 S' hS' c1 h2 ?_ (hp S hS _ s1 h1 c1 ?_ h)
    · have : S' \ insert b (S.erase a) = (S' \ S).erase b := by
        ext z; simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨h5, h6, h7⟩
          exact ⟨h6, h5, fun h8 => h7 (fun e => a2 (e ▸ h5)) h8⟩
        · rintro ⟨h5, h6, h7⟩
          exact ⟨h6, h5, fun _ h8 => h7 h8⟩
      rw [this, card_erase_of_mem hb, h3]; rfl
    · refine (card_le_card (?_ : _ ⊆ insert b S)).trans ((card_insert_le _ _).trans (by rw [h1]))
      exact union_subset (subset_insert _ _) (insert_subset_insert _ (erase_subset _ _))

/-- the exchangeable sets of the critical size all carry the same label -/
theorem same_label {K e : ℕ} {N R : PointSet n} {E : Family n} (hxy : x ≠ y) (hr : 3 ≤ r)
    (hNR : Disjoint N R) (hx : x ∉ N ∪ R) (hy : y ∉ N ∪ R) (hN : r * K ≤ N.card) (hR : R.card + 2 ≤ r * (e + 1)) (he : e + 1 ≤ R.card)
    (hu : UnionBound (r * K + R.card + 1) (fun _ : Fin r => E))
    (free : ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e + 1 → P ∪ Q ∈ E)
    (one : ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → insert x (P ∪ Q) ∈ E ∨ insert y (P ∪ Q) ∈ E) :
    ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → ∀ P' ⊆ N, ∀ Q' ⊆ R, P'.card = K → Q'.card = e →
      insert x (P ∪ Q) ∈ E → insert x (P' ∪ Q') ∈ E := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  have rK : (q + 2) * K = q * K + 2 * K := by ring
  have re : (q + 2) * (e + 1) = q * (e + 1) + 2 * e + 2 := by ring
  have qK : K ≤ q * K := Nat.le_mul_of_pos_left _ (by omega)
  have qe : e + 1 ≤ q * (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have clash : ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → ∀ P' ⊆ N, ∀ Q' ⊆ R, P'.card = K → Q'.card = e →
      Disjoint P P' → (R \ (Q ∪ Q')).card ≤ q * (e + 1) → insert x (P ∪ Q) ∈ E → insert y (P' ∪ Q') ∉ E := by
    intro P hP Q hQ cP cQ P' hP' Q' hQ' cP' cQ' hPP hQQ h1 h2
    have cPP : (P ∪ P').card = 2 * K := by rw [card_union_of_disjoint hPP, cP, cP']; ring
    obtain ⟨U, hU1, hU2, hU⟩ := exists_subsuperset_card_eq (union_subset hP hP') (show (P ∪ P').card ≤ (q + 2) * K by omega) (by omega)
    obtain ⟨Z, z1, z2⟩ := cover (d := K) (W := N) (by omega) (univ : Finset (Fin q)) (U \ (P ∪ P')) (sdiff_subset.trans hU2) (by
      rw [card_sdiff_of_subset hU1, card_univ, Fintype.card_fin]; omega)
    obtain ⟨Y, y1, y2⟩ := cover (d := e + 1) (W := R) he (univ : Finset (Fin q)) (R \ (Q ∪ Q')) sdiff_subset (by
      rwa [card_univ, Fintype.card_fin])
    have h3 : ∀ j : Fin q, ∃ X ∈ E, Z j ∪ Y j ⊆ X := fun j =>
      ⟨_, free (Z j) (z1 j).1 (Y j) (y1 j).1 (z1 j).2 (y1 j).2, subset_rfl⟩
    choose X hX hZX using h3
    let D : Fin (q + 2) → PointSet n := Fin.cons (insert x (P ∪ Q)) (Fin.cons (insert y (P' ∪ Q')) X)
    have hD : ∀ j, D j ∈ E := fun j => by
      refine Fin.cases ?_ (fun j => ?_) j
      · exact h1
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact h2
        · exact hX j
    have h4 := hu D hD
    have d0 : insert x (P ∪ Q) ⊆ univ.biUnion D := subset_biUnion_of_mem D (mem_univ 0)
    have d1 : insert y (P' ∪ Q') ⊆ univ.biUnion D := subset_biUnion_of_mem D (mem_univ (Fin.succ 0))
    have d2 : ∀ j : Fin q, Z j ∪ Y j ⊆ univ.biUnion D := fun j =>
      (hZX j).trans (subset_biUnion_of_mem D (mem_univ (Fin.succ (Fin.succ j))))
    have h5 : insert x (insert y (U ∪ R)) ⊆ univ.biUnion D := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact d0 (mem_insert_self _ _)
      rcases mem_insert.mp hz with rfl | hz
      · exact d1 (mem_insert_self _ _)
      rcases mem_union.mp hz with hz | hz
      · by_cases h6 : z ∈ P ∪ P'
        · rcases mem_union.mp h6 with h6 | h6
          · exact d0 (mem_insert_of_mem (mem_union_left _ h6))
          · exact d1 (mem_insert_of_mem (mem_union_left _ h6))
        · obtain ⟨j, _, h7⟩ := mem_biUnion.mp (z2 (mem_sdiff.mpr ⟨hz, h6⟩))
          exact d2 j (mem_union_left _ h7)
      · by_cases h6 : z ∈ Q ∪ Q'
        · rcases mem_union.mp h6 with h6 | h6
          · exact d0 (mem_insert_of_mem (mem_union_right _ h6))
          · exact d1 (mem_insert_of_mem (mem_union_right _ h6))
        · obtain ⟨j, _, h7⟩ := mem_biUnion.mp (y2 (mem_sdiff.mpr ⟨hz, h6⟩))
          exact d2 j (mem_union_right _ h7)
    have h6 := card_le_card h5
    have sub : U ∪ R ⊆ N ∪ R := union_subset_union_left hU2
    rw [card_insert_of_notMem (by
        rw [mem_insert]; exact fun e => e.elim hxy fun h => hx (sub h)),
      card_insert_of_notMem (fun h => hy (sub h)), card_union_of_disjoint (hNR.mono_left hU2), hU] at h6
    omega
  have link : ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → ∀ P' ⊆ N, ∀ Q' ⊆ R, P'.card = K → Q'.card = e →
      (P ∪ P').card ≤ K + 1 → (Q ∪ Q').card ≤ e + 1 → insert x (P ∪ Q) ∈ E → insert x (P' ∪ Q') ∈ E := by
    intro P hP Q hQ cP cQ P' hP' Q' hQ' cP' cQ' hPP hQQ h1
    have cP2 : (P ∪ P').card ≤ K + K := (card_union_le _ _).trans (by omega)
    obtain ⟨S, hS, cS⟩ := exists_subset_card_eq (show K ≤ (N \ (P ∪ P')).card by
      rw [card_sdiff_of_subset (union_subset hP hP')]; omega)
    have hSN := hS.trans sdiff_subset
    have dS : Disjoint S (P ∪ P') := disjoint_sdiff_self_left.mono_left hS
    obtain ⟨V, hV, cV, v1, v2⟩ : ∃ V ⊆ R, V.card = e ∧ (R \ (Q ∪ V)).card ≤ q * (e + 1) ∧ (R \ (V ∪ Q')).card ≤ q * (e + 1) := by
      have cc : (R \ (Q ∪ Q')).card = R.card - (Q ∪ Q').card := card_sdiff_of_subset (union_subset hQ hQ')
      by_cases h : e ≤ (R \ (Q ∪ Q')).card
      · obtain ⟨V, hV, cV⟩ := exists_subset_card_eq h
        have hVR := hV.trans sdiff_subset
        have dV : Disjoint V (Q ∪ Q') := disjoint_sdiff_self_left.mono_left hV
        refine ⟨V, hVR, cV, ?_, ?_⟩
        · rw [card_sdiff_of_subset (union_subset hQ hVR), card_union_of_disjoint (dV.mono_right subset_union_left).symm]; omega
        · rw [card_sdiff_of_subset (union_subset hVR hQ'), card_union_of_disjoint (dV.mono_right subset_union_right)]; omega
      · push Not at h
        obtain ⟨V, hV1, hV2, cV⟩ := exists_subsuperset_card_eq (sdiff_subset : R \ (Q ∪ Q') ⊆ R) h.le (by omega)
        refine ⟨V, hV2, cV, ?_, ?_⟩
        · refine (card_le_card (?_ : _ ⊆ (Q ∪ Q') \ Q)).trans ?_
          · intro z hz
            obtain ⟨g1, g2⟩ := mem_sdiff.mp hz
            rw [mem_union, not_or] at g2
            refine mem_sdiff.mpr ⟨?_, g2.1⟩
            by_contra g3; exact g2.2 (hV1 (mem_sdiff.mpr ⟨g1, g3⟩))
          · rw [card_sdiff_of_subset subset_union_left]; omega
        · refine (card_le_card (?_ : _ ⊆ (Q ∪ Q') \ Q')).trans ?_
          · intro z hz
            obtain ⟨g1, g2⟩ := mem_sdiff.mp hz
            rw [mem_union, not_or] at g2
            refine mem_sdiff.mpr ⟨?_, g2.2⟩
            by_contra g3; exact g2.1 (hV1 (mem_sdiff.mpr ⟨g1, g3⟩))
          · rw [card_sdiff_of_subset subset_union_right]; omega
    have h2 := (one S hSN V hV cS cV).resolve_right
      (clash P hP Q hQ cP cQ S hSN V hV cS cV (dS.mono_right subset_union_left).symm v1 h1)
    exact (one P' hP' Q' hQ' cP' cQ').resolve_right
      (clash S hSN V hV cS cV P' hP' Q' hQ' cP' cQ' (dS.mono_right subset_union_right) v2 h2)
  intro P hP Q hQ cP cQ P' hP' Q' hQ' cP' cQ' h
  have h1 := walk (W := N) (k := K) (p := fun P => insert x (P ∪ Q) ∈ E) (fun S hS S' hS' c1 c2 c3 h =>
    link S hS Q hQ c1 cQ S' hS' Q hQ c2 cQ c3 (by rw [union_self]; omega) h) _ P hP P' hP' cP cP' rfl h
  exact walk (W := R) (k := e) (p := fun Q => insert x (P' ∪ Q) ∈ E) (fun S hS S' hS' c1 c2 c3 h =>
    link P' hP' S hS cP' c1 P' hP' S' hS' cP' c2 (by rw [union_self]; omega) c3 h) _ Q hQ Q' hQ' cQ cQ' rfl h1

section
variable {A B P Q D : Prop}
private theorem p1 (ix : A ∧ B ↔ P) (iy : B ∨ A ↔ Q) (h : Q → P) : (A ↔ P) ∧ (B ↔ Q) := by tauto
private theorem p2 (ix : A ∧ B ↔ P) (iy : B ∨ A ↔ Q) (h : D → A) (h2 : Q → P ∨ D) (h1 : P → Q) : (A ↔ Q) ∧ (B ↔ P) := by tauto
private theorem p3 (ix : A ∧ B ↔ P) (iy : B ∨ A ↔ Q) (h : D → ¬ A) (h2 : Q → P ∨ D) (h1 : P → Q) : (A ↔ P) ∧ (B ↔ Q) := by tauto
end

/-- **Ma, Lemma 3.2 (2)** -/
theorem undo {K : ℕ} {M : PointSet n} {E : Family n} (hxy : x ≠ y) (hr : 3 ≤ r) (ht : 1 ≤ t) (hM : M.card = t + r * K)
    (hK : K + 1 ≤ d) (hdn : d + (t + r * K) + 1 ≤ n + K) (hrd : n ≤ r * d) (hu : UnionBound (n - t) (fun _ : Fin r => E))
    (hG : ∀ S : PointSet n, S.card = d → (S ∈ shift x y E ↔ (S ∩ M).card ≤ K)) :
    ∃ V : PointSet n, V ⊆ insert y M ∧ V.card = M.card ∧ ∀ S : PointSet n, S.card = d → (S ∈ E ↔ (S ∩ V).card ≤ K) := by
  have key : ∀ T : PointSet n, x ∉ T → y ∉ T → T.card + 1 = d →
      ((insert x T ∈ E ∧ insert y T ∈ E) ↔ (insert x T ∩ M).card ≤ K) ∧
      ((insert y T ∈ E ∨ insert x T ∈ E) ↔ (insert y T ∩ M).card ≤ K) := fun T hx hy hc =>
    ⟨by rw [← hG _ (by rw [card_insert_of_notMem hx, hc]), shift_x hx hy hxy],
     by rw [← hG _ (by rw [card_insert_of_notMem hy, hc]), shift_y hx hy hxy]⟩
  by_cases hbad : x ∈ M ∧ y ∉ M
  swap
  · refine ⟨M, subset_insert _ _, rfl, fun S hS => ?_⟩
    rcases three_cases x y S with h1 | ⟨T, hx, hy, h1⟩
    · rw [← hG S hS, shift_same h1 hxy]
    have hcT : T.card + 1 = d := by
      rcases h1 with rfl | rfl
      · rwa [card_insert_of_notMem hx] at hS
      · rwa [card_insert_of_notMem hy] at hS
    obtain ⟨ix, iy⟩ := key T hx hy hcT
    have hle : (insert x T ∩ M).card ≤ (insert y T ∩ M).card := by
      by_cases hxM : x ∈ M
      · have hyM : y ∈ M := by by_contra h; exact hbad ⟨hxM, h⟩
        rw [insert_inter_of_mem hxM, insert_inter_of_mem hyM, card_insert_of_notMem (fun h => hx (mem_inter.mp h).1),
          card_insert_of_notMem (fun h => hy (mem_inter.mp h).1)]
      · rw [insert_inter_of_notMem hxM]
        exact card_le_card (inter_subset_inter_right (subset_insert _ _))
    have h2 := p1 ix iy hle.trans
    rcases h1 with rfl | rfl
    · exact h2.1
    · exact h2.2
  obtain ⟨hxM, hyM⟩ := hbad
  have qx : ∀ T : PointSet n, x ∉ T → (insert x T ∩ M).card = (T ∩ M).card + 1 := fun T h => by
    rw [insert_inter_of_mem hxM, card_insert_of_notMem (fun h' => h (mem_inter.mp h').1)]
  have qy : ∀ T : PointSet n, (insert y T ∩ M).card = (T ∩ M).card := fun T => by rw [insert_inter_of_notMem hyM]
  have hMn : M.card + 1 ≤ n := by
    have := card_le_univ (insert y M); rw [card_insert_of_notMem hyM, Fintype.card_fin] at this; exact this
  set R := (insert y M)ᶜ with hRdef
  have cR : R.card = n - M.card - 1 := by
    rw [hRdef, card_compl, Fintype.card_fin, card_insert_of_notMem hyM]; omega
  have cN : (M.erase x).card = M.card - 1 := card_erase_of_mem hxM
  have hRM : ∀ {z}, z ∈ R ↔ z ≠ y ∧ z ∉ M := fun {z} => by rw [hRdef, mem_compl, mem_insert, not_or]
  -- the critical sets
  have split : ∀ T : PointSet n, x ∉ T → y ∉ T → T.card + 1 = d → (T ∩ M).card = K →
      T ∩ M ⊆ M.erase x ∧ T \ M ⊆ R ∧ (T \ M).card = d - 1 - K ∧ T = (T ∩ M) ∪ (T \ M) := fun T hx hy hc hq => by
    refine ⟨fun z hz => mem_erase.mpr ⟨fun e => hx (e ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩, fun z hz => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
      exact hRM.mpr ⟨fun e => hy (e ▸ h1), h2⟩
    · have := card_sdiff_add_card_inter T M; omega
    · rw [union_comm]; exact (sdiff_union_inter T M).symm
  have hdis : Disjoint (M.erase x) R := disjoint_left.mpr fun z h1 h2 => (hRM.mp h2).2 (mem_of_mem_erase h1)
  have hx' : x ∉ M.erase x ∪ R := fun h => by
    rcases mem_union.mp h with h | h
    · exact notMem_erase _ _ h
    · exact (hRM.mp h).2 hxM
  have hy' : y ∉ M.erase x ∪ R := fun h => by
    rcases mem_union.mp h with h | h
    · exact hyM (mem_of_mem_erase h)
    · exact (hRM.mp h).1 rfl
  have hrR : R.card + 2 ≤ r * (d - 1 - K + 1) := by
    obtain ⟨f, rfl⟩ : ∃ f, d = f + 1 + K := ⟨d - 1 - K, by omega⟩
    have : r * (f + 1 + K) = r * (f + 1) + r * K := by ring
    rw [show f + 1 + K - 1 - K = f by omega]; omega
  have crit : ∀ P ⊆ M.erase x, ∀ Q ⊆ R, P.card = K → Q.card = d - 1 - K →
      x ∉ P ∪ Q ∧ y ∉ P ∪ Q ∧ (P ∪ Q).card + 1 = d ∧ ((P ∪ Q) ∩ M).card = K := fun P hP Q hQ cP cQ => by
    have hs := union_subset_union hP hQ
    refine ⟨fun h => hx' (hs h), fun h => hy' (hs h), ?_, ?_⟩
    · rw [card_union_of_disjoint (hdis.mono hP hQ)]; omega
    · rw [union_inter_distrib_right, inter_eq_left.mpr (hP.trans (erase_subset _ _)),
        disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun z h1 h2 => (hRM.mp (hQ h1)).2 h2), union_empty, cP]
  have same := same_label (r := r) (E := E) (K := K) (e := d - 1 - K) hxy hr hdis hx' hy' (by omega) hrR (by omega)
    (by rwa [show r * K + R.card + 1 = n - t by omega]) (fun P hP Q hQ cP cQ => by
      have hs := union_subset_union hP hQ
      have h1 : x ∉ P ∪ Q := fun h => hx' (hs h)
      have h2 : y ∉ P ∪ Q := fun h => hy' (hs h)
      rw [← shift_same (F := E) (iff_of_false h1 h2) hxy, hG _ (by rw [card_union_of_disjoint (hdis.mono hP hQ)]; omega),
        union_inter_distrib_right, inter_eq_left.mpr (hP.trans (erase_subset _ _)),
        disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun z h1 h2 => (hRM.mp (hQ h1)).2 h2), union_empty, cP]) (fun P hP Q hQ cP cQ => by
      obtain ⟨g1, g2, g3, g4⟩ := crit P hP Q hQ cP cQ
      exact ((key _ g1 g2 g3).2.mpr (by rw [qy, g4])).symm)
  have cT : ∀ {z : Fin n} {T : PointSet n}, z ∉ T → (insert z T).card = d → T.card + 1 = d := fun h1 h2 => by
    rwa [card_insert_of_notMem h1] at h2
  by_cases H : ∃ T, x ∉ T ∧ y ∉ T ∧ T.card + 1 = d ∧ (T ∩ M).card = K ∧ insert x T ∈ E
  · obtain ⟨T, t1, t2, t3, t4, t5⟩ := H
    obtain ⟨s1, s2, s3, s4⟩ := split T t1 t2 t3 t4
    rw [s4] at t5
    have all : ∀ S, x ∉ S → y ∉ S → S.card + 1 = d → (S ∩ M).card = K → insert x S ∈ E := fun S u1 u2 u3 u4 => by
      obtain ⟨v1, v2, v3, v4⟩ := split S u1 u2 u3 u4
      rw [v4]; exact same _ s1 _ s2 t4 s3 _ v1 _ v2 u4 v3 t5
    have hyn : y ∉ M.erase x := fun e => hyM (mem_of_mem_erase e)
    refine ⟨insert y (M.erase x), insert_subset_insert _ (erase_subset _ _), by rw [card_insert_of_notMem hyn, card_erase_add_one hxM], fun S hS => ?_⟩
    have dis : ∀ T : PointSet n, x ∉ T → T ∩ M.erase x = T ∩ M := fun T h => by
      rw [inter_erase, erase_eq_of_notMem fun h' => h (mem_inter.mp h').1]
    have hxV : x ∉ insert y (M.erase x) := by
      rw [mem_insert]; exact fun e => e.elim hxy (notMem_erase _ _)
    have wx : ∀ T : PointSet n, x ∉ T → y ∉ T → (insert x T ∩ insert y (M.erase x)).card = (T ∩ M).card := fun T h1 h2 => by
      rw [insert_inter_of_notMem hxV, inter_insert_of_notMem h2, dis T h1]
    have wy : ∀ T : PointSet n, x ∉ T → y ∉ T → (insert y T ∩ insert y (M.erase x)).card = (T ∩ M).card + 1 := fun T h1 h2 => by
      rw [insert_inter_of_mem (mem_insert_self _ _), inter_insert_of_notMem h2, dis T h1,
        card_insert_of_notMem fun h => h2 (mem_inter.mp h).1]
    rcases three_cases x y S with h1 | ⟨T, hx, hy, h1⟩
    · rw [← shift_same h1 hxy, hG S hS]
      have : (S ∩ insert y (M.erase x)).card = (S ∩ M).card := by
        by_cases h : x ∈ S
        · rw [inter_insert_of_mem (h1.mp h), card_insert_of_notMem fun h' => hyn (mem_inter.mp h').2, inter_erase,
            card_erase_add_one (mem_inter.mpr ⟨h, hxM⟩)]
        · rw [inter_insert_of_notMem fun h' => h (h1.mpr h'), dis S h]
      rw [this]
    have hcT : T.card + 1 = d := by
      rcases h1 with rfl | rfl
      · exact cT hx hS
      · exact cT hy hS
    obtain ⟨ix, iy⟩ := key T hx hy hcT
    rw [qx T hx] at ix; rw [qy T] at iy
    have hall := all T hx hy hcT
    have m1 : (T ∩ M).card + 1 ≤ K → (T ∩ M).card ≤ K := fun h => by omega
    have m2 : (T ∩ M).card ≤ K → (T ∩ M).card + 1 ≤ K ∨ (T ∩ M).card = K := fun h => by omega
    have h2 := p2 ix iy hall m2 m1
    rcases h1 with rfl | rfl
    · rw [wx T hx hy]; exact h2.1
    · rw [wy T hx hy]; exact h2.2
  · push Not at H
    refine ⟨M, subset_insert _ _, rfl, fun S hS => ?_⟩
    rcases three_cases x y S with h1 | ⟨T, hx, hy, h1⟩
    · rw [← hG S hS, shift_same h1 hxy]
    have hcT : T.card + 1 = d := by
      rcases h1 with rfl | rfl
      · exact cT hx hS
      · exact cT hy hS
    obtain ⟨ix, iy⟩ := key T hx hy hcT
    rw [qx T hx] at ix; rw [qy T] at iy
    have hall := H T hx hy hcT
    have m1 : (T ∩ M).card + 1 ≤ K → (T ∩ M).card ≤ K := fun h => by omega
    have m2 : (T ∩ M).card ≤ K → (T ∩ M).card + 1 ≤ K ∨ (T ∩ M).card = K := fun h => by omega
    have h2 := p3 ix iy hall m2 m1
    rcases h1 with rfl | rfl
    · rw [qx T hx]; exact h2.1
    · rw [qy T]; exact h2.2

end Ma
