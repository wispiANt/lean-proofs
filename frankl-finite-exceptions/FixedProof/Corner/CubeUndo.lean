module

public import FixedProof.LargeT.Undo

@[expose] public section

/-! Lemma 20: undoing one shift for `r` different families at once. Adapted from `LargeT.Undo` (one family): the label of
the critical sets is the same in all rows, because two rows with different labels and `r - 2` further rows would cover
too much. -/
open Finset
namespace Corner
open LargeK LargeT
variable {r n d t : ℕ} {x y : Fin n} {S C : PointSet n}

/-- the exchangeable sets of the critical size all carry the same label -/
theorem same_label_all {K e : ℕ} {N R : PointSet n} {E : Fin r → Family n} (hxy : x ≠ y) (hr : 3 ≤ r)
    (hNR : Disjoint N R) (hx : x ∉ N ∪ R) (hy : y ∉ N ∪ R) (hN : r * K + 1 ≤ N.card) (hR : R.card ≤ r * e) (he : e ≤ R.card)
    (hu : UnionBound (r * K + R.card + 1) E)
    (one : ∀ i, ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → insert x (P ∪ Q) ∈ E i ∨ insert y (P ∪ Q) ∈ E i) :
    ∀ i k, ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → ∀ P' ⊆ N, ∀ Q' ⊆ R, P'.card = K → Q'.card = e →
      insert x (P ∪ Q) ∈ E i → insert x (P' ∪ Q') ∈ E k := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  have rK : (q + 2) * K = q * K + 2 * K := by ring
  have re : (q + 2) * e = q * e + 2 * e := by ring
  have qK : K ≤ q * K := Nat.le_mul_of_pos_left _ (by omega)
  have qe : e ≤ q * e := Nat.le_mul_of_pos_left _ (by omega)
  have clash : ∀ i k, i ≠ k → ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → ∀ P' ⊆ N, ∀ Q' ⊆ R, P'.card = K → Q'.card = e →
      Disjoint P P' → (R \ (Q ∪ Q')).card ≤ q * e → insert x (P ∪ Q) ∈ E i → insert y (P' ∪ Q') ∉ E k := by
    intro i k hik P hP Q hQ cP cQ P' hP' Q' hQ' cP' cQ' hPP hQQ h1 h2
    have cJ : ((univ.erase i).erase k).card = q := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hik.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; rfl
    have cPP : (P ∪ P').card = 2 * K := by rw [card_union_of_disjoint hPP, cP, cP']; ring
    obtain ⟨U, hU1, hU2, hU⟩ := exists_subsuperset_card_eq (union_subset hP hP') (show (P ∪ P').card ≤ (q + 2) * K by omega) (by omega)
    obtain ⟨Z, z1, z2⟩ := cover (d := K) (W := N) (by omega) ((univ.erase i).erase k) (U \ (P ∪ P')) (sdiff_subset.trans hU2) (by
      rw [card_sdiff_of_subset hU1, cJ]; omega)
    obtain ⟨Y, y1, y2⟩ := cover (d := e) (W := R) he ((univ.erase i).erase k) (R \ (Q ∪ Q')) sdiff_subset (by
      rwa [cJ])
    have h3 : ∀ j, ∃ X ∈ E j, Z j ∪ Y j ⊆ X := fun j => by
      rcases one j (Z j) (z1 j).1 (Y j) (y1 j).1 (z1 j).2 (y1 j).2 with h | h
      · exact ⟨_, h, subset_insert _ _⟩
      · exact ⟨_, h, subset_insert _ _⟩
    choose X hX hZX using h3
    let D : Fin (q + 2) → PointSet n := fun l => if l = i then insert x (P ∪ Q) else if l = k then insert y (P' ∪ Q') else X l
    have Di : D i = insert x (P ∪ Q) := by simp [D]
    have Dk : D k = insert y (P' ∪ Q') := by simp [D, hik.symm]
    have hD : ∀ j, D j ∈ E j := fun j => by
      by_cases e1 : j = i
      · subst e1; rw [Di]; exact h1
      by_cases e2 : j = k
      · subst e2; rw [Dk]; exact h2
      simp only [D, e1, e2, ite_false]; exact hX j
    have h4 := hu D hD
    have d0 : insert x (P ∪ Q) ⊆ univ.biUnion D := by rw [← Di]; exact subset_biUnion_of_mem D (mem_univ i)
    have d1 : insert y (P' ∪ Q') ⊆ univ.biUnion D := by rw [← Dk]; exact subset_biUnion_of_mem D (mem_univ k)
    have d2 : ∀ j ∈ (univ.erase i).erase k, Z j ∪ Y j ⊆ univ.biUnion D := fun j hj => by
      have e2 := (mem_erase.mp hj).1
      have e1 := (mem_erase.mp (mem_erase.mp hj).2).1
      have : D j = X j := by simp only [D, e1, e2, ite_false]
      exact (hZX j).trans (this ▸ subset_biUnion_of_mem D (mem_univ j))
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
        · obtain ⟨j, hj, h7⟩ := mem_biUnion.mp (z2 (mem_sdiff.mpr ⟨hz, h6⟩))
          exact d2 j hj (mem_union_left _ h7)
      · by_cases h6 : z ∈ Q ∪ Q'
        · rcases mem_union.mp h6 with h6 | h6
          · exact d0 (mem_insert_of_mem (mem_union_right _ h6))
          · exact d1 (mem_insert_of_mem (mem_union_right _ h6))
        · obtain ⟨j, hj, h7⟩ := mem_biUnion.mp (y2 (mem_sdiff.mpr ⟨hz, h6⟩))
          exact d2 j hj (mem_union_right _ h7)
    have h6 := card_le_card h5
    have sub : U ∪ R ⊆ N ∪ R := union_subset_union_left hU2
    rw [card_insert_of_notMem (by
        rw [mem_insert]; exact fun e => e.elim hxy fun h => hx (sub h)),
      card_insert_of_notMem (fun h => hy (sub h)), card_union_of_disjoint (hNR.mono_left hU2), hU] at h6
    omega
  have link : ∀ i k, ∀ P ⊆ N, ∀ Q ⊆ R, P.card = K → Q.card = e → ∀ P' ⊆ N, ∀ Q' ⊆ R, P'.card = K → Q'.card = e →
      (P ∪ P').card ≤ K + 1 → (Q ∪ Q').card ≤ e + 1 → insert x (P ∪ Q) ∈ E i → insert x (P' ∪ Q') ∈ E k := by
    intro i k P hP Q hQ cP cQ P' hP' Q' hQ' cP' cQ' hPP hQQ h1
    obtain ⟨j, hj⟩ : ∃ j, j ∉ ({i, k} : Finset (Fin (q + 2))) := by
      by_contra! hh
      have := card_le_card (show (univ : Finset (Fin (q + 2))) ⊆ {i, k} from fun j _ => hh j)
      rw [card_univ, Fintype.card_fin] at this
      have := card_le_two (a := i) (b := k)
      omega
    rw [mem_insert, mem_singleton, not_or] at hj
    obtain ⟨S, hS, cS⟩ := exists_subset_card_eq (show K ≤ (N \ (P ∪ P')).card by
      rw [card_sdiff_of_subset (union_subset hP hP')]; omega)
    have hSN := hS.trans sdiff_subset
    have dS : Disjoint S (P ∪ P') := disjoint_sdiff_self_left.mono_left hS
    obtain ⟨V, hV, cV, v1, v2⟩ : ∃ V ⊆ R, V.card = e ∧ (R \ (Q ∪ V)).card ≤ q * e ∧ (R \ (V ∪ Q')).card ≤ q * e := by
      have cc : (R \ (Q ∪ Q')).card = R.card - (Q ∪ Q').card := card_sdiff_of_subset (union_subset hQ hQ')
      by_cases h : e ≤ (R \ (Q ∪ Q')).card
      · obtain ⟨V, hV, cV⟩ := exists_subset_card_eq h
        have hVR := hV.trans sdiff_subset
        have dV : Disjoint V (Q ∪ Q') := disjoint_sdiff_self_left.mono_left hV
        refine ⟨V, hVR, cV, ?_, ?_⟩
        · rw [card_sdiff_of_subset (union_subset hQ hVR), card_union_of_disjoint (dV.mono_right subset_union_left).symm]; omega
        · rw [card_sdiff_of_subset (union_subset hVR hQ'), card_union_of_disjoint (dV.mono_right subset_union_right)]; omega
      · push Not at h
        obtain ⟨V, hV1, hV2, cV⟩ := exists_subsuperset_card_eq (sdiff_subset : R \ (Q ∪ Q') ⊆ R) h.le he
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
    have h2 := (one j S hSN V hV cS cV).resolve_right
      (clash i j (Ne.symm hj.1) P hP Q hQ cP cQ S hSN V hV cS cV (dS.mono_right subset_union_left).symm v1 h1)
    exact (one k P' hP' Q' hQ' cP' cQ').resolve_right
      (clash j k hj.2 S hSN V hV cS cV P' hP' Q' hQ' cP' cQ' (dS.mono_right subset_union_right) v2 h2)
  intro i k P hP Q hQ cP cQ P' hP' Q' hQ' cP' cQ' h
  have h1 := walk (W := N) (k := K) (p := fun P => insert x (P ∪ Q) ∈ E i) (fun S hS S' hS' c1 c2 c3 h =>
    link i i S hS Q hQ c1 cQ S' hS' Q hQ c2 cQ c3 (by rw [union_self]; omega) h) _ P hP P' hP' cP cP' rfl h
  have h2 := walk (W := R) (k := e) (p := fun Q => insert x (P' ∪ Q) ∈ E i) (fun S hS S' hS' c1 c2 c3 h =>
    link i i P' hP' S hS cP' c1 P' hP' S' hS' cP' c2 (by rw [union_self]; omega) c3 h) _ Q hQ Q' hQ' cQ cQ' rfl h1
  exact link i k P' hP' Q' hQ' cP' cQ' P' hP' Q' hQ' cP' cQ' (by rw [union_self]; omega) (by rw [union_self]; omega) h2

section
variable {A B P Q D : Prop}
private theorem p1 (ix : A ∧ B ↔ P) (iy : B ∨ A ↔ Q) (h : Q → P) : (A ↔ P) ∧ (B ↔ Q) := by tauto
private theorem p2 (ix : A ∧ B ↔ P) (iy : B ∨ A ↔ Q) (h : D → A) (h2 : Q → P ∨ D) (h1 : P → Q) : (A ↔ Q) ∧ (B ↔ P) := by tauto
private theorem p3 (ix : A ∧ B ↔ P) (iy : B ∨ A ↔ Q) (h : D → ¬ A) (h2 : Q → P ∨ D) (h1 : P → Q) : (A ↔ P) ∧ (B ↔ Q) := by tauto
end

/-- **Lemma 20** -/
theorem undo_all' {K : ℕ} {M : PointSet n} {E : Fin r → Family n} (hxy : x ≠ y) (hr : 3 ≤ r) (ht : 2 ≤ t) (hM : M.card = t + r * K)
    (hK : K + 1 ≤ d) (hdn : d + (t + r * K) ≤ n + K) (hrd : n + r ≤ r * d + t) (hu : UnionBound (n - t) E)
    (hG : ∀ i, ∀ S : PointSet n, S.card = d → (S ∈ shift x y (E i) ↔ (S ∩ M).card ≤ K)) :
    ∃ V : PointSet n, (V = M ∨ x ∈ M ∧ y ∉ M ∧ V = insert y (M.erase x)) ∧ ∀ i, ∀ S : PointSet n, S.card = d → (S ∈ E i ↔ (S ∩ V).card ≤ K) := by
  have key : ∀ i, ∀ T : PointSet n, x ∉ T → y ∉ T → T.card + 1 = d →
      ((insert x T ∈ E i ∧ insert y T ∈ E i) ↔ (insert x T ∩ M).card ≤ K) ∧
      ((insert y T ∈ E i ∨ insert x T ∈ E i) ↔ (insert y T ∩ M).card ≤ K) := fun i T hx hy hc =>
    ⟨by rw [← hG i _ (by rw [card_insert_of_notMem hx, hc]), shift_x hx hy hxy],
     by rw [← hG i _ (by rw [card_insert_of_notMem hy, hc]), shift_y hx hy hxy]⟩
  by_cases hbad : x ∈ M ∧ y ∉ M
  swap
  · refine ⟨M, Or.inl rfl, fun i S hS => ?_⟩
    rcases three_cases x y S with h1 | ⟨T, hx, hy, h1⟩
    · rw [← hG i S hS, shift_same h1 hxy]
    have hcT : T.card + 1 = d := by
      rcases h1 with rfl | rfl
      · rwa [card_insert_of_notMem hx] at hS
      · rwa [card_insert_of_notMem hy] at hS
    obtain ⟨ix, iy⟩ := key i T hx hy hcT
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
  have hrR : R.card ≤ r * (d - 1 - K) := by
    obtain ⟨f, rfl⟩ : ∃ f, d = f + 1 + K := ⟨d - 1 - K, by omega⟩
    have : r * (f + 1 + K) = r * f + r + r * K := by ring
    rw [show f + 1 + K - 1 - K = f by omega]; omega
  have crit : ∀ P ⊆ M.erase x, ∀ Q ⊆ R, P.card = K → Q.card = d - 1 - K →
      x ∉ P ∪ Q ∧ y ∉ P ∪ Q ∧ (P ∪ Q).card + 1 = d ∧ ((P ∪ Q) ∩ M).card = K := fun P hP Q hQ cP cQ => by
    have hs := union_subset_union hP hQ
    refine ⟨fun h => hx' (hs h), fun h => hy' (hs h), ?_, ?_⟩
    · rw [card_union_of_disjoint (hdis.mono hP hQ)]; omega
    · rw [union_inter_distrib_right, inter_eq_left.mpr (hP.trans (erase_subset _ _)),
        disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun z h1 h2 => (hRM.mp (hQ h1)).2 h2), union_empty, cP]
  have same := same_label_all (r := r) (E := E) (K := K) (e := d - 1 - K) hxy hr hdis hx' hy' (by omega) hrR (by omega)
    (by rwa [show r * K + R.card + 1 = n - t by omega]) (fun i P hP Q hQ cP cQ => by
      obtain ⟨g1, g2, g3, g4⟩ := crit P hP Q hQ cP cQ
      exact ((key i _ g1 g2 g3).2.mpr (by rw [qy, g4])).symm)
  have cT : ∀ {z : Fin n} {T : PointSet n}, z ∉ T → (insert z T).card = d → T.card + 1 = d := fun h1 h2 => by
    rwa [card_insert_of_notMem h1] at h2
  by_cases H : ∃ i, ∃ T, x ∉ T ∧ y ∉ T ∧ T.card + 1 = d ∧ (T ∩ M).card = K ∧ insert x T ∈ E i
  · obtain ⟨i₀, T, t1, t2, t3, t4, t5⟩ := H
    obtain ⟨s1, s2, s3, s4⟩ := split T t1 t2 t3 t4
    rw [s4] at t5
    have all : ∀ i, ∀ S, x ∉ S → y ∉ S → S.card + 1 = d → (S ∩ M).card = K → insert x S ∈ E i := fun i S u1 u2 u3 u4 => by
      obtain ⟨v1, v2, v3, v4⟩ := split S u1 u2 u3 u4
      rw [v4]; exact same i₀ i _ s1 _ s2 t4 s3 _ v1 _ v2 u4 v3 t5
    have hyn : y ∉ M.erase x := fun e => hyM (mem_of_mem_erase e)
    refine ⟨insert y (M.erase x), Or.inr ⟨hxM, hyM, rfl⟩, fun i S hS => ?_⟩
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
    · rw [← shift_same h1 hxy, hG i S hS]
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
    obtain ⟨ix, iy⟩ := key i T hx hy hcT
    rw [qx T hx] at ix; rw [qy T] at iy
    have hall := all i T hx hy hcT
    have m1 : (T ∩ M).card + 1 ≤ K → (T ∩ M).card ≤ K := fun h => by omega
    have m2 : (T ∩ M).card ≤ K → (T ∩ M).card + 1 ≤ K ∨ (T ∩ M).card = K := fun h => by omega
    have h2 := p2 ix iy hall m2 m1
    rcases h1 with rfl | rfl
    · rw [wx T hx hy]; exact h2.1
    · rw [wy T hx hy]; exact h2.2
  · push Not at H
    refine ⟨M, Or.inl rfl, fun i S hS => ?_⟩
    rcases three_cases x y S with h1 | ⟨T, hx, hy, h1⟩
    · rw [← hG i S hS, shift_same h1 hxy]
    have hcT : T.card + 1 = d := by
      rcases h1 with rfl | rfl
      · exact cT hx hS
      · exact cT hy hS
    obtain ⟨ix, iy⟩ := key i T hx hy hcT
    rw [qx T hx] at ix; rw [qy T] at iy
    have hall := H i T hx hy hcT
    have m1 : (T ∩ M).card + 1 ≤ K → (T ∩ M).card ≤ K := fun h => by omega
    have m2 : (T ∩ M).card ≤ K → (T ∩ M).card + 1 ≤ K ∨ (T ∩ M).card = K := fun h => by omega
    have h2 := p3 ix iy hall m2 m1
    rcases h1 with rfl | rfl
    · rw [qx T hx]; exact h2.1
    · rw [qy T]; exact h2.2

/-- Lemma 20 in the form of the shared interface -/
theorem undo_all {n d t K : ℕ} {x y : Fin n} {M : PointSet n} {E : Fin r → Family n} (hxy : x ≠ y) (hr : 3 ≤ r)
    (ht : 2 ≤ t) (hM : M.card = t + r * K) (hK : K + 1 ≤ d) (hdn : d + (t + r * K) ≤ n + K) (hrd : n + r ≤ r * d + t)
    (hu : UnionBound (n - t) E)
    (hG : ∀ i, ∀ S : PointSet n, S.card = d → (S ∈ shift x y (E i) ↔ (S ∩ M).card ≤ K)) :
    ∃ V : PointSet n, V.card = M.card ∧ ∀ i, ∀ S : PointSet n, S.card = d → (S ∈ E i ↔ (S ∩ V).card ≤ K) := by
  obtain ⟨V, h, hV⟩ := undo_all' hxy hr ht hM hK hdn hrd hu hG
  refine ⟨V, ?_, hV⟩
  rcases h with rfl | ⟨h1, h2, rfl⟩
  · rfl
  · rw [card_insert_of_notMem fun e => h2 (mem_of_mem_erase e), card_erase_add_one h1]

end Corner
