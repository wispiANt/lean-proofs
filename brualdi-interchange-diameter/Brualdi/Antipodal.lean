module

public import Brualdi.Rectangles
public import Brualdi.Counting

@[expose] public section

/-! For complementary boards the lower bound of one switch per four
cells is attained exactly when the signed board is a sum of its
alternating rectangles with nonnegative integral coefficients. -/

namespace BipartiteFeedback

variable {r c : ℕ}

private def signedBoard (A : Board r c) : Fin r → Fin c → ℤ :=
  fun i x => if A i x then 1 else -1

private def boardDelta (A B : Board r c) : Fin r → Fin c → ℤ :=
  fun i x => (if A i x then 1 else 0) - (if B i x then 1 else 0)

private lemma anti_delta {A B : Board r c} (anti : ∀ i x, A i x ≠ B i x) :
    boardDelta A B = signedBoard A := by
  funext i x
  have h := anti i x
  unfold boardDelta signedBoard
  revert h
  cases A i x <;> cases B i x <;> decide

private lemma anti_card {A B : Board r c} (anti : ∀ i x, A i x ≠ B i x) :
    (differences A B).card = r*c := by
  simp [differences, anti]

private lemma rect_card {i j : Fin r} {x y : Fin c} (hij : i ≠ j) (hxy : x ≠ y) :
    (rectCells i j x y).card = 4 := by
  simp [rectCells, hij, hij.symm, hxy]

private lemma delta_step {U : Board r c} (B : Board r c) {i j : Fin r} {x y : Fin c}
    (hij : i ≠ j) (hxy : x ≠ y)
    (hix : U i x = true) (hjx : U j x = false)
    (hjy : U j y = true) (hiy : U i y = false) :
    boardDelta U B = signRect i j x y + boardDelta (flipCells U (rectCells i j x y)) B := by
  funext a b
  by_cases hai : i = a
  · subst a
    by_cases hxb : x = b
    · subst b
      simp [boardDelta, signRect, signCell, flipCells, rectCells, hix, hij.symm, hxy.symm]
      omega
    by_cases hyb : y = b
    · subst b
      simp [boardDelta, signRect, signCell, flipCells, rectCells, hiy, hij.symm, hxy]
      omega
    simp [boardDelta, signRect, signCell, flipCells, rectCells, hxb, hyb, Ne.symm hxb, Ne.symm hyb]
  by_cases haj : j = a
  · subst a
    by_cases hxb : x = b
    · subst b
      simp [boardDelta, signRect, signCell, flipCells, rectCells, hjx, hij, hxy.symm]
      omega
    by_cases hyb : y = b
    · subst b
      simp [boardDelta, signRect, signCell, flipCells, rectCells, hjy, hij, hxy]
      omega
    simp [boardDelta, signRect, signCell, flipCells, rectCells, hxb, hyb, Ne.symm hxb, Ne.symm hyb]
  simp [boardDelta, signRect, signCell, flipCells, rectCells, hai, haj, Ne.symm hai, Ne.symm haj]

private lemma diff_subset (U B : Board r c) (S : Finset (Fin r × Fin c)) :
    differences U B ⊆ differences (flipCells U S) B ∪ S := by
  rintro ⟨i,x⟩ hi
  by_cases h : (i,x) ∈ S
  · exact Finset.mem_union_right _ h
  exact Finset.mem_union_left _ (by simpa [differences, flipCells, h] using hi)

private lemma diff_bound {U B : Board r c} {n : ℕ} (p : SwitchPath U B n) :
    (differences U B).card ≤ 4*n := by
  induction p with
  | refl => simp [differences]
  | @cons U B n i j x y hij hxy _ _ _ _ _ ih =>
    have h := (Finset.card_le_card (diff_subset U B (rectCells i j x y))).trans
      (Finset.card_union_le ..)
    rw [rect_card hij hxy] at h
    omega

/-- A path to the complementary board changes all cells and can change only four per step. -/
theorem antipodal_lower {r c : ℕ} {A B : Board r c}
    (anti : ∀ i x, A i x ≠ B i x) {n : ℕ} (p : SwitchPath A B n) : r*c ≤ 4*n := by
  rw [← anti_card anti]
  exact diff_bound p

/-- Equality forces each switch to use only cells still different from the target. -/
private lemma shortest_delta {A U B : Board r c} {n : ℕ}
    (p : SwitchPath U B n) (anti : ∀ i x, A i x ≠ B i x)
    (h : 4*n ≤ (differences U B).card) :
    boardDelta U B ∈ AddSubmonoid.closure (alternatingRects (signedBoard A)) := by
  induction p with
  | refl =>
    rw [show boardDelta _ _ = 0 from by funext i x; simp [boardDelta]]
    exact zero_mem _
  | @cons U B n i j x y hij hxy hix hjx hjy hiy tail ih =>
    let S := rectCells i j x y
    let F := flipCells U S
    have sub : differences U B ⊆ differences F B ∪ S := diff_subset U B S
    have cap : (differences F B).card ≤ 4*n := diff_bound tail
    have size : S.card = 4 := rect_card hij hxy
    have union := Finset.card_union_le (differences F B) S
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have kept (a b) (ha : (a,b) ∈ S) : A a b = U a b := by
      have ha' : (a,b) ∈ differences U B := by rw [eq]; exact Finset.mem_union_right _ ha
      have hu : U a b ≠ B a b := (Finset.mem_filter.mp ha').2
      have hA := anti a b
      revert hu hA
      cases U a b <;> cases A a b <;> cases B a b <;> decide
    rw [delta_step B hij hxy hix hjx hjy hiy]
    apply add_mem
    · apply AddSubmonoid.subset_closure
      refine ⟨i, j, x, y, ?_, ?_, ?_, ?_, rfl⟩
      · simp [signedBoard, kept i x (by simp [S, rectCells]), hix]
      · simp [signedBoard, kept i y (by simp [S, rectCells]), hiy]
      · simp [signedBoard, kept j x (by simp [S, rectCells]), hjx]
      · simp [signedBoard, kept j y (by simp [S, rectCells]), hjy]
    · have hh : 4*n ≤ (differences F B).card := by
        rw [eq] at h
        omega
      exact ih anti hh

private lemma alternating_bits {A : Board r c} {i j : Fin r} {x y : Fin c}
    (hix : signedBoard A i x = 1) (hiy : signedBoard A i y = -1)
    (hjx : signedBoard A j x = -1) (hjy : signedBoard A j y = 1) :
    i ≠ j ∧ x ≠ y ∧ A i x = true ∧ A j x = false ∧ A j y = true ∧ A i y = false := by
  have hij : i ≠ j := by intro he; subst j; omega
  have hxy : x ≠ y := by intro he; subst y; omega
  refine ⟨hij, hxy, ?_, ?_, ?_, ?_⟩
  · cases h : A i x <;> simp_all [signedBoard]
  · cases h : A j x <;> simp_all [signedBoard]
  · cases h : A j y <;> simp_all [signedBoard]
  · cases h : A i y <;> simp_all [signedBoard]

private lemma sign_consistent {A : Board r c} {D : Fin r → Fin c → ℤ}
    (h : D ∈ AddSubmonoid.closure (alternatingRects (signedBoard A))) :
    ∀ i x, (A i x = true → 0 ≤ D i x) ∧ (A i x = false → D i x ≤ 0) := by
  induction h using AddSubmonoid.closure_induction with
  | zero => simp
  | add X Y _ _ hX hY =>
    intro i x
    exact ⟨fun h => add_nonneg ((hX i x).1 h) ((hY i x).1 h),
      fun h => add_nonpos ((hX i x).2 h) ((hY i x).2 h)⟩
  | mem X hX =>
    obtain ⟨i,j,x,y,hix,hiy,hjx,hjy,rfl⟩ := hX
    obtain ⟨hij,hxy,a,b,c,d⟩ := alternating_bits hix hiy hjx hjy
    let F := flipCells A (rectCells i j x y)
    have eq : boardDelta A F = signRect i j x y := by
      rw [delta_step F hij hxy a b c d]
      have z : boardDelta F F = 0 := by funext u v; simp [boardDelta]
      exact (congrArg (signRect i j x y + ·) z).trans (add_zero _)
    rw [← eq]
    intro u v
    unfold boardDelta
    cases A u v <;> cases F u v <;> decide

private lemma diff_drop {U B : Board r c} {S : Finset (Fin r × Fin c)}
    (sub : S ⊆ differences U B) :
    (differences (flipCells U S) B).card + S.card = (differences U B).card := by
  have eq : differences (flipCells U S) B = differences U B \ S := by
    ext ⟨i,x⟩
    by_cases h : (i,x) ∈ S
    · have hu : U i x ≠ B i x := (Finset.mem_filter.mp (sub h)).2
      have heq : (!U i x) = B i x := by
        revert hu
        cases U i x <;> cases B i x <;> decide
      simp [differences, flipCells, h, heq]
    simp [differences, flipCells, h]
  rw [eq]
  exact Finset.card_sdiff_add_card_eq_card sub

/-- Every summand agrees in sign with the initial board, so the first rectangle
in the sum must still be legal on the current board. -/
private lemma closure_path {A B : Board r c} (anti : ∀ i x, A i x ≠ B i x)
    {D : Fin r → Fin c → ℤ}
    (h : D ∈ AddSubmonoid.closure (alternatingRects (signedBoard A))) :
    ∀ U : Board r c, boardDelta U B = D →
      ∃ n, SwitchPath U B n ∧ 4*n = (differences U B).card := by
  induction h using AddSubmonoid.closure_induction_left with
  | zero =>
    intro U he
    have hu : U = B := by
      funext i x
      have hd := congrFun (congrFun he i) x
      simp only [boardDelta, Pi.zero_apply] at hd
      revert hd
      cases U i x <;> cases B i x <;> simp
    subst U
    exact ⟨0, .refl B, by simp [differences]⟩
  | add_left X hX Y hY ih =>
    intro U he
    obtain ⟨i,j,x,y,hix,hiy,hjx,hjy,rfl⟩ := hX
    obtain ⟨hij,hxy,a,b,d,e⟩ := alternating_bits hix hiy hjx hjy
    have keep (u v) (hs : signRect i j x y u v = signedBoard A u v) :
        U u v = A u v := by
      have hd := congrFun (congrFun he u) v
      have hc := sign_consistent hY u v
      simp only [boardDelta, Pi.add_apply, hs, signedBoard] at hd
      revert hd hc
      cases A u v <;> cases U u v <;> cases B u v <;> simp <;> omega
    have ix := keep i x (by simp [signRect, signCell, hij.symm, hxy.symm, hix])
    have jx := keep j x (by simp [signRect, signCell, hij, hxy.symm, hjx])
    have jy := keep j y (by simp [signRect, signCell, hij, hxy, hjy])
    have iy := keep i y (by simp [signRect, signCell, hij.symm, hxy, hiy])
    have sub : rectCells i j x y ⊆ differences U B := by
      intro z hz
      simp only [rectCells, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        simp [differences, ix, jx, jy, iy, anti]
    rw [delta_step B hij hxy (ix.trans a) (jx.trans b) (jy.trans d) (iy.trans e)] at he
    obtain ⟨n, hn, hsize⟩ := ih _ (add_left_cancel he)
    refine ⟨n+1, .cons i j x y hij hxy (ix.trans a) (jx.trans b)
      (jy.trans d) (iy.trans e) hn, ?_⟩
    rw [← diff_drop sub, rect_card hij hxy, ← hsize]
    omega

/-- Complementary boards attain the quarter-area bound exactly when the signed
matrix belongs to the additive monoid generated by its alternating rectangles. -/
theorem antipodal_iff {r c : ℕ} (A B : Board r c)
    (anti : ∀ i x, A i x ≠ B i x) :
    (∃ n, SwitchPath A B n ∧ 4*n ≤ r*c) ↔
    (fun i x => if A i x then (1 : ℤ) else -1) ∈
      AddSubmonoid.closure (alternatingRects (fun i x => if A i x then (1 : ℤ) else -1)) := by
  change _ ↔ signedBoard A ∈ AddSubmonoid.closure (alternatingRects (signedBoard A))
  constructor
  · rintro ⟨n, p, hn⟩
    have h := shortest_delta p anti (by rwa [anti_card anti])
    rwa [anti_delta anti] at h
  · intro h
    obtain ⟨n, p, hn⟩ := closure_path anti h A (anti_delta anti)
    exact ⟨n, p, le_of_eq (hn.trans (anti_card anti))⟩

end BipartiteFeedback
