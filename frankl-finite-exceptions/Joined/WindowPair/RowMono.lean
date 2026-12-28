module

public import Joined.WindowHomogeneous.PathMono
public import Joined.WindowPair.Cut
public import Joined.WindowPair.StartSlots

@[expose] public section

/-! Along the path the rows only make left shifts, so a shifted test that has failed stays
failed. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous
open scoped BigOperators Topology

variable {d k N : ℕ} {l u : ℝ} {v : Fin N → ℝ} {f : Finset (Fin N) → ℝ} {J : Finset (Fin d)}

theorem moved_change {δ : ℝ} {w : ℝ × ℝ} (h : EdgeGood u δ w) {s s' : ℝ} (hs : |s| ≤ u)
    (hs' : |s'| ≤ u) (hle : s ≤ s') : (Moved w s ↔ Moved w s') ∨
      (0 < δ ∧ ¬Moved w s ∧ Moved w s') ∨ (δ < 0 ∧ Moved w s ∧ ¬Moved w s') := by
  have h₀ := abs_le.mp hs
  have h₁ := abs_le.mp hs'
  rcases h with h|⟨h,h₂,h₃⟩|⟨h,h₂,h₃⟩
  · rw [h]; exact Or.inl (iff_of_false (not_moved_noMark hs) (not_moved_noMark hs'))
  · obtain ⟨a,b⟩ := w
    simp only at h₂ h₃; subst h₃
    rw [moved_pos hs h₂.1,moved_pos hs' h₂.1]
    by_cases c : a < s
    · exact Or.inl (iff_of_true c (c.trans_le hle))
    · by_cases c' : a < s'
      · exact Or.inr (Or.inl ⟨h,c,c'⟩)
      · exact Or.inl (iff_of_false c c')
  · obtain ⟨a,b⟩ := w
    simp only at h₂ h₃; subst h₂
    have e : (u+1,b) = (u+1,-(-b)) := by rw [neg_neg]
    have g₀ := moved_neg hs (a := -b) (by linarith [h₃.1])
    have g₁ := moved_neg hs' (a := -b) (by linarith [h₃.1])
    rw [← e] at g₀ g₁
    by_cases c : -b < s
    · exact Or.inl (iff_of_false (g₀.mpr c) (g₁.mpr (c.trans_le hle)))
    · by_cases c' : -b < s'
      · exact Or.inr (Or.inr ⟨h,not_not.mp (mt g₀.mp c),g₁.mpr c'⟩)
      · exact Or.inl (iff_of_true (not_not.mp (mt g₀.mp c)) (not_not.mp (mt g₁.mp c')))

theorem letterRow_card {S : Finset (PPos d k)} {p : J → PPos d k} (hp : Function.Injective p)
    (hpS : ∀ i, p i ∈ S) (hS : ∀ (i : J) x, slotPos (i,x) ∈ S → slotPos (i,x) ∈ univ.image p)
    (e : PPos d k ≃ Fin N) (x : J → Fin 3) : (letterRow S p e x).card = S.card := by
  unfold letterRow slotRead
  rw [card_union_of_disjoint,card_map,card_image_of_injective,card_univ,card_sdiff_of_subset,
    card_image_of_injective _ hp,card_univ]
  · have := card_le_card (show univ.image p ⊆ S from fun q hq => by
      obtain ⟨i,-,rfl⟩ := mem_image.mp hq; exact hpS i)
    rw [card_image_of_injective _ hp,card_univ] at this
    omega
  · intro q hq; obtain ⟨i,-,rfl⟩ := mem_image.mp hq; exact hpS i
  · intro i j h
    exact congrArg Prod.fst (slotPos.injective (e.injective h))
  · refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hz
    obtain ⟨i,-,hi⟩ := mem_image.mp hz'
    have : slotPos (i,x i) = q := e.injective hi
    exact (mem_sdiff.mp hq).2 (this ▸ hS i (x i) (this ▸ (mem_sdiff.mp hq).1))

/-- Smaller labels in the slots do not increase a shifted test. -/
theorem letterRow_shift {S : Finset (PPos d k)} {p : J → PPos d k} (hp : Function.Injective p)
    (hpS : ∀ i, p i ∈ S) (hS : ∀ (i : J) x, slotPos (i,x) ∈ S → slotPos (i,x) ∈ univ.image p)
    (hc : S.card = d) (hf : ShiftUp d v f) (e : PPos d k ≃ Fin N) (x x' : J → Fin 3)
    (h : ∀ i, x' i ≠ x i → v (e (slotPos (i,x' i))) < v (e (slotPos (i,x i)))) :
    f (letterRow S p e x') ≤ f (letterRow S p e x) := by
  have key (K : Finset J) :
      f (letterRow S p e fun i => if i ∈ K then x' i else x i) ≤ f (letterRow S p e x) := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert i K hi ih =>
      refine le_trans ?_ ih
      by_cases hx : x' i = x i
      · refine le_of_eq (congrArg f (congrArg (letterRow S p e) ?_))
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi,hx]
        · simp [hj]
      set y := fun j => if j ∈ K then x' j else x j with hy
      set y' := fun j => if j ∈ insert i K then x' j else x j with hy'
      have a₁ : y i = x i := by simp [hy,hi]
      have a₂ : y' i = x' i := by simp [hy']
      have a₃ {j : J} (hj : j ≠ i) : y' j = y j := by simp [hy,hy',hj]
      have inj {j j' : J} {a b : Fin 3} (h : e (slotPos (j,a)) = e (slotPos (j',b))) :
          j = j' ∧ a = b := Prod.mk.inj (slotPos.injective (e.injective h))
      have off (j : J) (a : Fin 3) : e (slotPos (j,a)) ∉ (S \ univ.image p).map e.toEmbedding := by
        intro hm
        rw [mem_map_equiv,Equiv.symm_apply_apply] at hm
        exact (mem_sdiff.mp hm).2 (hS j a (mem_sdiff.mp hm).1)
      have mem (z : J → Fin 3) (j : J) : e (slotPos (j,z j)) ∈ letterRow S p e z :=
        mem_union_right _ (mem_image_of_mem _ (mem_univ j))
      have n₁ : e (slotPos (i,x i)) ∉ letterRow S p e y' := by
        intro hm
        rcases mem_union.mp hm with hm|hm
        · exact off _ _ hm
        · obtain ⟨j,-,hj⟩ := mem_image.mp hm
          obtain ⟨rfl,hj⟩ := inj hj
          exact hx (a₂.symm.trans hj)
      have hU : letterRow S p e y =
          insert (e (slotPos (i,x i))) ((letterRow S p e y').erase (e (slotPos (i,x' i)))) := by
        ext z
        simp only [mem_insert,mem_erase]
        constructor
        · intro hz
          rcases mem_union.mp hz with hz|hz
          · exact Or.inr ⟨fun h => off _ _ (h ▸ hz),mem_union_left _ hz⟩
          · obtain ⟨j,-,rfl⟩ := mem_image.mp hz
            by_cases hj : j = i
            · left; rw [hj,a₁]
            · exact Or.inr ⟨fun h => hj (inj h).1,by rw [← a₃ hj]; exact mem y' j⟩
        · rintro (rfl|⟨hz,hz'⟩)
          · rw [← a₁]; exact mem y i
          · rcases mem_union.mp hz' with hz'|hz'
            · exact mem_union_left _ hz'
            · obtain ⟨j,-,rfl⟩ := mem_image.mp hz'
              have hj : j ≠ i := by rintro rfl; exact hz (by rw [a₂])
              rw [a₃ hj]; exact mem y j
      rw [hU]
      refine hf _ (by rw [letterRow_card hp hpS hS,hc]) _ ?_ _ n₁ (h i hx)
      rw [← a₂]; exact mem y' i
  simpa using key univ

theorem path_letters {S : Finset (PPos d k)} {p q : J → PPos d k} {a b : Fin 3}
    (hp : Function.Injective p) (hpS : ∀ i, p i ∈ S) (ea : ∀ i, p i = slotPos (i,a))
    (eb : ∀ i, q i = slotPos (i,b)) (e : PPos d k ≃ Fin N) (x : J → ℝ × ℝ) (s : ℝ) :
    pathAt S p q e x s = letterRow S p e fun i => if Moved (x i) s then b else a := by
  rw [pathAt_read hp hpS]
  unfold letterRow
  congr 1; funext i
  by_cases h : Moved (x i) s
  · simp only [h,if_true,eb]
  · simp only [h,if_false,ea]

variable {x : PState d k N l}

/-- The test `f` is monotone along the row `A`. -/
theorem StateGood.monoA (h : StateGood v u x) (hf : ShiftUp d v f) {s s' : ℝ} (hs : |s| ≤ u)
    (hs' : |s'| ≤ u) (hle : s ≤ s') : f (stateA x s') ≤ f (stateA x s) := by
  unfold stateA
  rw [path_letters (p := aPos) (q := bPos) pairPos.inja pairPos.ha (a := 0) (b := 1) (fun _ => rfl) fun _ => rfl,
    path_letters (p := aPos) (q := bPos) pairPos.inja pairPos.ha (a := 0) (b := 1) (fun _ => rfl) fun _ => rfl]
  refine letterRow_shift pairPos.inja pairPos.ha slots_rowA card_rowA hf _ _ _ fun i hi => ?_
  rcases moved_change (h i).1 hs hs' hle with c|⟨c,c₁,c₂⟩|⟨c,c₁,c₂⟩
  · exact absurd (by simp only [c]) hi
  · simp only [c₁,c₂,if_true,if_false,slotPos_a,slotPos_b]; linarith
  · simp only [c₁,c₂,if_true,if_false,slotPos_a,slotPos_b]; linarith

theorem StateGood.excl (h : StateGood v u x) {s z : ℝ} (hs : |s| ≤ u) (hz : |z| ≤ u) (i) :
    ¬(Moved (x.2 i).1 s ∧ Moved (x.2 i).2 z) := by
  rintro ⟨a₁,a₂⟩
  rcases (h i).2.2 with h₀|h₀
  · exact not_moved_noMark hs (h₀ ▸ a₁)
  · exact not_moved_noMark hz (h₀ ▸ a₂)

theorem StateGood.rowB_letters (h : StateGood v u x) {s z : ℝ} (hs : |s| ≤ u) (hz : |z| ≤ u) :
    stateB x s z = letterRow (rowB d k) bPos x.1.2 fun i =>
      if Moved (x.2 i).1 s then 0 else if Moved (x.2 i).2 z then 2 else 1 := by
  unfold stateB
  rw [pathMid_read pairPos.injb pairPos.hb _ _ (h.excl hs hz)]
  unfold letterRow
  congr 1; funext i
  by_cases h₁ : Moved (x.2 i).1 s
  · simp only [h₁,if_true]; rfl
  · by_cases h₂ : Moved (x.2 i).2 z
    · simp only [h₁,h₂,if_true,if_false]; rfl
    · simp only [h₁,h₂,if_false]; rfl

/-- The test `f` is monotone along the row `B` started at `s`. -/
theorem StateGood.monoB (h : StateGood v u x) (hf : ShiftUp d v f) {s z z' : ℝ} (hs : |s| ≤ u)
    (hz : |z| ≤ u) (hz' : |z'| ≤ u) (hle : z ≤ z') : f (stateB x s z') ≤ f (stateB x s z) := by
  rw [h.rowB_letters hs hz,h.rowB_letters hs hz']
  refine letterRow_shift pairPos.injb pairPos.hb slots_rowB card_rowB hf _ _ _ fun i hi => ?_
  by_cases hm : Moved (x.2 i).1 s
  · exact absurd (by simp only [hm,if_true]) hi
  simp only [hm,if_false] at hi ⊢
  rcases moved_change (h i).2.1 hz hz' hle with c|⟨c,c₁,c₂⟩|⟨c,c₁,c₂⟩
  · exact absurd (by simp only [c]) hi
  · simp only [c₁,c₂,if_true,if_false,slotPos_b,slotPos_o]; linarith
  · simp only [c₁,c₂,if_true,if_false,slotPos_b,slotPos_o]; linarith

end WindowPair
