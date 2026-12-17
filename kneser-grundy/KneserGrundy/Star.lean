module

public import KneserGrundy.Definitions

public section
namespace KneserGrundy
open Finset

theorem star (n r : ℕ) (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    ∃ p : Fin ((n - 1).choose (r - 1)) → Vertex n r,
      Legal (graph n r) p ∧ Dominates (graph n r) p := by
  let x : Fin n := ⟨0, by omega⟩
  let T := powersetCard (r - 1) (univ.erase x)
  have hT : T.card = (n - 1).choose (r - 1) := by
    simp [T, card_erase_of_mem]
  let e := (equivFinOfCardEq hT).symm
  have hx (t : T) : x ∉ t.val := (subset_erase.mp (mem_powersetCard.mp t.property).1).2
  let f : T → Vertex n r := fun t => ⟨insert x t.val, by
    rw [card_insert_of_notMem (hx t), (mem_powersetCard.mp t.property).2]
    omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg (fun z : Vertex n r => z.val.erase x) hab
    exact Subtype.ext (by simpa [f, erase_insert, hx] using this)
  have hmem (i) : x ∈ (f (e i)).val := mem_insert_self ..
  have hi := hf.comp e.injective
  refine ⟨f ∘ e, ⟨hi, fun i => ⟨f (e i), Or.inl rfl, ?_⟩⟩, ?_⟩
  · intro j hj h
    rcases h with h | h
    · exact hj.ne (hi h)
    · exact disjoint_left.mp h.2 (hmem j) (hmem i)
  · intro w
    by_cases hw : x ∈ w.val
    · let t : T := ⟨w.val.erase x, mem_powersetCard.mpr
        ⟨erase_subset_erase _ (subset_univ _), by rw [card_erase_of_mem hw, w.property]⟩⟩
      refine ⟨e.symm t, Or.inl ?_⟩
      rw [Function.comp_apply, e.apply_symm_apply]
      exact Subtype.ext (insert_erase hw)
    · have hc : r - 1 ≤ ((univ.erase x) \ w.val).card := by
        rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ _, hw⟩),
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, w.property]
        omega
      obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hc
      let t : T := ⟨s, mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hsc⟩⟩
      refine ⟨e.symm t, Or.inr ?_⟩
      rw [Function.comp_apply, e.apply_symm_apply]
      refine ⟨fun h => hw (by rw [← h]; exact mem_insert_self ..), disjoint_left.mpr ?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hw
      · exact (mem_sdiff.mp (hs hy)).2

theorem bridge {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (attain : ∃ p : Fin m → V, Legal G p ∧ Dominates G p)
    (upper : ∀ {k : ℕ} (p : Fin k → V), Legal G p → k ≤ m) :
    IsGreatest {k : ℕ | ∃ p : Fin k → V, Legal G p} m ∧ grundy G = m := by
  obtain ⟨p, hp, hd⟩ := attain
  refine ⟨⟨⟨p, hp⟩, ?_⟩, IsGreatest.csSup_eq ⟨⟨p, hp, hd⟩, ?_⟩⟩
  · rintro _ ⟨q,hq⟩
    exact upper q hq
  · rintro _ ⟨q,hq,_⟩
    exact upper q hq


/-- An uncovered vertex extends a legal sequence by witnessing itself. -/
theorem maximum_dominates {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {p : Fin m → V} (hp : Legal G p)
    (hmax : ∀ q : Fin (m+1) → V, ¬Legal G q) : Dominates G p := by
  intro w
  by_contra! hw
  let q := Fin.snoc (α := fun _ => V) p w
  have hl : q (Fin.last m) = w := Fin.snoc_last ..
  have he (i : Fin m) : q i.castSucc = p i := Fin.snoc_castSucc ..
  have hf : ∀ i, ∃ z, Covers G (q i) z ∧ ∀ j < i, ¬Covers G (q j) z := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      refine ⟨w,Or.inl hl,?_⟩
      intro j
      induction j using Fin.lastCases with
      | last => exact fun h => (lt_irrefl _ h).elim
      | cast j => rw [he]; exact fun _ => hw j
    | cast i =>
      obtain ⟨z,hz,h⟩ := hp.2 i
      rw [he]
      refine ⟨z,hz,?_⟩
      intro j
      induction j using Fin.lastCases with
      | last => exact fun h' => (not_lt_of_ge (Fin.le_last _) h').elim
      | cast j => rw [he]; exact fun h' => h j (Fin.castSucc_lt_castSucc_iff.mp h')
  have hne : ∀ i j, i < j → q i ≠ q j := by
    intro i j hij h
    obtain ⟨z,hz,hprev⟩ := hf j
    exact hprev i hij (h.symm ▸ hz : Covers G (q i) z)
  exact hmax q ⟨fun i j h => le_antisymm (le_of_not_gt fun hji => hne j i hji h.symm)
    (le_of_not_gt fun hij => hne i j hij h),hf⟩

theorem invariant_of_maximum {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (h : IsGreatest {k : ℕ | ∃ p : Fin k → V, Legal G p} m) : grundy G = m := by
  obtain ⟨p,hp⟩ := h.1
  have hd := maximum_dominates hp (fun q hq => Nat.not_succ_le_self _ (h.2 ⟨q,hq⟩))
  exact (bridge ⟨p,hp,hd⟩ (fun q hq => h.2 ⟨q,hq⟩)).2

end KneserGrundy
