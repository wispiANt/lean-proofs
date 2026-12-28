module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Joined.Recover.StarPartition

@[expose] public section

open Finset LastStretch One31

namespace Window.Recover

private theorem realLabels_map {q : ℕ} (A : Finset (Fin q)) :
    realLabels q (A.map Fin.valEmbedding) = A := by
  ext x
  simp only [realLabels, mem_filter, mem_univ, true_and, mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨i, hi, h⟩ => Fin.ext h ▸ hi, fun h => ⟨x,h,rfl⟩⟩

/-- Relabeling a finite uniform slice preserves its average. -/
theorem avg_indexed {q n k : ℕ} (S : Finset (Fin q)) (e : Fin q ↪ Fin n)
    (f : Row n → ℝ) :
    avg (S.map Fin.valEmbedding) k (fun Q => f (liftReal e Q)) =
      expectation ((S.map e).powersetCard k) f := by
  unfold avg expectation
  rw [powersetCard_map, powersetCard_map, sum_map, sum_map, card_map, card_map, card_powersetCard]
  congr 1
  apply sum_congr rfl
  intro A _
  simp [liftReal, realLabels_map]

private theorem erase_last_map {q : ℕ} (hq : 0 < q) :
    ((univ : Finset (Fin q)).erase ⟨q-1, by omega⟩).map Fin.valEmbedding = range (q-1) := by
  ext x
  simp only [mem_map, mem_erase, mem_univ, and_true, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change i.val < q - 1
    have hval : i.val ≠ q - 1 := fun h => hi (Fin.ext h)
    have := i.isLt
    omega
  · intro hx
    refine ⟨⟨x, by omega⟩, ?_, rfl⟩
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega

private theorem univ_map_values (q : ℕ) :
    (univ : Finset (Fin q)).map Fin.valEmbedding = range q := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_range]
  exact ⟨fun ⟨i, h⟩ => h ▸ i.isLt, fun h => ⟨⟨x,h⟩,rfl⟩⟩

/-- Conditional link averaging is preserved by the same reindexing. -/
theorem avg_indexed_last {q n k : ℕ} (hq : 0 < q) (e : Fin q ↪ Fin n) (f : Row n → ℝ) :
    avg (range (q-1)) k (fun Q => f (liftReal e (insert (q-1) Q))) =
      expectation (((univ : Finset (Fin q)).map e).erase (e ⟨q-1, by omega⟩)
        |>.powersetCard k) (fun A => f (insert (e ⟨q-1, by omega⟩) A)) := by
  have hlabels (Q : Finset ℕ) :
      liftReal e (insert (q-1) Q) = insert (e ⟨q-1, by omega⟩) (liftReal e Q) := by
    unfold liftReal
    rw [← map_insert]
    congr 1
    ext x
    simp only [realLabels, mem_filter, mem_univ, true_and, mem_insert]
    exact or_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩ Iff.rfl
  simp_rw [hlabels]
  rw [← erase_last_map hq,
    avg_indexed _ e (fun A => f (insert (e ⟨q-1, by omega⟩) A)), map_erase]

open Classical in
noncomputable def missingRow {n : ℕ} (D : Family n) (X : Row n) : ℝ :=
  if X ∈ D then 0 else 1

/-- Padded covering with its two mean hypotheses on the original population,
including the link through the smallest surviving label. -/
theorem star_residual_means (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (ht : 1 ≤ a.t) (htn : a.t ≤ a.n)
    (b s : ℕ) (hr : b + 1 + s = a.r) (hs : 2 ≤ s)
    (V : Row a.n) (hv : V.Nonempty)
    (hd : 1 ≤ a.d) (hq : a.d ≤ V.card) (hpad : V.card ≤ s * a.d)
    (A : Fin (b + 1) → Row a.n) (hA : ∀ i, A i ∈ D)
    (hmarks : ∀ i : Fin (b + 1), ∀ x : Fin a.n, x.val = a.t - 1 + i.val → x ∈ A i)
    (hout : ∀ x : Fin a.n, a.t + b ≤ x.val → (∃ i, x ∈ A i) ∨ x ∈ V)
    (hmiss : expectation (V.powersetCard a.d) (missingRow D) ≤ 0.05)
    (hlink : 6 * expectation (V.powersetCard a.d) (missingRow D) ≤
      1 - expectation ((V.erase (V.min' hv)).powersetCard (a.d-1))
        (fun X => missingRow D (insert (V.min' hv) X))) : False := by
  let e := (Fin.revPerm : Equiv.Perm (Fin V.card)).toEmbedding.trans
    (V.orderEmbOfFin rfl).toEmbedding
  have he : StrictAnti e := (V.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti
  have hV : (univ : Finset (Fin V.card)).map e = V := by
    unfold e
    rw [← map_map, map_univ_equiv, map_orderEmbOfFin_univ]
  have hq' : 0 < V.card := card_pos.mpr hv
  have hmin : e ⟨V.card-1, by omega⟩ = V.min' hv := by
    have hrev : Fin.rev (⟨V.card-1, by omega⟩ : Fin V.card) = ⟨0, hq'⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]; omega
    change V.orderEmbOfFin rfl (Fin.rev ⟨V.card-1, by omega⟩) = _
    rw [hrev, orderEmbOfFin_zero rfl hq']
  have hng (Q : Finset ℕ) : ng (fun Q => liftReal e Q ∈ D) Q =
      missingRow D (liftReal e Q) := by
    by_cases h : liftReal e Q ∈ D <;> simp [ng, ms, missingRow, h]
  have hmiss' :
      avg (range V.card) a.d (ng (fun Q => liftReal e Q ∈ D)) =
        expectation (V.powersetCard a.d) (missingRow D) := by
    rw [avg_congr (g := fun Q => missingRow D (liftReal e Q)) (fun Q _ _ => hng Q),
      ← univ_map_values V.card]
    rw [avg_indexed, hV]
  refine star_residual_partition a D hShift hAdm ht htn b s V.card hr hs hd hq hpad A
    hA hmarks e he ?_ (hmiss'.trans_le hmiss) ?_
  · intro x hx
    rcases hout x hx with hh | hh
    · exact Or.inl hh
    · rw [← hV] at hh
      obtain ⟨j, _, hj⟩ := mem_map.mp hh
      exact Or.inr ⟨j, hj⟩
  rw [hmiss']
  simp_rw [hng]
  rw [avg_indexed_last hq', hV, hmin]
  exact hlink

end Window.Recover
