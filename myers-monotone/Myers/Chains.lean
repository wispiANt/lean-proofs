module

public import Myers.Reduction

@[expose] public section

/-! Standardizing restrictions of permutations. -/

open Finset

namespace Myers

/-- Chain counts only use comparisons between the points of the input. -/
theorem tot_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (r : β → β → Prop) [DecidableRel r] (s : α → α → Prop) [DecidableRel s]
    (f : α ↪ β) (hf : ∀ i j, r (f i) (f j) ↔ s i j) (k : ℕ) (V : Finset α) :
    tot r k (V.map f) = tot s k V := by
  have aux (j : ℕ) (x : α) : ch r j (V.map f) (f x) = ch s j V x := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [ch, ch, sum_filter, sum_filter, sum_map]
      exact sum_congr rfl fun y _ => by simp only [hf, ih]
  rw [tot, tot, sum_map]
  exact sum_congr rfl fun x _ => aux k x

variable {n : ℕ} (π : Equiv.Perm (Fin n))

/-- Rank the positions and their images independently. The resulting permutation
preserves both colours and hence all chain counts at once. -/
theorem exists_mono_perm (W : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin W.card), ∀ k, mono π k W = mono σ k univ := by
  let f := W.orderIsoOfFin rfl
  let g := (W.map π.toEmbedding).orderIsoOfFin (card_map _)
  let e := Finset.equivMap π.toEmbedding W
  let σ := f.toEquiv.trans (e.trans g.symm.toEquiv)
  have hpos (i j) : (f i).val < (f j).val ↔ i < j := f.lt_iff_lt
  have hval (i j) : π (f i).val < π (f j).val ↔ σ i < σ j := by
    change e (f i) < e (f j) ↔ g.symm (e (f i)) < g.symm (e (f j))
    exact g.symm.lt_iff_lt.symm
  refine ⟨σ, fun k => ?_⟩
  unfold mono
  conv_lhs => rw [← W.map_orderEmbOfFin_univ rfl]
  exact congrArg₂ (· + ·)
    (tot_map (Red π) (Red σ) (W.orderEmbOfFin rfl).toEmbedding (fun i j => and_congr (hpos i j) (hval i j)) k _)
    (tot_map (Blue π) (Blue σ) (W.orderEmbOfFin rfl).toEmbedding (fun i j => and_congr (hpos i j) (hval j i)) k _)

end Myers
