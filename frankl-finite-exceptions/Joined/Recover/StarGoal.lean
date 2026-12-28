module

public import Joined.Recover.StarMirror

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The Goal of §8 in descending natural labels. Padded covering uses the
computed missing fraction and the link through the reserved last label. -/
theorem star_goal_contradiction (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (ht : 1 ≤ a.t) (hn : a.n ≤ a.r*a.d)
    (P b z : ℕ) (hP : P+a.t+b=a.n) (hPpos : 0 < P)
    (hb : b+3 ≤ a.r) (hbt : b+2 < a.t) (hz : z ≤ 1) (hd : 1+z ≤ a.d)
    (A B : Fin (b+1) → Finset ℕ)
    (hA : ∀ i, starMirror a.n (A i) ∈ D)
    (hmarks : ∀ i, P+b-i.val ∈ A i)
    (hB : ∀ i, B i ⊆ (range P).erase (P-1) ∧ B i ⊆ A i ∧ (B i).card = a.d-1-z)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hsize : a.d ≤ (range P \ univ.biUnion B).card)
    (hmiss : avg (range P \ univ.biUnion B) a.d (fun X => missingRow D (starMirror a.n X)) ≤ 0.05)
    (hlink : 6 * avg (range P \ univ.biUnion B) a.d (fun X => missingRow D (starMirror a.n X)) ≤
      1 - avg ((range P \ univ.biUnion B).erase (P-1)) (a.d-1)
        (fun X => missingRow D (starMirror a.n (insert (P-1) X)))) : False := by
  classical
  let R := univ.biUnion B
  let W := range P \ R
  have hPn : P ≤ a.n := by omega
  have hW : W ⊆ range a.n := sdiff_subset.trans (range_mono hPn)
  have hlast : P-1 ∈ W := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega), ?_⟩
    intro h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact (notMem_erase _ _) ((hB i).1 hi)
  let V := starMirror a.n W
  have hlastn : P-1 < a.n := by omega
  let v : Fin a.n := Fin.rev ⟨P-1,hlastn⟩
  have hv : v ∈ V := (starMirror_val hlastn W).2 hlast
  have hvn : V.Nonempty := ⟨v,hv⟩
  have hmin : V.min' hvn = v := by
    apply le_antisymm (Finset.min'_le _ _ hv)
    apply Finset.le_min'
    intro x hx
    have hxval := mem_range.mp (sdiff_subset (mem_starMirror.mp hx) : x.rev.val ∈ range P)
    apply le_of_not_gt
    intro h
    have hlt : x.rev.val > P-1 := by
      have hh := Fin.rev_lt_rev.mpr h
      change v.rev.val < x.rev.val at hh
      simpa [v] using hh
    omega
  have hRc : R.card = (b+1)*(a.d-1-z) := by
    unfold R
    rw [card_biUnion (fun i _ j _ h => hdis h)]
    rw [sum_congr rfl (fun i _ => (hB i).2.2)]
    simp
  have hWc : W.card = P-(b+1)*(a.d-1-z) := by
    have hRP : R ⊆ range P := biUnion_subset.mpr (fun i _ => (hB i).1.trans (erase_subset _ _))
    simp [W,card_sdiff_of_subset hRP,hRc]
  have hVc : V.card = W.card := starMirror_card hW
  let s := a.r-b-1
  have hs : b+1+s=a.r := by dsimp [s]; omega
  have hpad : V.card ≤ s*a.d := by
    have hh := star_padding_slack a.r b a.d a.t a.n z (by omega) hz hd hbt hn
    change a.n < a.t + b + (b+1)*(a.d-1-z) + s*a.d at hh
    rw [hVc,hWc]
    omega
  have hmean : expectation (V.powersetCard a.d) (missingRow D) ≤ 0.05 :=
    (avg_starMirror hW _).symm.trans_le hmiss
  have hlink' : 6 * expectation (V.powersetCard a.d) (missingRow D) ≤
      1 - expectation ((V.erase v).powersetCard (a.d-1))
        (fun X => missingRow D (insert v X)) := by
    have hw' : W.erase (P-1) ⊆ range a.n := (erase_subset _ _).trans hW
    have hE := avg_starMirror (k := a.d-1) hw' (fun X => missingRow D (insert v X))
    rw [starMirror_erase hlastn] at hE
    simp_rw [starMirror_insert hlastn] at hlink
    rw [← avg_starMirror hW _, ← hE]
    exact hlink
  refine star_residual_means a D hShift hAdm ht (by omega) b s hs
    (by dsimp [s]; omega) V hvn (by omega) (by rwa [hVc]) hpad
    (fun i => starMirror a.n (A i)) hA ?_ ?_ hmean ?_
  · intro i x hx
    apply mem_starMirror.mpr
    rw [Fin.val_rev]
    have hi := i.isLt
    have he : a.n - (x.val + 1) = P+b-i.val := by omega
    exact he.symm ▸ hmarks i
  · intro x hx
    have hxW : x.rev.val ∈ range P := by
      rw [mem_range, Fin.val_rev]
      omega
    by_cases h : x.rev.val ∈ R
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact Or.inl ⟨i,mem_starMirror.mpr ((hB i).2.1 hi)⟩
    · exact Or.inr (mem_starMirror.mpr (mem_sdiff.mpr ⟨hxW,h⟩))
  · rw [hmin]
    exact hlink'

end Window.Recover
