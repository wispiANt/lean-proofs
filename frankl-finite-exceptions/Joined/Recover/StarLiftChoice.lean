module

public import Joined.Recover.StarResidualSplit

@[expose] public section

open Finset LastStretch

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- Lift a disjoint selection from a projected link and assign the
consecutive threshold labels. The marked parts need not be disjoint. -/
theorem star_lift_choices (a : Parameters) (D : Family a.n)
    (hShift : Shifted D) (hAdm : Admissible a D)
    (ht : 1 ≤ a.t) (hn : a.n ≤ a.r*a.d)
    (P b z : ℕ) (hP : P+a.t+b=a.n) (hPpos : 0 < P)
    (hb : b+3 ≤ a.r) (hbt : b+2 < a.t) (hz : z ≤ 1) (hd : 1+z ≤ a.d)
    (B : Fin (b+1) → Finset ℕ)
    (hB : ∀ i, B i ⊆ (range P).erase (P-1) ∧ (B i).card = a.d-1-z)
    (hJ : ∀ i, ∃ J ⊆ range P, starMirror a.n (insert (P+b) (B i ∪ J)) ∈ D)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hsize : a.d ≤ (range P \ univ.biUnion B).card)
    (q η₀ η₁ : ℝ) (hq : (a.d : ℝ)/(range P \ univ.biUnion B).card ≤ q)
    (hμ₀ : avg (((range P).erase (P-1)) \ univ.biUnion B) a.d
      (fun X => missingRow D (starMirror a.n X)) ≤ η₀)
    (hμ₁ : avg (((range P).erase (P-1)) \ univ.biUnion B) (a.d-1)
      (fun X => missingRow D (starMirror a.n (insert (P-1) X))) ≤ η₁)
    (hm : η₀+q ≤ 0.05) (hL : 6*(η₀+q) ≤ 1-η₁) : False := by
  classical
  choose J hJP hJD using hJ
  let A (i : Fin (b+1)) := insert (P+b-i.val) (B i ∪ J i)
  have hA (i : Fin (b+1)) : starMirror a.n (A i) ∈ D := by
    have hi := i.isLt
    have hBase : B i ∪ J i ⊆ range P :=
      union_subset ((hB i).1.trans (erase_subset _ _)) (hJP i)
    have hx : P+b ∉ B i ∪ J i := fun h => (not_le_of_gt (mem_range.mp (hBase h))) (by omega)
    have hy : P+b-i.val ∉ B i ∪ J i := fun h =>
      (not_le_of_gt (mem_range.mp (hBase h))) (by omega)
    by_cases h : i.val=0
    · simpa [A,h] using hJD i
    · have hS : insert (P+b) (B i ∪ J i) ⊆ range a.n :=
        insert_subset (mem_range.mpr (by omega)) (hBase.trans (range_mono (by omega)))
      have h' := starMirror_left hShift hS (hJD i) (mem_insert_self _ _)
        (by omega : P+b-i.val < P+b)
        (fun hm => (mem_insert.mp hm).elim (by omega) hy)
      rwa [erase_insert hx] at h'
  exact star_tracking_finishes a D hShift hAdm ht hn P b z hP hPpos hb hbt hz hd A B
    hA (fun i => mem_insert_self _ _)
    (fun i => ⟨(hB i).1, subset_union_left.trans (subset_insert _ _),(hB i).2⟩)
    hdis hsize q η₀ η₁ hq hμ₀ hμ₁ hm hL

end Window.Recover
