module

public import Joined.Tree.RepartitionPathTransition

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The fresh input at the focal path's next pair is an actual
row from the current positional experiment. -/
noncomputable def focalFreshRow {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (original final : Fin d → Bool) (t : ℕ) : RowPair m N :=
  if h : t < d then
    let y := repartitionPartner ⟨t,h⟩ (repartitionPathAddress t original final)
    let B := binaryRepartitionRun A s t
    (B.inside y,B.outside y)
  else (∅,∅)

/-- The exposure budget for the focal path uses only its initial
row and the fresh row it reads at each successive step. -/
noncomputable def focalUsedRows {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (original final : Fin d → Bool) : ℕ → RowPair m N :=
  Nat.rec (A.inside original,A.outside original) (fun t U =>
    (U.1 ∪ (focalFreshRow A s original final t).1,U.2 ∪ (focalFreshRow A s original final t).2))

private theorem focal_ancestor_disjoint {m d : ℕ} (A : (Fin d → Bool) → Row m)
    (hA : Pairwise (fun x y => Disjoint (A x) (A y))) (j k : Fin d) (h : j.val < k.val)
    (original final : Fin d → Bool) :
    Disjoint
      (repartitionAncestorBlock A j.val (repartitionPartner j (repartitionPathAddress j.val original final)))
      (repartitionAncestorBlock A k.val (repartitionPartner k (repartitionPathAddress k.val original final))) := by
  classical
  refine disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨x,hx,hax⟩ := mem_biUnion.mp ha
  obtain ⟨y,hy,hay⟩ := mem_biUnion.mp hb
  have hne : x ≠ y := fun he =>
    repartition_path_distinct_fresh_classes j k h original final y ⟨he ▸ (mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  exact disjoint_left.mp (hA hne) hax hay

private theorem focal_ancestor_disjoint_initial {m d : ℕ} (A : (Fin d → Bool) → Row m)
    (hA : Pairwise (fun x y => Disjoint (A x) (A y))) (j : Fin d)
    (original final : Fin d → Bool) :
    Disjoint (A original)
      (repartitionAncestorBlock A j.val (repartitionPartner j (repartitionPathAddress j.val original final))) := by
  classical
  refine disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨x,hx,hax⟩ := mem_biUnion.mp hb
  have hne : original ≠ x := by
    intro he
    subst x
    have h := (repartition_path_fresh_class j original final original).mp (mem_filter.mp hx).2
    have h' := h.1
    cases hj' : original j <;> simp only [hj',Bool.not_false,Bool.not_true] at h' <;> contradiction
  exact disjoint_left.mp (hA hne) ha hax

set_option maxHeartbeats 620000 in
theorem focal_path_actual_fresh_geometry {m N k l d : ℕ} (A : BinaryRepartitionState m N k l d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed k × RepartitionHalfSeed l)
    (original final : Fin d → Bool) (j : ℕ) (hj : j < d) :
    let fresh := focalFreshRow A s original final j
    let used := focalUsedRows A s original final j
    fresh.1 ∈ used.1ᶜ.powersetCard k ∧ fresh.2 ∈ used.2ᶜ.powersetCard l := by
  intro fresh used
  let b : Fin d := ⟨j,hj⟩
  let y := repartitionPartner b (repartitionPathAddress j original final)
  let B := binaryRepartitionRun A s j
  have hpath := binary_repartition_ancestor_blocks A s j y
  have hf : fresh = (B.inside y,B.outside y) := by
    rw [show fresh = focalFreshRow A s original final j from rfl,focalFreshRow,dif_pos hj]
  have hdis (i : ℕ) (hi : i ≤ j) :
      Disjoint (focalUsedRows A s original final i).1 (B.inside y) ∧
        Disjoint (focalUsedRows A s original final i).2 (B.outside y) := by
    induction i with
    | zero =>
      exact ⟨(focal_ancestor_disjoint_initial A.inside A.insideDisjoint b original final).mono_right hpath.1,
        (focal_ancestor_disjoint_initial A.outside A.outsideDisjoint b original final).mono_right hpath.2⟩
    | succ i ih =>
      have hit : i < d := by omega
      let ell : Fin d := ⟨i,hit⟩
      let w := repartitionPartner ell (repartitionPathAddress i original final)
      have hw := binary_repartition_ancestor_blocks A s i w
      obtain ⟨hI,hO⟩ := ih (by omega)
      have hf' : focalFreshRow A s original final i =
          ((binaryRepartitionRun A s i).inside w,(binaryRepartitionRun A s i).outside w) := by
        rw [focalFreshRow,dif_pos hit]
      obtain hDI := (focal_ancestor_disjoint A.inside A.insideDisjoint ell b (show i < j by omega) original final).mono hw.1 hpath.1
      obtain hDO := (focal_ancestor_disjoint A.outside A.outsideDisjoint ell b (show i < j by omega) original final).mono hw.2 hpath.2
      change Disjoint ((focalUsedRows A s original final i).1 ∪ (focalFreshRow A s original final i).1) _ ∧
        Disjoint ((focalUsedRows A s original final i).2 ∪ (focalFreshRow A s original final i).2) _
      rw [hf']
      exact ⟨disjoint_union_left.mpr ⟨hI,hDI⟩,disjoint_union_left.mpr ⟨hO,hDO⟩⟩
  obtain ⟨hI,hO⟩ := hdis j le_rfl
  rw [hf]
  exact ⟨mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr hI,B.insideSize y⟩,
    mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr hO,B.outsideSize y⟩⟩

end WindowTree
