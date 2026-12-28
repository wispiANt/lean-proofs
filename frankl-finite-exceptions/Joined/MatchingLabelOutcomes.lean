module

public import Joined.MatchingCommutation
public import Joined.MatchingJointPhase

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem relabel_slice_trans {n k : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    relabelSlice (n := n) (k := k) (σ.trans τ) =
      (relabelSlice (n := n) (k := k) σ).trans (relabelSlice (n := n) (k := k) τ) := by
  ext X : 1
  apply Subtype.ext
  change X.val.map (σ.trans τ).toEmbedding = (X.val.map σ.toEmbedding).map τ.toEmbedding
  rw [map_map]
  rfl

theorem relabel_slice_refl (n k : ℕ) :
    relabelSlice (n := n) (k := k) (Equiv.refl (Fin n)) = Equiv.refl (SlicePoint n k) := by
  ext X : 1
  apply Subtype.ext
  exact map_refl

/-- Independent swaps can be generated once at the label level and
then applied consistently to all ranks and both cutoff chains. -/
theorem matching_noise_slice_outcomes {n k : ℕ} (p : ℝ) (L : List (Equiv.Perm (Fin n))) :
    matchingNoiseOutcomes p (L.map (relabelSlice (n := n) (k := k))) =
      (matchingNoiseOutcomes p L).map
        (fun y => (relabelSlice (n := n) (k := k) y.1,y.2)) := by
  induction L with
  | nil => simp only [List.map_nil,matchingNoiseOutcomes,List.map_cons,relabel_slice_refl]
  | cons τ L ih =>
    simp only [List.map_cons,matchingNoiseOutcomes,ih,List.map_append,List.map_map,
      Function.comp_def,relabel_slice_trans]

theorem ordered_prefix_relabel {n : ℕ} (q σ : Equiv.Perm (Fin n)) (k : ℕ) :
    orderedPrefix (q.trans σ) k = (orderedPrefix q k).map σ.toEmbedding := by
  ext x
  rw [mem_map_equiv]
  rw [show orderedPrefix (q.trans σ) k =
    univ.filter (fun y : Fin n => ((q.trans σ).symm y).val < k) from rfl]
  simp only [orderedPrefix,mem_filter,mem_univ,true_and,Equiv.symm_trans_apply]
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- Computing the matching phase with the same label permutation at
every rank gives the little-slice phase at the chosen central rank. -/
theorem matching_order_phase {n k : ℕ} (c : Fin n → ℝ) (S : ℝ)
    (π q : Equiv.Perm (Fin n)) (X : SlicePoint n k) (hX : X.val = orderedPrefix q k) :
    let p := 1/(((4 : ℕ) : ℝ)*S^2)
    let L := (consecutiveMatching n π).map (fun e => Equiv.swap e.val.1 e.val.2)
    ((matchingNoiseOutcomes p L).map (fun y =>
      (y.2 : ℂ)*roundingPhase (score c (orderedPrefix (q.trans y.1) k)-score c (orderedPrefix q k)))).sum =
      matchingLinearPhase c S π X := by
  intro p L
  let f (y : Equiv.Perm (SlicePoint n k) × ℝ) :=
    (y.2 : ℂ)*roundingPhase (score c (y.1 X).val-score c X.val)
  let emb (y : Equiv.Perm (Fin n) × ℝ) := (relabelSlice (n := n) (k := k) y.1,y.2)
  have h₀ : L.map (relabelSlice (n := n) (k := k)) =
      (consecutiveMatching n π).map (fun e =>
        relabelSlice (n := n) (k := k) (Equiv.swap e.val.1 e.val.2)) := by
    simp only [L,List.map_map,Function.comp_def]
  have h₁ : ((matchingNoiseOutcomes p
        (L.map (relabelSlice (n := n) (k := k)))).map f).sum =
      matchingLinearPhase c S π X := by
    rw [h₀]
    rfl
  have he (y : Equiv.Perm (Fin n) × ℝ) :
      (y.2 : ℂ)*roundingPhase (score c (orderedPrefix (q.trans y.1) k)-score c (orderedPrefix q k)) =
        f (emb y) := by
    rw [ordered_prefix_relabel,← hX]
    rfl
  simp only [he]
  simpa only [List.map_map,Function.comp_def,emb] using
    (congrArg (fun A : List (Equiv.Perm (SlicePoint n k) × ℝ) => (A.map f).sum)
      (matching_noise_slice_outcomes (k := k) p L).symm).trans h₁

end WindowRanks
