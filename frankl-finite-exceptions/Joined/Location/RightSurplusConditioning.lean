module

public import Joined.Location.ForcedTail
public import Joined.Location.JoinCompression

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- A uniformly shortened prefix followed by a filled suffix gives at
least the mean at the last feasible original rank. The surplus labels
that remain inside the original cut are its largest labels. -/
theorem surplus_forced_prefix_mean {b b' l k : ℕ} (hb : b' ≤ b) (hn : b ≤ b'+l)
    (hk : k ≤ b') (f : Test (b'+l)) (hf : ShiftedTest (d := k+l) f) :
    let A := initialSegment (b'+l) b
    smean A (k+(b-b')) (fun X => f (X ∪ Aᶜ)) ≤
      expectation (slice b' k) (fun X => f (joinParts X (univ : Row l))) := by
  classical
  intro A
  let R := initialSegment (b'+l) b'
  let Q := A \ R
  let U := Aᶜ
  let g (X : Row (b'+l)) := f (X ∪ U)
  let k₀ := k+(b-b')
  have hR : R ⊆ A := fun x hx => mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le hb)
  have hA : A.card = b := card_initialSegment hn
  have hRcard : R.card = b' := card_initialSegment (Nat.le_add_right _ _)
  have hQ : Q.card = b-b' := by unfold Q; rw [card_sdiff_of_subset hR,hA,hRcard]
  have hU : U.card = b'+l-b := by unfold U; rw [card_compl,Fintype.card_fin,hA]
  have hQsub : Q ⊆ A := sdiff_subset
  have hAQ : A \ Q = R := by
    ext x
    simp only [Q,mem_sdiff]
    exact ⟨fun ⟨hx,hn⟩ => by by_contra! ht; exact hn ⟨hx,ht⟩,fun hx => ⟨hR hx,fun hh => hh.2 hx⟩⟩
  have hLoc (X : Row (b'+l)) (hX : X ⊆ A) (hXd : X.card = k₀)
      (x : Fin (b'+l)) (hx : x ∈ X) (y : Fin (b'+l)) (hy : y ∈ A) (hny : y ∉ X)
      (hxy : x < y) : g X ≤ g (rightShift X x y) := by
    have hDis : Disjoint X U := disjoint_compl_right.mono_left hX
    have hMem : X ∪ U ∈ slice (b'+l) (k+l) := by
      rw [mem_slice,card_union_of_disjoint hDis,hXd,hU]
      dsimp [k₀]
      omega
    have hXU : x ∉ U := fun h => (mem_compl.mp h) (hX hx)
    have hYU : y ∉ U := fun h => (mem_compl.mp h) hy
    have hh := hf.2 _ hMem x (mem_union_left _ hx) y
      (fun h => (mem_union.mp h).elim hny hYU) hxy
    unfold g
    rw [show rightShift (X ∪ U) x y = (rightShift X x y) ∪ U by
      rw [rightShift,rightShift,erase_union_distrib,erase_eq_of_notMem hXU,insert_union]] at hh
    exact hh
  have hTop (z : Fin (b'+l)) (hz : z ∈ Q) (x : Fin (b'+l)) (hx : x ∈ A \ Q) : x ≤ z := by
    rw [hAQ] at hx
    have hX := mem_initialSegment.mp hx
    have hZ : b' ≤ z.val := le_of_not_gt (fun h => (mem_sdiff.mp hz).2 (mem_initialSegment.mpr h))
    exact (hX.trans_le hZ).le
  have hh := largest_labels_forced_mean Q A k₀ g hQsub (by rw [hQ]; dsimp [k₀]; omega)
    (by rw [hA]; dsimp [k₀]; omega) hTop hLoc
  rw [hAQ,hQ,show k₀-(b-b') = k by dsimp [k₀]; omega] at hh
  refine hh.trans_eq ?_
  let e := (Fin.castAddOrderEmb l (n := b')).toEmbedding
  have hPop : (univ : Row b').map e = R := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_initialSegment,R]
    constructor
    · rintro ⟨x,rfl⟩
      exact x.isLt
    · intro h
      exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  have hSuffix : ((univ : Row l).map (Fin.natAddOrderEmb b').toEmbedding) = Q ∪ U := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_union, Q,U,mem_sdiff,mem_compl,mem_initialSegment,A,R]
    constructor
    · rintro ⟨x,rfl⟩
      change b'+x.val < b ∧ ¬ b'+x.val < b' ∨ ¬ b'+x.val < b
      omega
    · intro hh
      have hLo : b' ≤ i.val := by omega
      have hHi : i.val-b' < l := by have := i.isLt; omega
      exact ⟨⟨i.val-b',hHi⟩,Fin.ext (by change b'+(i.val-b') = i.val; omega)⟩
  have hMap : R.powersetCard k =
      (slice b' k).map (Finset.mapEmbedding e).toEmbedding := by
    rw [← hPop,Finset.powersetCard_map]
    rfl
  rw [smean_eq,expectation,hRcard,show (slice b' k).card = b'.choose k by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin],hMap,sum_map]
  congr 1
  apply sum_congr rfl
  intro X _
  change f (X.map e ∪ Q ∪ U) = f (joinParts X univ)
  rw [joinParts,hSuffix,union_assoc]

end Window.Location
