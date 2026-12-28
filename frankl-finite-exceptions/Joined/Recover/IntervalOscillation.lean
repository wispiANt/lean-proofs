module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Joined.PartialCounts
public import Joined.Recover.RankSplit

@[expose] public section

open Finset Classical

namespace Window.Recover

/-- Move a consecutive interval to the first labels by cyclic relabeling. -/
theorem rotate_prefix_count {n : ℕ} [NeZero n] {s y : ℕ} (hs : s < n) (hy : s+y ≤ n)
    (A : Row n) :
    let e := Equiv.addRight (⟨s,hs⟩ : Fin n)
    prefixCount y (A.map e.symm.toEmbedding)+prefixCount s A=prefixCount (s+y) A := by
  let e := Equiv.addRight (⟨s,hs⟩ : Fin n)
  have he : (initialSegment n y).map e.toEmbedding =
      initialSegment n (s+y) \ initialSegment n s := by
    ext j
    simp only [mem_map,mem_sdiff,mem_initialSegment,not_lt]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h : i.val+s<n := by omega
      change (i+(⟨s,hs⟩ : Fin n)).val<s+y ∧ s≤(i+(⟨s,hs⟩ : Fin n)).val
      rw [Fin.val_add_eq_of_add_lt h]
      change i.val + s < s + y ∧ s ≤ i.val + s
      omega
    · intro hj
      let i : Fin n := ⟨j.val-s,by have := j.isLt; omega⟩
      have hi : i.val+s<n := by dsimp [i]; have := j.isLt; omega
      refine ⟨i,by dsimp [i]; omega,Fin.ext ?_⟩
      change (i + (⟨s,hs⟩ : Fin n)).val=j.val
      rw [Fin.val_add_eq_of_add_lt hi]
      dsimp [i]
      omega
  have hi : initialSegment n s ⊆ initialSegment n (s+y) :=
    fun x hx => mem_initialSegment.mpr (by have := mem_initialSegment.mp hx; omega)
  have hA : (A.map e.symm.toEmbedding).map e.toEmbedding = A := by
    rw [map_map]
    have hh : e.symm.toEmbedding.trans e.toEmbedding=Function.Embedding.refl _ := by
      ext i
      exact congrArg Fin.val (e.apply_symm_apply i)
    rw [hh,map_refl]
  change prefixCount y (A.map e.symm.toEmbedding)+prefixCount s A=_
  unfold prefixCount
  rw [← card_map e.toEmbedding (s := A.map e.symm.toEmbedding ∩ initialSegment n y),
    map_inter,hA,he]
  have hsub : A ∩ initialSegment n s ⊆ A ∩ initialSegment n (s+y) :=
    fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hi (mem_inter.mp hx).2⟩
  have hh : A ∩ (initialSegment n (s+y) \ initialSegment n s) =
      (A ∩ initialSegment n (s+y)) \ (A ∩ initialSegment n s) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [hh,card_sdiff_add_card_eq_card hsub]

/-- Relabeling a slice by a permutation preserves an event's density. -/
theorem relabel_slice_density {n k : ℕ} (e : Equiv.Perm (Fin n)) (P : Row n → Prop)
    [DecidablePred P] :
    density (slice n k) (fun X => P (X.map e.toEmbedding)) = density (slice n k) P := by
  classical
  unfold density
  congr 2
  apply card_bij (fun X _ => X.map e.toEmbedding)
  · intro X hX
    obtain ⟨hX,hP⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_slice.mpr (by rw [card_map]; exact mem_slice.mp hX),hP⟩
  · intro X _ Y _ h
    exact map_injective _ h
  · intro X hx
    have he : (X.map e.symm.toEmbedding).map e.toEmbedding=X := by
      rw [map_map]
      have hh : e.symm.toEmbedding.trans e.toEmbedding=Function.Embedding.refl _ := by
        ext i
        exact congrArg Fin.val (e.apply_symm_apply i)
      rw [hh,map_refl]
    obtain ⟨hX,hP⟩ := mem_filter.mp hx
    exact ⟨X.map e.symm.toEmbedding,mem_filter.mpr
      ⟨mem_slice.mpr (by rw [card_map]; exact mem_slice.mp hX),by rw [he]; exact hP⟩,he⟩

set_option maxHeartbeats 900000 in
/-- The short-prefix inequality of §2.3(b) on a translated grid interval. -/
theorem interval_oscillation {n k r s Y : ℕ} (hk : k ≤ n) (hr : 0 < r)
    (hp : (k : ℝ)/n ≤ 6/(r : ℝ)) (hs : s < n) (hY : s+Y ≤ n) (hY' : 2*Y ≤ n)
    {T : ℝ} (hT : 0 ≤ T) :
    density (slice n k) (fun X => ∃ y : Fin (Y+1), T ≤
      |centeredCount k (s+y.val) X-centeredCount k s X|) ≤
      2*Real.exp (-(1/216 : ℝ)*T*min 1 (T*r/(2*Y))) := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let e := Equiv.addRight (⟨s,hs⟩ : Fin n)
  let P (X : Row n) := ∃ y : Fin (Y+1), T ≤ |centeredCount k y.val X|
  have hEq (X : Row n) (y : Fin (Y+1)) :
      centeredCount k (s+y.val) X-centeredCount k s X =
        centeredCount k y.val (X.map e.symm.toEmbedding) := by
    have hy := rotate_prefix_count hs (show s+y.val≤n by have := y.isLt; omega) X
    change prefixCount y.val (X.map e.symm.toEmbedding)+prefixCount s X =
      prefixCount (s+y.val) X at hy
    have hy' : (prefixCount y.val (X.map e.symm.toEmbedding) : ℝ)+prefixCount s X =
      prefixCount (s+y.val) X := by exact_mod_cast hy
    unfold centeredCount
    push_cast
    nlinarith only [hy',show (k : ℝ)*((s : ℝ)+y.val)/n = k*s/n+k*(y.val : ℝ)/n by ring]
  have hd :
      density (slice n k) (fun X => ∃ y : Fin (Y+1), T ≤
        |centeredCount k (s+y.val) X-centeredCount k s X|) =
      density (slice n k) (fun X => P (X.map e.symm.toEmbedding)) := by
    unfold density
    congr 2
    apply congrArg card
    ext X
    simp only [mem_filter,P,hEq]
  rw [hd,relabel_slice_density e.symm P]
  exact (WindowSlices.partial_counts n k r hk hr hp).2 Y T hY' hT

end Window.Recover
