module

public import EH26.BandRank

/-! A quadratic-size book for the common refinement of the
midpoint bins. The strict line tests encode all thresholds. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry EH25.Geo.Cutting EH25.Geo.Separation

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {t : Nat} {x y : Point}

theorem separator (ht : 0 < t) (i j : Nat) :
    ∃ f : Line, ∀ x ∈ P.xs, f.val x ≠ 0 ∧ (0 < f.val x ↔ P.bin t i x ≤ j) := by
  let L := P.xs.filter fun x => decide (P.bin t i x ≤ j)
  let U := P.xs.filter fun x => decide (j < P.bin t i x)
  have l : L ⊆ F.pts := fun _ hx => P.sub.subset (List.mem_filter.mp hx).1
  have u : U ⊆ F.pts := fun _ hx => P.sub.subset (List.mem_filter.mp hx).1
  have ord : ∀ x ∈ L, ∀ y ∈ U, F.Precedes i x y := by
    intro a ha b hb
    simp only [L,U,List.mem_filter,decide_eq_true_eq] at ha hb
    exact P.separated ha.1 hb.1 ht (by omega)
  obtain ⟨s,h,a,b⟩ := F.separate l u ord
  refine ⟨⟨s,1,-h,.inr (by decide)⟩,?_⟩
  intro z hz
  by_cases e : P.bin t i z ≤ j
  · have := a z (List.mem_filter.mpr ⟨hz,decide_eq_true e⟩)
    unfold Line.val value at *
    dsimp only
    grind
  have := b z (List.mem_filter.mpr ⟨hz,decide_eq_true (Nat.lt_of_not_ge e)⟩)
  unfold Line.val value at *
  dsimp only
  grind

noncomputable def scan (ht : 0 < t) : List Line :=
  (Geo.pairs Prod.mk (List.range (F.q+1)) (List.range t)).map
    fun ij => (P.separator ht ij.1 ij.2).choose

noncomputable def code (ht : 0 < t) (x : Point) : List Bool :=
  (P.scan ht).map (fun f => side f x)

theorem size (ht : 0 < t) : (P.scan ht).length = (F.q+1)*t := by
  simp [scan,Geo.length_pairs]

theorem strict_scan (ht : 0 < t) : Strict (P.scan ht) P.xs := by
  intro f hf x hx
  obtain ⟨ij,_,rfl⟩ := List.mem_map.mp hf
  exact ((P.separator ht ij.1 ij.2).choose_spec x hx).1

theorem read (ht : 0 < t) (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (eq : P.code ht x = P.code ht y) (i : Nat) (hi : i ≤ F.q) : P.bin t i x = P.bin t i y := by
  have test (j : Nat) (hj : j < t) : P.bin t i x ≤ j ↔ P.bin t i y ≤ j := by
    let f := (P.separator ht i j).choose
    have m : f ∈ P.scan ht := List.mem_map.mpr ⟨(i,j),Geo.mem_pairs _
      (List.mem_range.mpr (Nat.lt_succ_of_le hi)) (List.mem_range.mpr hj),rfl⟩
    have e : side f x = side f y := List.map_inj_left.mp eq f m
    have h : 0 < f.val x ↔ 0 < f.val y := by simpa only [side,decide_eq_decide] using e
    exact ((P.separator ht i j).choose_spec x hx).2.symm.trans
      (h.trans ((P.separator ht i j).choose_spec y hy).2)
  exact Nat.le_antisymm ((test _ (P.range hy ht i).1).mpr (Nat.le_refl _))
    ((test _ (P.range hx ht i).1).mp (Nat.le_refl _))

theorem book (ht : 0 < t) : ∃ bs : List (List Bool),
    bs.length ≤ ((F.q+1)*t+1)^2 ∧ ∀ x ∈ P.xs, P.code ht x ∈ bs := by
  obtain ⟨ys,len,_,_,rep⟩ := reps (P.scan ht) (fun _ => True)
  refine ⟨ys.map (P.code ht),?_,?_⟩
  · rw [List.length_map,len,Nat.pow_two,← P.size ht]
    exact plane_count _ (fun _ _ _ _ _ _ _ => trivial)
  intro x hx
  obtain ⟨y,hy,e⟩ := rep x trivial (fun f hf => P.strict_scan ht f hf x hx)
  exact List.mem_map.mpr ⟨y,hy,(List.map_inj_left.mpr e).symm⟩

end EH26.Band.Posterior
