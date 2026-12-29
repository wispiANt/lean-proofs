module

public import GeneralPosition.Common
public import GeneralPosition.Exit

@[expose] public section

open Finset
namespace Cascade
noncomputable section
variable {d r k : ℕ} {X : Finset (Point d)} {x : Point d}
  {A : Fin r → Set (Point d)}

theorem Packing.update (h : Packing X x A) (i : Fin r) {B : Set (Point d)}
    (hs : B ⊆ ↑X) (hb : Support x B)
    (hd : ∀ j, i ≠ j → Disjoint B (A j)) :
    Packing X x (Function.update A i B) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j; simpa
    simpa [hj] using h.sub j
  · intro j l hjl
    simp only [Function.onFun]
    by_cases hj : j = i
    · subst j; simpa [Ne.symm hjl] using hd l hjl
    by_cases hl : l = i
    · subst l; simpa [hj] using (hd j (Ne.symm hj)).symm
    simpa [hj,hl,Function.onFun] using h.disj hjl
  intro j
  by_cases hj : j = i
  · subst j; simpa
  simpa [hj] using h.supp j

namespace Failure
variable (f : Failure d r k)

theorem one_floor (i : Fin r) {B : Set (Point d)} (hs : B ⊆ ↑f.X)
    (hb : Support f.x B) (hd : ∀ j, i ≠ j → Disjoint B (f.A j)) :
    rowRank (f.A i) ≤ rowRank B := by
  have hh := replacement_bound (f.best _ (f.pack.update i hs hb hd)) {i} (f.A i).ncard
    (by intro j hj; simp at hj; simp [hj]) (by simp) i (by simp)
  rw [Function.update_self] at hh
  exact Nat.sub_le_sub_left hh _

theorem common (i : Fin r) :
    let s := rowRank (f.A i)
    let m := transverse f.X f.x
    s*(s+1)*(f.U.ncard-s) ≤ (m-s)*(m-s+1) := by
  classical
  let S := (f.X.finite_toSet.subset (f.pack.sub i)).toFinset
  have hS : (S : Set (Point d)) = f.A i := Set.Finite.coe_toFinset _
  have hs : S ⊆ f.X := coe_subset.mp (hS.symm ▸ f.pack.sub i)
  have hh : Support f.x ↑S := hS.symm ▸ f.pack.supp i
  let R : Row f.X f.x S := ⟨Classical.choice (hh.chart f.gp hs),f.gp,hs,hh⟩
  have hp : f.pool ⊆ f.X \ S := by
    intro y hy
    have hu := f.unused (show y ∈ f.U by simpa [pool] using hy)
    exact mem_sdiff.mpr ⟨hu.1,fun h => hu.2 (Set.mem_iUnion.mpr ⟨i,hS ▸ (show y ∈ (S : Set _) from h)⟩)⟩
  obtain ⟨A,ha,hc⟩ := f.circuit i
  have hi : Row.Input f.x S A := by
    exact (congrArg (fun T : Set (Point d) => Circuit
      (fun y => (vectorSpan ℝ T).mkQ (y - f.x)) A) hS).mpr hc
  obtain ⟨E⟩ := R.change_exists (ha.trans hp) hi
  have hf (B) (hb : B ⊆ f.pool) (F : R.Change B) :
      F.drop ⊆ S ∧ rowRank (f.A i) ≤ rowRank (F.endpoint : Set (Point d)) := by
    refine ⟨F.inside,f.one_floor i (coe_subset.mpr F.subset) F.valid ?_⟩
    intro j hj
    apply Set.disjoint_left.mpr
    intro y hy hyj
    change y ∈ F.endpoint at hy
    by_cases h : y ∈ S
    · exact Set.disjoint_left.mp (f.pack.disj hj) (hS ▸ (show y ∈ (S : Set _) from h)) hyj
    have hyB : y ∈ B := by rw [← F.outside]; exact mem_sdiff.mpr ⟨hy,h⟩
    have hyU : y ∈ f.U := by simpa [pool] using hb hyB
    exact (f.unused hyU).2 (Set.mem_iUnion.mpr ⟨j,hyj⟩)
  have h := (E.common ha hp (Subset.rfl) _ hf).trans (min_le_right _ _)
  rw [hS,show f.pool.card = f.U.ncard from (Set.ncard_eq_toFinset_card _ f.finite).symm] at h
  exact h

end Failure
end
end Cascade
