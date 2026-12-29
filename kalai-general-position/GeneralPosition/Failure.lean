module

public import GeneralPosition.OffRow

@[expose] public section

open Set Module
open scoped ENNReal
namespace Cascade

/-- Data before perturbation. All the constraints on X are inherited
from the target or proved by the reduction below. -/
structure Failure (d r k : ℕ) where
  X : Finset (Point d)
  gp : GeneralPosition X
  hr : 2 ≤ r
  hk : 1 ≤ k
  hkd : k ≤ d
  size : X.card = (r-1)*(d+1)+k+1
  x : Point d
  maximal : dimH (cell X x) = dimH (T X r)
  small : finrank ℝ (vectorSpan ℝ (cell X x)) < k
  A : Fin r → Set (Point d)
  pack : Packing X x A
  best : ∀ B : Fin r → _, Packing X x B → score B ≤ score A
  U : Set (Point d)
  unused : U ⊆ (X : Set (Point d)) \ ⋃ i, A i
  finite : U.Finite
  count : U.ncard = (∑ i, rowRank (A i)) - transverse X x + 1

section
variable {d r k : ℕ} {X : Finset (Point d)}

theorem GeneralPosition.reay_at (hg : GeneralPosition X) (hr : 1 ≤ r)
    (hn : (r-1)*(d+1)+k+1 ≤ X.card)
    (exclude : 2 ≤ r → 1 ≤ min k d → IsEmpty (Failure d r (min k d))) :
    (T X r).Nonempty ∧ (↑(min k d) : ℝ≥0∞) ≤ dimH (T X r) := by
  by_cases h : r = 1
  · subst r; exact hg.one (by simpa using hn)
  refine ⟨affine_tverberg X r hr (by omega), ?_⟩
  by_contra! hlt
  obtain ⟨Y,hs,he⟩ := Finset.exists_subset_card_eq
    (show (r-1)*(d+1)+min k d+1 ≤ X.card by omega)
  obtain ⟨x,hx,hm⟩ := maximal_cell (affine_tverberg Y r hr (by omega))
  have hl := (dimH_mono (T_mono (r := r) hs)).trans_lt hlt
  rw [← hm, Real.Convex.dimH_eq_finrank_vectorSpan (cell_convex Y x)
    ⟨x,mem_cell Y x⟩] at hl
  have ha : Module.finrank ℝ (vectorSpan ℝ (cell Y x)) < min k d := by exact_mod_cast hl
  obtain ⟨A,hA,hb⟩ := best_packing hx
  obtain ⟨U,hu,hf,hc⟩ := hA.pool hm hr he.ge ha
  exact (exclude (by omega) (by omega)).false
    ⟨Y,hg.subset hs,by omega,by omega,min_le_right ..,he,x,hm,ha,A,hA,hb,U,hu,hf,hc⟩

end

theorem reay_of_no_failure (exclude : ∀ d r k, IsEmpty (Failure d r k)) :
    ReayGeneralPosition :=
  fun d _ hg _ _ hr hn => hg.reay_at hr hn (fun _ _ => exclude d _ _)

namespace Failure
variable {d r k : ℕ} (f : Failure d r k)

theorem positive_transverse : 0 < transverse f.X f.x :=
  Nat.sub_pos_of_lt (f.small.trans_le f.hkd)

theorem label_independent (i : Fin r) (L : Set (Point d)) (hl : L ⊆ f.U)
    (hn : L.ncard ≤ rowRank (f.A i)) :
    LinearIndependent ℝ (fun u : ↥L => (vectorSpan ℝ (f.A i)).mkQ (u.val - f.x)) :=
  (f.pack.supp i).offRow f.gp (f.pack.sub i) (fun _ h => (f.unused (hl h)).1)
    (disjoint_left.mpr fun _ ha h => (f.unused (hl h)).2 (mem_iUnion.mpr ⟨i,ha⟩)) hn

/-- Common displacement in the original space, with row conditions
taken modulo the individual row directions. -/
theorem no_transverse (J : Fin r → Set (Point d)) (hj : ∀ i, J i ⊆ f.U)
    (hd : Pairwise (Function.onFun Disjoint J))
    [∀ i, Fintype ↥(J i)] (b : ∀ i, ↥(J i) → ℝ) (hb : ∀ i u, 0 ≤ b i u)
    (z : Point d) (hz : ∀ i, z - ∑ u, b i u • (u.val - f.x) ∈ vectorSpan ℝ (f.A i)) :
    z ∈ vectorSpan ℝ (cell f.X f.x) := by
  have hdis (i j) : Disjoint (f.A i) (J j) :=
    disjoint_left.mpr fun _ ha h => (f.unused (hj j h)).2 (mem_iUnion.mpr ⟨i,ha⟩)
  apply no_motion f.maximal (fun i => f.A i ∪ J i)
  · exact fun i => union_subset (f.pack.sub i) (fun _ h => (f.unused (hj i h)).1)
  · intro i j hij
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨f.pack.disj hij,hdis i j⟩,
       disjoint_union_right.mpr ⟨(hdis j i).symm,hd hij⟩⟩
  · exact fun i => convexHull_mono subset_union_left (f.pack.supp i).mem
  · intro i
    obtain ⟨I,inst,p,w,he,_,hw,ho,hx⟩ := f.pack.supp i
    have ha : range (fun u : ↥(J i) => u.val) = J i := Subtype.range_coe
    rw [← he]
    have h := feasible_of_cone p (fun u : ↥(J i) => u.val) w (b i) hw ho hx (hb i)
      (show z - ∑ u, b i u • (u.val - f.x) ∈ vectorSpan ℝ (range p) by rw [he]; exact hz i)
    rwa [ha] at h
end Failure
end Cascade
