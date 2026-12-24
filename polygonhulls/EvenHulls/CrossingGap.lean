module

public import EvenHulls.Common
public import EvenHulls.Crossing
public import EvenHulls.CrossingTree
public import EvenHulls.CutsBoundary
public import EvenHulls.CloneGap

@[expose] public section
noncomputable section
namespace EvenHulls
open Relation Finset MeasureTheory

/-- The area of the hull plus its boundary contribution is bounded by
a star or triangle built from oriented edges of the original graph.
The hull order is returned as well, to evaluate the boundary contribution. -/
theorem crossing_clone {n : ℕ} (hn : 0 < n) (p : Fin n → Point)
    (adj : Fin n → Fin n → Prop) (hsym : ∀ i j, adj i j → adj j i)
    (hconn : ∀ i j, ReflTransGen adj i j)
    {L : ℝ} (hL : 0 < L)
    (hmin : ∀ a b, a ≠ b → L ≤ dot (p a - p b) (p a - p b))
    (hedge : ∀ a b, adj a b → dot (p a - p b) (p a - p b) ≤ L)
    (B : Point → ℝ)
    (hB : ∀ x, ∃ f : Point →ₗ[ℝ] ℝ, f x = B x ∧ ∀ y, f y ≤ B y) :
    ∃ (m : ℕ) (x : ℕ → Fin n) (v : Fin (n-1) → Point) (a b : Fin (n-1) → ℕ)
        (T : Finset (Fin (n-1))) (d : Fin (n-1) → ℕ),
      0 < m ∧ x m = x 0 ∧ Fan.Positive (p ∘ x) m ∧
      convexHull ℝ ((p ∘ x) '' Set.Iio m) = convexHull ℝ (Set.range p) ∧
      (∀ e, ∃ i j, i ≠ j ∧ adj i j ∧ v e = p j - p i) ∧
      (∀ i, a i ≤ b i ∧ b i < m) ∧ (∀ i ∈ T, a i < b i ∧ 0 < d i) ∧
      (∑ i ∈ T, d i) ≤ n-1 ∧
      (∑ i ∈ range m, B (p (x (i+1)) - p (x i))) + volume.real (convexHull ℝ (Set.range p)) ≤
        gapObjective m B (gapTotal T d (fun i => gapAtom (a i) (b i) (v i))) ∧
      ((∃ g, ∀ i ∈ T, g = a i ∨ g = b i) ∨
       (∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, a i = a j ∧ b i = a k ∧ b j = b k ∧
        ∀ z ∈ T, z = i ∨ z = j ∨ z = k)) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hij
    have h := hmin i j hij
    rw [he,sub_self] at h
    norm_num [dot] at h
    exact hL.not_ge h
  obtain ⟨m,x,hm,hc,hpos,hext,hhull,harea⟩ := Fan.indexed_boundary p hinj
  obtain ⟨v,f,hv,hroot,hlam,hside,hsum⟩ := spanning_tree_cuts p (x 0) adj hsym hconn
  have hnon (e) := planar_cut_nonalternating p x adj (f e) hext hpos
    (Crossing.shortest_plane hL hmin hedge) (hside e)
  have hlam' (e t) : LaminarCuts m (f e ∘ x) (f t ∘ x) := by
    rcases hlam e t with h|h|h
    · exact .inl (fun i _ => h (x i))
    · exact .inr (.inl (fun i _ => h (x i)))
    · exact .inr (.inr (fun i _ => h (x i)))
  obtain ⟨a,b,hab,hnc,hd⟩ := gap_decomposition hm (fun e => f e ∘ x) v (p ∘ x)
    hroot (by simpa [hc] using hroot) hnon hlam' (fun i _ => hsum (x i))
  obtain ⟨T,d,hT,hmass,hbound,hshape⟩ := gap_clone m a b v hab hnc B hB
  refine ⟨m,x,v,a,b,T,d,hm,hc,hpos,hhull,?_,hab,hT,by simpa using hmass,?_,hshape⟩
  · intro e
    obtain ⟨i,j,hij,hi,hj,he⟩ := hv e
    exact ⟨i,j,by rintro rfl; exact hi hj,hij,he⟩
  · let u (j : ℕ) := ∑ i, gapAtom (a i) (b i) (v i) j
    have hu (i : ℕ) (hi : i < m) : u i = p (x (i+1)) - p (x i) := (hd i hi).symm
    have he : (∑ i ∈ range m, B (p (x (i+1)) - p (x i))) = ∑ i ∈ range m, B (u i) :=
      sum_congr rfl fun i hi => congrArg B (hu i (mem_range.mp hi)).symm
    rw [harea u hu,he]
    exact hbound

end EvenHulls
