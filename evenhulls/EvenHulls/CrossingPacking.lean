module

public import EvenHulls.Common
public import EvenHulls.CrossingGap
public import EvenHulls.Disk

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset MeasureTheory Real

/-- Reduction from any packing to a star or triangle of grid steps.
The lengths and angles here are those of the original packing. -/
theorem packing_clone {m n : ℕ} (hm : 4 ≤ m) {r : ℝ} {p : Fin n → Point} {t : Fin n → ℝ}
    (hp : packing m r p t) (o : Fin n) (B : Point → ℝ)
    (hB : ∀ x, ∃ f : Point →ₗ[ℝ] ℝ, f x = B x ∧ ∀ y, f y ≤ B y) :
    ∃ (l : ℕ) (x : ℕ → Fin n) (v : Fin (n-1) → Point) (a b : Fin (n-1) → ℕ)
        (T : Finset (Fin (n-1))) (d : Fin (n-1) → ℕ),
      0 < l ∧ x l = x 0 ∧ Fan.Positive (p ∘ x) l ∧
      convexHull ℝ ((p ∘ x) '' Set.Iio l) = convexHull ℝ (Set.range p) ∧
      (∀ e, ∃ u ∈ grid m (t o) (alpha m), v e = (2*r*cos (alpha m)) • u) ∧
      (∀ i, a i ≤ b i ∧ b i < l) ∧ (∀ i ∈ T, a i < b i ∧ 0 < d i) ∧
      (∑ i ∈ T, d i) ≤ n-1 ∧
      (∑ i ∈ range l, B (p (x (i+1)) - p (x i))) + volume.real (convexHull ℝ (Set.range p)) ≤
        gapObjective l B (gapTotal T d (fun i => gapAtom (a i) (b i) (v i))) ∧
      ((∃ g, ∀ i ∈ T, g = a i ∨ g = b i) ∨
       (∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, a i = a j ∧ b i = a k ∧ b j = b k ∧
        ∀ z ∈ T, z = i ∨ z = j ∨ z = k)) := by
  have hsym : ∀ i j, adjacent m r p t i j → adjacent m r p t j i := by
    rintro i j ⟨a,ha,b,hb,h⟩
    exact ⟨b,hb,a,ha,h.symm⟩
  obtain ⟨hmin,hedge⟩ := packing_distances hm hp
  obtain ⟨ha,hb⟩ := alpha_bounds hm
  have hr := hp.1
  have hc := cos_pos_of_mem_Ioo (show alpha m ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,hb⟩)
  have hL : 0 < (2*r*cos (alpha m))^2 := by positivity
  obtain ⟨l,x,v,a,b,T,d,hl,hx,hpos,hhull,hv,rest⟩ :=
    crossing_clone (Nat.zero_lt_of_lt o.isLt) p _ hsym hp.2.2 hL hmin hedge B hB
  refine ⟨l,x,v,a,b,T,d,hl,hx,hpos,hhull,?_,rest⟩
  intro e
  obtain ⟨i,j,hne,hij,he⟩ := hv e
  obtain ⟨u,hu,hu'⟩ := (packing_normalize hm hp o).2.2 i j hne hij
  exact ⟨u,hu,by rw [he,hu',add_sub_cancel_left]⟩

end EvenHulls
