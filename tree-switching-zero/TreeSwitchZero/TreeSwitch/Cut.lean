/- Adapted from tree-switching. Local import paths moved under TreeSwitchZero. -/
module
public import TreeSwitchZero.TreeSwitch.Target

@[expose] public section
namespace TreeSwitch.Cut
open Finset Matrix Module
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V) (H : Finset V)
  (x : V → ℝ) (l : ℝ)

/-- The root points to itself. Its loop is absent, so it has no active parent. -/
def start (i : V) := x i ≠ 0 ∧ ¬ (G.Adj i (p i) ∧ x (p i) ≠ 0)

def outgoing (i : V) :=
  i ∉ H ∧ p i ∈ H ∧ G.Adj i (p i) ∧ x i ≠ 0 ∧ x (p i) ≠ 0

def inactiveRow (i : V) := x i = 0 ∧ ∃ j, G.Adj i j ∧ x j ≠ 0

def subA : Matrix ↥H ↥H ℝ := (G.adjMatrix ℝ).submatrix (Subtype.val : ↥H → V) Subtype.val

def residual := (subA G H).mulVecLin - l • LinearMap.id

def extCoord (i : V) : (↥H → ℝ) →ₗ[ℝ] ℝ :=
  if h : i ∈ H then LinearMap.proj ⟨i,h⟩ else 0

omit [Fintype V] in
lemma ext_inside {i : V} (hi : i ∈ H) (y : ↥H → ℝ) :
    extCoord H i y = y ⟨i,hi⟩ := by simp [extCoord, hi]

omit [Fintype V] in
lemma ext_outside {i : V} (hi : i ∉ H) (y : ↥H → ℝ) :
    extCoord H i y = 0 := by simp [extCoord, hi]

lemma induced_sum (y : ↥H → ℝ) (i : ↥H) :
    (subA G H *ᵥ y) i = ∑ j, G.adjMatrix ℝ i.val j * extCoord H j y := by
  let f := fun j => G.adjMatrix ℝ i.val j * extCoord H j y
  have e : ∑ j ∈ H, f j = ∑ j, f j :=
    sum_subset (subset_univ _) fun j _ hj => by simp [f, ext_outside H hj]
  change _ = ∑ j, f j
  rw [← e, sum_subtype H (fun _ => Iff.rfl)]
  exact sum_congr rfl fun j _ => by simp [f, ext_inside H j.property, subA]

/-- At a non-start vertex use one row, either pinning an inactive
coordinate to zero or equating the scales along the parent edge. -/
def firstRow (i : V) : (↥H → ℝ) →ₗ[ℝ] ℝ :=
  if x i = 0 then extCoord H i else
    x (p i) • extCoord H i - x i • extCoord H (p i)

lemma cut_equations (orient : ∀ i j, G.Adj i j → p i = j ∨ p j = i)
    (hx : G.adjMatrix ℝ *ᵥ x = l • x) (y : ↥H → ℝ)
    (h₁ : ∀ i ∈ H, ¬ start G p x i → firstRow p H x i y = 0)
    (h₂ : ∀ i, outgoing G p H x i → extCoord H (p i) y = 0)
    (h₃ : ∀ i : ↥H, inactiveRow G x i → residual G H l y i = 0) :
    y ∈ (residual G H l).ker := by
  let z := fun i => extCoord H i y
  have hz (i : V) (hi : x i = 0) : z i = 0 := by
    by_cases h : i ∈ H
    · simpa [firstRow, hi, z] using h₁ i h (fun hs => hs.1 hi)
    exact ext_outside H h y
  have edge (i : V) (h : G.Adj i (p i)) :
      x (p i) * z i = x i * z (p i) := by
    by_cases a : x i = 0
    · rw [hz i a, a, zero_mul, mul_zero]
    by_cases b : x (p i) = 0
    · rw [hz _ b, b, zero_mul, mul_zero]
    by_cases hi : i ∈ H
    · have r := h₁ i hi (fun hs => hs.2 ⟨h,b⟩)
      simpa [firstRow, a, sub_eq_zero, z] using r
    have c : z (p i) = 0 := by
      by_cases hp : p i ∈ H
      · exact h₂ i ⟨hi,hp,h,a,b⟩
      exact ext_outside H hp y
    rw [c, show z i = 0 from ext_outside H hi y, mul_zero, mul_zero]
  apply LinearMap.mem_ker.mpr
  funext i
  by_cases r : inactiveRow G x i
  · exact h₃ i r
  change (subA G H *ᵥ y) i - l * y i = 0
  rw [sub_eq_zero, induced_sum, ← ext_inside H i.property y]
  change (∑ j, G.adjMatrix ℝ i.val j * z j) = l * z i
  by_cases a : x i = 0
  · rw [hz i a, mul_zero]
    refine sum_eq_zero fun j _ => ?_
    by_cases h : G.Adj i j
    · have b : x j = 0 := by by_contra hn; exact r ⟨a,j,h,hn⟩
      rw [hz j b, mul_zero]
    simp [SimpleGraph.adjMatrix_apply, h]
  apply mul_left_cancel₀ a
  have he := congrFun hx i.val
  change (∑ j, G.adjMatrix ℝ i.val j * x j) = l * x i at he
  calc
    _ = z i * ∑ j, G.adjMatrix ℝ i.val j * x j := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : G.Adj i j
      · have e : x i * z j = x j * z i := by
          rcases orient i j h with hp | hp
          · simpa [hp] using (edge i (by rwa [hp])).symm
          simpa [hp] using edge j (by rw [hp]; exact h.symm)
        simp only [SimpleGraph.adjMatrix_apply, ite_true, h, one_mul]
        exact e.trans (mul_comm _ _)
      simp [SimpleGraph.adjMatrix_apply, h]
    _ = _ := by rw [he]; unfold z; ring

/-- No connectivity or closure assumption on H. Entering edges are
charged at their child. Leaving edges are indexed by the outside child. -/
theorem cut_rank (orient : ∀ i j, G.Adj i j → p i = j ∨ p j = i)
    (hx : G.adjMatrix ℝ *ᵥ x = l • x) :
    (H.filter (start G p x)).card ≤ finrank ℝ (residual G H l).ker +
      (univ.filter (outgoing G p H x)).card + (H.filter (inactiveRow G x)).card := by
  let I := H.filter (fun i => ¬ start G p x i)
  let J := univ.filter (outgoing G p H x)
  let K := H.filter (inactiveRow G x)
  let row : (↥I ⊕ ↥J ⊕ ↥K) → ((↥H → ℝ) →ₗ[ℝ] ℝ)
    | .inl i => firstRow p H x i
    | .inr (.inl i) => extCoord H (p i)
    | .inr (.inr i) => (extCoord H i).comp (residual G H l)
  let f := LinearMap.pi row
  have hker : f.ker ≤ (residual G H l).ker := by
    intro y hy
    have h := LinearMap.mem_ker.mp hy
    apply cut_equations G p H x l orient hx y
    · intro i hi hn
      exact congrFun h (.inl ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩)
    · intro i hi
      exact congrFun h (.inr (.inl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
    · intro i hi
      rw [← ext_inside H i.property (residual G H l y)]
      exact congrFun h (.inr (.inr ⟨i,mem_filter.mpr ⟨i.property,hi⟩⟩))
  have a := f.finrank_range_add_finrank_ker
  have b := f.range.finrank_le
  have c := Submodule.finrank_mono hker
  rw [finrank_pi, Fintype.card_coe] at a
  rw [finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at b
  have d := card_filter_add_card_filter_not (s := H) (start G p x)
  unfold I J K at b
  linarith only [a,b,c,d]

end
end TreeSwitch.Cut
