/- Adapted from tree-switching. Local import paths moved under TreeSwitchZero. -/
module
public import TreeSwitchZero.TreeSwitch.Target

@[expose] public section
namespace TreeSwitch
open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def D (s : V → ℤˣ) : Matrix V V ℝ :=
  diagonal fun i => ((s i : ℤ) : ℝ)

noncomputable def switched (A : Matrix V V ℝ) (s : V → ℤˣ) := D s * A * D s

lemma switched_entry (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤˣ) (i j : V) :
    switched (G.adjMatrix ℝ) s i j =
      if G.Adj i j then ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ) else 0 := by
  simp only [switched, D, mul_diagonal, diagonal_mul, SimpleGraph.adjMatrix_apply]
  split <;> simp

lemma D_sq (s : V → ℤˣ) : D s * D s = 1 := by
  unfold D
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

variable (A : Matrix V V ℝ) (s : V → ℤˣ)

lemma switched_charpoly : (switched A s).charpoly = A.charpoly := by
  rw [switched, charpoly_mul_comm, ← mul_assoc, D_sq, one_mul]

def MainAt (M : Matrix V V ℝ) (l : ℝ) : Prop :=
  ∃ y : V → ℝ, M.mulVec y = l • y ∧ (∑ i, y i) ≠ 0

lemma hits_iff_main (l : ℝ) : Hits A s l ↔ MainAt (switched A s) l := by
  have inv (x : V → ℝ) : (D s).mulVec ((D s).mulVec x) = x := by
    rw [mulVec_mulVec, D_sq, one_mulVec]
  have sumD (x : V → ℝ) :
      (∑ i, ((s i : ℤ) : ℝ) * x i) = ∑ i, (D s).mulVec x i := by
    simp only [D, mulVec_diagonal]
  constructor
  · rintro ⟨x,hx,hn⟩
    refine ⟨(D s).mulVec x, ?_, (sumD x).symm ▸ hn⟩
    rw [switched, ← mulVec_mulVec, inv, ← mulVec_mulVec, hx, mulVec_smul]
  · rintro ⟨y,hy,hn⟩
    refine ⟨(D s).mulVec y, ?_, by rwa [sumD, inv]⟩
    rw [switched, ← mulVec_mulVec, ← mulVec_mulVec] at hy
    rw [← inv (A.mulVec _), hy, mulVec_smul]

noncomputable def nonMain (M : Matrix V V ℝ) : Multiset ℝ := by
  classical
  exact M.charpoly.roots.filter (fun l => ¬ MainAt M l)

theorem missed_eq_nonMain : missed A s = nonMain (switched A s) := by
  classical
  simp only [missed, nonMain, switched_charpoly, hits_iff_main]
end TreeSwitch
