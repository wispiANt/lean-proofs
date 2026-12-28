module

public import Joined.NodeOrder

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_repair_union {n a b : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L J q : ℕ)
    (h₀ ε P : ℝ) (D : Family n) (X Y : Row n) (hd : Disjoint X Y)
    (hx : nodeRepair I c K g L h₀ ε P D a (J*a/q) X)
    (hy : nodeRepair I c K g L h₀ ε P D b (J*b/q) Y) :
    nodeRepair I c K g L h₀ ε P D (a+b) (J*(a+b)/q) (X ∪ Y) := by
  obtain ⟨U,V,hU,dU,pU,eU⟩ := hx
  obtain ⟨W,Z,hW,dW,pW,eW⟩ := hy
  let T : Fin (a+b) → Row n := Fin.addCases U W
  let R : Fin (a+b) → Row n := Fin.addCases V Z
  have hTX (i : Fin a) : U i ⊆ X := fun z hz => (hU z).2 ⟨i,hz⟩
  have hTY (i : Fin b) : W i ⊆ Y := fun z hz => (hW z).2 ⟨i,hz⟩
  refine ⟨T,R,?_,?_,?_,?_⟩
  · intro z
    rw [mem_union,hU,hW]
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact ⟨Fin.castAdd b i, by simpa [T] using hi⟩
      · exact ⟨Fin.natAdd a i, by simpa [T] using hi⟩
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.addCases ?_ ?_ i
      · exact fun j hj => Or.inl ⟨j, by simpa [T] using hj⟩
      · exact fun j hj => Or.inr ⟨j, by simpa [T] using hj⟩
  · intro i j
    refine Fin.addCases ?_ ?_ i
    · intro x
      refine Fin.addCases ?_ ?_ j
      · intro y h
        simpa [T] using dU x y (fun hxy => h (congrArg (Fin.castAdd b) hxy))
      · intro y _
        simpa [T] using (hd.mono (hTX x) (hTY y))
    · intro x
      refine Fin.addCases ?_ ?_ j
      · intro y _
        simpa [T] using (hd.symm.mono (hTY x) (hTX y))
      · intro y h
        simpa [T] using dW x y (fun hxy => h (congrArg (Fin.natAdd a) hxy))
  · intro i
    exact Fin.addCases (fun x => by simpa [T,R] using pU x)
      (fun y => by simpa [T,R] using pW y) i
  · rw [Fin.sum_univ_add, Nat.mul_add]
    apply le_trans _ Nat.div_add_div_le_add_div
    simpa [T,R] using add_le_add eU eW

end Window.Pairs
