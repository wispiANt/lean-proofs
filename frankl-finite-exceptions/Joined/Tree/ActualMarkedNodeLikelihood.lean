module

public import Joined.Tree.ActualDesignatedExponential
public import Joined.Tree.ActualMarkedCyclicForest
public import Joined.Tree.DesignatedMarkedOccupancy

@[expose] public section

open Finset Window WindowMerge LastTools
open scoped BigOperators Pointwise

namespace WindowTree

/-- The actual slot counts give both node likelihood second
moments in their separate part sizes. -/
theorem actual_marked_node_likelihood {m N slots r K g L : ℕ}
    (label : Fin slots ↪ Fin N) (marks : ℕ) (hmark : marks ≤ slots) (hmarkr : marks ≤ r)
    (M : Row m) (hM : M.card ≤ r) (t s v : MergeShape) (j : ℕ)
    (hfit : designatedForestFits t s j v) (htr : r ≤ 3*t.rows) (hsr : r ≤ 3*s.rows)
    (hr : 0 < r) (hK : 96 ≤ K) (hg : 96 ≤ g) (hb : 5*v.rows ≤ 3*r)
    (hLI : 20*L ≤ K) (hLO : 20*L ≤ g)
    (hm : 19*(r*K) ≤ 20*m) (hN : 19*(r*g) ≤ 20*N)
    (a : Fin m → ℝ) (b : Fin N → ℝ) (ha : ∀ x, 0 ≤ a x) (hb' : ∀ y, 0 ≤ b y)
    (σ τ D : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hIa : ∀ x y, 128*σ*|a x-a y| ≤ D) (hOa : ∀ x y, 128*τ*|b x-b y| ≤ D) :
    let T := designatedMarkedSlots label marks
    let R := designatedForestNode label t s j v
    let i := (T∩R).card
    let w (x : Fin m) := 1+σ*(K : ℝ)*a x
    let u (x : Fin N) := 1+τ*(g : ℝ)*b x
    let C := 64*12*(1+Real.exp D+D)*16^2
    let X := C*v.rows*(σ^2*(∑ x,(a x)^2)/(r : ℝ))
    let Y := C*v.rows*(τ^2*(∑ x,(b x)^2)/(r : ℝ))
    let Q (S : Row m) := Real.exp (logCellLikelihood univ w M.card 0 S)
    let P (S : Row N) := Real.exp (logCellLikelihood univ u (T.card-i) i S)
    (𝔼 S ∈ slice m (v.rows*(K-L)), (Q S/smean univ (v.rows*(K-L)) Q-1)^2) ≤ Real.exp X-1 ∧
    (𝔼 S ∈ slice N (v.rows*(g+L)), (P S/smean univ (v.rows*(g+L)) P-1)^2) ≤ Real.exp Y-1 := by
  intro T R i w u C X Y Q P
  have hpos (v : MergeShape) : 0 < v.rows := by
    induction v with
    | leaf n => exact Nat.succ_pos n
    | split l r hl hr => exact Nat.add_pos_left hl r.rows
  have uI : (Ico j (j+v.rows)).card = v.rows := by simp
  refine ⟨?_,?_⟩
  · exact marked_nonroot_likelihood_second_moment (rows := t.rows) (k := v.rows*(K-L))
      (i := 0) (j := M.card) (Ico j (j+v.rows)) uI
      ⟨j,mem_Ico.mpr ⟨le_rfl,by have := hpos v; omega⟩⟩ htr (Nat.zero_le _)
      (by simpa only [add_zero] using hM) hr hK hb hLI hm le_rfl
      (Nat.mul_le_mul_left _ (by omega)) a ha σ D hσ hD hIa
  · rcases hfit with ht | ⟨hs,hs'⟩
    · have hj : j < t.rows := by have := hpos v; omega
      simpa only [T,R,i,w,u,C,Y,P,designatedMarkedSlots,designatedForestNode,hj,ite_true] using
        cyclic_outside_likelihood_budget (r := r) (b := v.rows) (g := g) (L := L)
          label (hpos t) hmark j (hpos v) hr htr hmarkr hg hb hLO hN b hb' τ D hτ hD hOa
    · have hj : ¬j < t.rows := by omega
      simpa only [T,R,i,w,u,C,Y,P,designatedMarkedSlots,designatedForestNode,hj,ite_false] using
        cyclic_outside_likelihood_budget (r := r) (b := v.rows) (g := g) (L := L)
          label (hpos s) hmark (j-t.rows) (hpos v) hr hsr hmarkr hg hb hLO hN b hb' τ D hτ hD hOa

end WindowTree
