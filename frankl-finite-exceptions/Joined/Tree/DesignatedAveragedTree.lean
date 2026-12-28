module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Joined.Tree.MeanCharging

@[expose] public section

open Finset WindowMerge
open scoped BigOperators

namespace WindowTree

/-- Average the conditional node energies before applying the repair
charge. Concavity keeps the failure exponent on the unconditional
tilted failure probability. -/
theorem designated_averaged_energy {Ω : Type*} (S : Finset Ω) (w p R X Y : Ω → ℝ)
    (h : ℝ) (hh : 2 < h) (C B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (hp : ∀ x ∈ S, 0 ≤ p x)
    (hstep : ∀ x ∈ S, R x ≤ C*(X x+Y x)+B*(p x)^(2/h)) :
    (∑ x ∈ S, w x*R x) ≤
      C*((∑ x ∈ S, w x*X x)+(∑ x ∈ S, w x*Y x))+
        B*(∑ x ∈ S, w x*p x)^(2/h) := by
  have hα₀ : 0 ≤ 2/h := by positivity
  have hα₁ : 2/h ≤ 1 := by
    exact (div_le_one (by linarith : 0 < h)).mpr hh.le
  have hj := (Real.concaveOn_rpow hα₀ hα₁).le_map_sum hw hn
    (fun x hx => (show p x ∈ Set.Ici 0 from hp x hx))
  calc
    _ ≤ ∑ x ∈ S, w x*(C*(X x+Y x)+B*(p x)^(2/h)) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hstep x hx) (hw x hx)
    _ = C*((∑ x ∈ S, w x*X x)+(∑ x ∈ S, w x*Y x))+
        B*(∑ x ∈ S, w x*(p x)^(2/h)) := by
      simp only [mul_add,sum_add_distrib,mul_left_comm _ C,mul_left_comm _ B,← mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hB)

/-- Integrate the conditional leaf and merger inequalities over the
designation experiment first. A branch bound for the resulting
averaged charges then gives the required row-averaged mean. -/
theorem designated_averaged_tree_mean {Ω : Type*} (S : Finset Ω)
    (w : Ω → ℝ) (leaf : Ω → ℕ → ℝ) (mean charge : Ω → MergeShape → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) (hn : ∑ u ∈ S, w u = 1)
    (tree : MergeShape) (hr : 0 < tree.rows) (J q : ℕ) (hq : 0 < q)
    (B : ℝ)
    (hleaf : ∀ u ∈ S, ∀ extra, leaf u extra ≤
      mean u (.leaf extra)+charge u (.leaf extra)*(.leaf extra : MergeShape).rows)
    (hstep : ∀ u ∈ S, ∀ l r, mean u l+mean u r ≤
      mean u (.split l r)+charge u (.split l r)*(.split l r : MergeShape).rows)
    (hroot : ∀ u ∈ S, mean u tree ≤ ((J*tree.rows/q : ℕ) : ℝ)+1)
    (hbranch : maximumBranchCharge (fun node => ∑ u ∈ S, w u*charge u node) tree ≤ B) :
    (∑ u ∈ S, w u*groupedLeafSum (leaf u) tree)/(tree.rows : ℝ) ≤
      (J : ℝ)/q+1/(tree.rows : ℝ)+B := by
  let E (f : Ω → ℝ) := ∑ u ∈ S, w u*f u
  let lmean (extra : ℕ) := E (fun u => leaf u extra)
  let avg (t : MergeShape) := E (fun u => mean u t)
  let cost (t : MergeShape) := E (fun u => charge u t)
  have hcomm (t : MergeShape) : groupedLeafSum lmean t = E (fun u => groupedLeafSum (leaf u) t) := by
    induction t with
    | leaf extra => rfl
    | split l r hl hr =>
      simp only [groupedLeafSum] at hl hr ⊢
      rw [hl,hr]
      simp only [E,mul_add,sum_add_distrib]
  have hleaf' (extra : ℕ) : lmean extra ≤ avg (.leaf extra)+cost (.leaf extra)*(.leaf extra : MergeShape).rows := by
    simp only [lmean,avg,cost,E,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    simpa only [mul_add,← mul_assoc] using mul_le_mul_of_nonneg_left (hleaf u hu extra) (hw u hu)
  have hstep' (l r : MergeShape) : avg l+avg r ≤ avg (.split l r)+cost (.split l r)*(.split l r : MergeShape).rows := by
    simp only [avg,cost,E,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    simpa only [mul_add,← mul_assoc] using mul_le_mul_of_nonneg_left (hstep u hu l r) (hw u hu)
  have hroot' : avg tree ≤ ((J*tree.rows/q : ℕ) : ℝ)+1 := by
    dsimp only [avg,E]
    calc
      _ ≤ ∑ u ∈ S, w u*(((J*tree.rows/q : ℕ) : ℝ)+1) :=
        sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hroot u hu) (hw u hu)
      _ = _ := by rw [← sum_mul,hn,one_mul]
  have hlocal := grouped_tree_mean tree avg (fun t => cost t*t.rows) lmean
    (fun extra => cost (.leaf extra)*(.leaf extra : MergeShape).rows) 0 1
    (fun extra => by simpa only [zero_mul,one_mul,zero_add] using hleaf' extra) hstep'
  have hcost := (bound_weighted_node_charges tree cost).trans
    (mul_le_mul_of_nonneg_right hbranch (Nat.cast_nonneg (α := ℝ) tree.rows))
  have hr' : (0 : ℝ) < tree.rows := by exact_mod_cast hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbudget : ((J*tree.rows/q : ℕ) : ℝ) ≤ (J : ℝ)/q*tree.rows := by
    have h : ((J*tree.rows/q : ℕ) : ℝ)*q ≤ (J : ℝ)*tree.rows := by
      exact_mod_cast Nat.div_mul_le_self (J*tree.rows) q
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hq').mpr h
  apply (div_le_iff₀ hr').mpr
  have hcast : 1/(tree.rows : ℝ)*tree.rows = 1 := div_mul_cancel₀ _ hr'.ne'
  simp only [add_mul,hcast]
  simp only [zero_mul,one_mul,zero_add,hcomm,E] at hlocal
  linarith only [hlocal,hcost,hroot',hbudget]

end WindowTree
