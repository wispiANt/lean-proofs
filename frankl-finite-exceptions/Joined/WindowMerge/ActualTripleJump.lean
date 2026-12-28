module

public import Joined.WindowMerge.MergeOrientation
public import Joined.WindowMerge.TripleMergeJump

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- For distinct first and second labels this is the remaining label. -/
def orientationOutside (a b : Fin 3) : Fin 3 :=
  if a = tripleFirst then (if b = tripleSecond then tripleThird else tripleSecond)
  else if a = tripleSecond then (if b = tripleFirst then tripleThird else tripleFirst)
  else if b = tripleFirst then tripleSecond else tripleFirst

def tripleOrientationJoint (v : Fin 3 → ℝ) (κ s t : ℝ) (a b : Fin 3) : ℝ :=
  if a = b then 0 else mergeOrientationMass κ s (s+t) (v a) (v b) (v (orientationOutside a b))

private theorem triple_orientation_joint_total (v : Fin 3 → ℝ) (κ s t : ℝ) :
    (∑ a, ∑ b, tripleOrientationJoint v κ s t a b) = 1 := by
  have h₀ : tripleFirst = 0 := rfl
  have h₁ : tripleSecond = 1 := rfl
  have h₂ : tripleThird = 2 := rfl
  simp [Fin.sum_univ_three,tripleOrientationJoint,orientationOutside,h₀,h₁,h₂,merge_orientation_mass]
  ring

private theorem triple_orientation_joint_close (v : Fin 3 → ℝ) (κ s t τ : ℝ)
    (hκ : 0 ≤ κ) (hv : ∀ a, |v a| ≤ τ) (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (a b : Fin 3) (hab : a ≠ b) :
    |tripleOrientationJoint v κ s t a b-1/6| ≤ 1/200 := by
  rw [tripleOrientationJoint,ite_eq_right hab,merge_orientation_mass]
  have hgap (i j : Fin 3) : |v i-v j| ≤ 2*τ := by
    have h := abs_add_le (v i) (-v j)
    rw [← sub_eq_add_neg,abs_neg] at h
    linarith only [h,hv i,hv j]
  have hsum :
      |s*(v a-v (orientationOutside a b))+t*(v b-v (orientationOutside a b))| ≤
        (|s|+|t|)*(2*τ) := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hgap _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hgap _ _) (abs_nonneg _))
  rw [show (1-κ*(s*(v a-v (orientationOutside a b))+t*(v b-v (orientationOutside a b))))/6-1/6 =
    -κ*(s*(v a-v (orientationOutside a b))+t*(v b-v (orientationOutside a b)))/6 by ring,
    abs_div,abs_mul,abs_neg,abs_of_nonneg hκ]
  norm_num
  have hh := (mul_le_mul_of_nonneg_left hsum hκ).trans (by rw [← mul_assoc])
  linarith

/-- Geometric properties of the actual conditional orientation law. -/
theorem actual_triple_orientation_geometry
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ τ s t : ℝ) (hκ : 0 ≤ κ)
    (hv : ∀ i a, |v i a| ≤ τ) (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100) :
    let J := fun i => tripleOrientationJoint (v i) κ s t
    (∀ i a b, 0 ≤ J i a b) ∧
    (∀ i a, J i a a = 0) ∧
    (∀ i a b, a ≠ b → |J i a b-1/6| ≤ 1/200) ∧
    (∀ i, ∑ a, ∑ b, J i a b = 1) ∧
    (∀ i a, 1/4 ≤ ∑ b, J i a b) ∧
    (∀ i b, 1/4 ≤ ∑ a, J i a b) := by
  let J := fun i => tripleOrientationJoint (v i) κ s t
  let μ := fun i a => ∑ b, J i a b
  let ν := fun i b => ∑ a, J i a b
  have hdiag (i : Fin n) (a : Fin 3) : J i a a = 0 := by simp [J,tripleOrientationJoint]
  have hc (i : Fin n) (a b : Fin 3) (hab : a ≠ b) : |J i a b-1/6| ≤ 1/200 :=
    triple_orientation_joint_close (v i) κ s t τ hκ (hv i) hclip a b hab
  have hb (i : Fin n) (a b : Fin 3) (hab : a ≠ b) : 1/6-1/200 ≤ J i a b :=
    by linarith only [(abs_le.mp (hc i a b hab)).1]
  have hn (i : Fin n) (a b : Fin 3) : 0 ≤ J i a b := by
    by_cases h : a = b
    · subst b
      rw [hdiag]
    · linarith only [hb i a b h]
  have hμ (i : Fin n) (a : Fin 3) : 1/4 ≤ μ i a := by
    change 1/4 ≤ ∑ b, J i a b
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rw [Fin.sum_univ_three] <;>
      first
      | linarith only [hdiag i 0,hb i 0 1 (by decide),hb i 0 2 (by decide)]
      | linarith only [hdiag i 1,hb i 1 0 (by decide),hb i 1 2 (by decide)]
      | linarith only [hdiag i 2,hb i 2 0 (by decide),hb i 2 1 (by decide)]
  have hν (i : Fin n) (b : Fin 3) : 1/4 ≤ ν i b := by
    change 1/4 ≤ ∑ a, J i a b
    have ha : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> rw [Fin.sum_univ_three] <;>
      first
      | linarith only [hdiag i 0,hb i 1 0 (by decide),hb i 2 0 (by decide)]
      | linarith only [hdiag i 1,hb i 0 1 (by decide),hb i 2 1 (by decide)]
      | linarith only [hdiag i 2,hb i 0 2 (by decide),hb i 1 2 (by decide)]
  exact ⟨hn,hdiag,hc,fun i => triple_orientation_joint_total (v i) κ s t,hμ,hν⟩

/-- The jump operator for the actual six-orientation law on a fixed set
of disjoint triples. -/
theorem actual_triple_product_jump_L2
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ τ s t : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hv : ∀ i a, |v i a| ≤ τ) (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (g : RepeatedStates (Fin 3) n → ℝ) :
    let J := fun i => tripleOrientationJoint (v i) κ s t
    let μ := fun i a => ∑ b, J i a b
    let ν := fun i b => ∑ a, J i a b
    let T := fun i => normalizedJoint (μ i) (ν i) (J i)
    let K := fun i => normalizedJoint (μ i) (ν i) (tripleJumpKernel (v i) κ)
    vectorL2 (matrixAct (repeatedJumpKernel n T K) g) ≤ 80*κ*τ*vectorL2 g := by
  obtain ⟨hn,hdiag,hc,hm,hμ,hν⟩ := actual_triple_orientation_geometry n v κ τ s t hκ hv hclip
  let J := fun i => tripleOrientationJoint (v i) κ s t
  let μ := fun i a => ∑ b, J i a b
  let ν := fun i b => ∑ a, J i a b
  exact triple_product_jump_L2 n J v μ ν κ τ hκ hτ hv hn hdiag hc (fun _ _ => rfl)
    (fun _ _ => rfl) hm hμ hν g


end
end WindowMerge
