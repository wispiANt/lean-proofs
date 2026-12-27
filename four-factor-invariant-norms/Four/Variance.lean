module

public import Four.Positive

@[expose] public section
open Matrix Finset Zhang Recht
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
local notation "M" => Mat d K
local notation "J" => (univ.erase (0 : Fin n))

lemma count_nonzero (hn : 4 ≤ n) : ((J).card : ℝ) = (n-1 : ℝ) := by
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]

lemma direction_sum (hn : 4 ≤ n) (X : Fin n → M) {b : Fin n} (hb : b ≠ 0) :
    combine (direction b) X = X 0 + ((n:ℝ)/(n-2)) • X b -
      (2 / (n-2 : ℝ)) • ∑ a ∈ J, X a := by
  have g : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have e (a : Fin n) (ha : a ∈ J) :
      direction b a • X a = (if a = b then ((n:ℝ)/(n-2)) • X a else 0) -
        (2 / (n-2 : ℝ)) • X a := by
    have t := (mem_erase.mp ha).1
    by_cases h : a = b
    · subst a
      have s : (n : ℝ)/(n-2) - 2/(n-2) = 1 := by
        rw [← sub_div,div_self (by linarith : (n-2:ℝ) ≠ 0)]
      rw [ite_eq_left rfl,← sub_smul,s]
      simp [direction,interior]
    · simp [direction,interior,t,h,hb,neg_div]
  unfold combine
  rw [← sum_erase_add _ _ (mem_univ 0),sum_congr rfl e,sum_sub_distrib,
    sum_ite_eq',ite_eq_left (mem_erase.mpr ⟨hb,mem_univ _⟩),← Finset.smul_sum,
    show direction b 0 = 1 by simp [direction,interior],one_smul]
  abel

lemma square_mean {ι : Type*} (s : Finset ι) (X : ι → M) (A : M) (z r : ℝ)
    (hr : r * (s.card : ℝ) = 1) :
    r • (∑ i ∈ s, (A + z • X i)*(A + z • X i)) =
      (A + z • (r • ∑ i ∈ s, X i)) * (A + z • (r • ∑ i ∈ s, X i)) +
      z^2 • ((r • ∑ i ∈ s, X i * X i) - (r • ∑ i ∈ s, X i)*(r • ∑ i ∈ s, X i)) := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,sum_add_distrib,
    sum_const,← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,← Matrix.mul_sum,
    ← Matrix.sum_mul,smul_add,smul_smul,hr,one_smul]
  module

lemma cost_identity (hn : 4 ≤ n) (X : Fin n → M) :
    cost X = G (X 0) ((n-1:ℝ)⁻¹ • ∑ i ∈ J, X i)
      ((n-1:ℝ)⁻¹ • ∑ i ∈ J, X i * X i) ((n:ℝ)/(n-2)) := by
  have g : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n-1:ℝ) ≠ 0 := by linarith
  have h₂ : (n-2:ℝ) ≠ 0 := by linarith
  let A := X 0 - (2 / (n-2 : ℝ)) • ∑ a ∈ J, X a
  let z := (n:ℝ)/(n-2)
  have e (b : Fin n) (hb : b ∈ J) : combine (direction b) X = A + z • X b := by
    rw [direction_sum hn X (mem_erase.mp hb).1]
    unfold A z
    abel
  have t : A + z • ((n-1:ℝ)⁻¹ • ∑ i ∈ J, X i) = X 0 - (n-1:ℝ)⁻¹ • ∑ i ∈ J, X i := by
    have q : 2/(n-2:ℝ) - z*(n-1:ℝ)⁻¹ = (n-1:ℝ)⁻¹ := by unfold z; field_simp; ring
    unfold A
    rw [smul_smul]
    conv_rhs => rhs; rw [← q,sub_smul]
    abel
  unfold cost
  rw [sum_congr rfl (fun b hb => congrArg (fun W : M => W * W) (e b hb)),
    square_mean J X A z _ (by rw [count_nonzero hn,inv_mul_cancel₀ h₁]),t]
  rfl

theorem cost_cert (hn : 7 ≤ n) {X : Fin n → M} (hx : ∀ a, 0 ≤ X a) (hu : ∀ a, X a ≤ 1) :
    Cert (1 - cost X) (fun u => X 0 *ᵥ u = u → ∀ i, i ≠ 0 → X i *ᵥ u = 0) := by
  have h : 4 ≤ n := by omega
  have m : 0 < (J).card := by simp;omega
  let : Nonempty (↥J) := by obtain ⟨i,hi⟩ := card_pos.mp m; exact ⟨⟨i,hi⟩⟩
  have a := mean_majorant (fun i : ↥J => X i) (fun i => hx i) (fun i => hu i)
    (hx 0) (hu 0) (parameter_sq hn)
  dsimp only at a
  rw [Fintype.card_coe,count_nonzero h] at a
  rw [cost_identity h,← Finset.sum_attach J X,← Finset.sum_attach J (fun i => X i * X i)]
  exact a.change rfl fun u h e i hi => h e ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩

theorem large_bounds (hn : 7 ≤ n) {X : Fin n → M} (hx : ∀ a, 0 ≤ X a) (hu : ∀ a, X a ≤ 1) :
    -1 ≤ cubicForm X ∧ cubicForm X ≤ 1 := by
  have h := sub_nonneg.mp (cost_cert hn hx hu).pos
  have g := cost_bounds (by omega) hx hu
  exact ⟨(neg_le_neg h).trans g.1,g.2.trans h⟩

end
end UI4
