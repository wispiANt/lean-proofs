module

public import SavEight.Reversal

@[expose] public section

/-!
# The quantities `S4, S6, S8, K3, K4, Y, Θ, X` after the reversal
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

namespace Tri
variable {A : Matrix V V ℚ} {a b c : V} (t : Tri A a b c)
include t

/-- The triangle may be read from any of its vertices. -/
theorem rot : Tri A b c a := ⟨t.sign, t.dr, t.bc, t.ca, t.ab⟩

omit t in
theorem rev_rot : rev A b c a = rev A a b c := by
  ext i j; simp only [rev]
  have e : ∀ x : V, (x = b ∨ x = c ∨ x = a) ↔ (x = a ∨ x = b ∨ x = c) := fun x => by tauto
  simp only [e]
omit t in
theorem E_rot : mE A b c a = mE A a b c := by simp only [mE, rev_rot]
omit t in
theorem out_rot : out b c a = out a b c := by
  ext k; simp only [out, mem_filter, mem_univ, true_and]; tauto

theorem cases (i : V) : i = a ∨ i = b ∨ i = c ∨ i ∈ out a b c := by
  simp only [out, mem_filter, mem_univ, true_and]; tauto

/-! ### Entrywise sums -/

theorem sum_E : ∑ i, ∑ j, mE A a b c i j = 0 := by
  rw [t.cross_sum _ t.E_symm fun _ _ h => h, sum_eq_zero, mul_zero]
  intro k hk; rw [t.E_a hk, t.E_b hk, t.E_c hk]; ring

theorem sum_E2 : ∑ i, ∑ j, mE A a b c i j ^ 2 = 48 * (ord V - 3) := by
  rw [t.cross_sum _ (fun i j => by rw [t.E_symm]) (fun i j h => by rw [h]; ring),
    t.out_sum _ 24 0 0 0 (-8) (-8) (-8) 0]
  · ring
  · intro k hk; obtain ⟨h1, h2, h3⟩ := t.sqs hk
    rw [t.E_a hk, t.E_b hk, t.E_c hk]
    linear_combination 8 * h1 + 8 * h2 + 8 * h3

/-- The entries of `E` are `0` and `± 4`. -/
theorem E_cube (i j : V) : mE A a b c i j ^ 3 = 16 * mE A a b c i j := by
  have key : ∀ k ∈ out a b c, ∀ u, mE A a b c k u ^ 3 = 16 * mE A a b c k u := by
    intro k hk u
    obtain ⟨h1, h2, h3⟩ := t.sqs hk
    rcases t.cases u with rfl | rfl | rfl | hu
    · rw [t.E_a hk]
      linear_combination (8 * A k c - 24 * A k b) * h3 + (24 * A k c - 8 * A k b) * h2
    · rw [t.E_b hk]
      linear_combination (8 * A k a - 24 * A k c) * h1 + (24 * A k a - 8 * A k c) * h3
    · rw [t.E_c hk]
      linear_combination (8 * A k b - 24 * A k a) * h2 + (24 * A k b - 8 * A k a) * h1
    · rw [t.E_out hk hu]; ring
  rcases t.cases i with rfl | rfl | rfl | hi
  · rcases t.cases j with rfl | rfl | rfl | hj
    · rw [t.E_diag]; ring
    · rw [t.E_ab]; ring
    · rw [t.E_symm, t.E_ca]; ring
    · rw [t.E_symm]; exact key j hj _
  · rcases t.cases j with rfl | rfl | rfl | hj
    · rw [t.E_symm, t.E_ab]; ring
    · rw [t.E_diag]; ring
    · rw [t.E_bc]; ring
    · rw [t.E_symm]; exact key j hj _
  · rcases t.cases j with rfl | rfl | rfl | hj
    · rw [t.E_ca]; ring
    · rw [t.E_symm, t.E_bc]; ring
    · rw [t.E_diag]; ring
    · rw [t.E_symm]; exact key j hj _
  · exact key i hi j

theorem M_apply (i j : V) : mM (rev A a b c) i j =
    ord V * (if i = j then 1 else 0) - 1 + mE A a b c i j := by rw [t.E_apply]; ring

theorem S4_rev : S4 (rev A a b c) = ord V ^ 2 * (ord V - 1) + 48 * (ord V - 3) := by
  have e : ∀ i j, mM (rev A a b c) i j ^ 2 =
      1 + (if i = j then (ord V - 1) ^ 2 - 1 else 0) + mE A a b c i j ^ 2 - 2 * mE A a b c i j := by
    intro i j; rw [t.M_apply]
    by_cases h : i = j
    · subst h; simp only [ite_true, t.E_diag]; ring
    · simp only [ite_eq_right h]; ring
  simp only [S4, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, t.sum_E, t.sum_E2, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

theorem K3_rev : K3 (rev A a b c) =
    ord V * (ord V - 1) ^ 3 - ord V * (ord V - 1) - 144 * (ord V - 3) := by
  have e : ∀ i j, mM (rev A a b c) i j ^ 3 =
      -1 + (if i = j then (ord V - 1) ^ 3 + 1 else 0) - 3 * mE A a b c i j ^ 2 + 19 * mE A a b c i j := by
    intro i j; rw [t.M_apply]
    have := t.E_cube i j
    by_cases h : i = j
    · subst h; simp only [ite_true, t.E_diag]; ring
    · simp only [ite_eq_right h]; linear_combination this
  simp only [K3, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, t.sum_E, t.sum_E2, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

theorem K4_rev : K4 (rev A a b c) =
    ord V * (ord V - 1) ^ 4 + ord V * (ord V - 1) + 1056 * (ord V - 3) := by
  have e : ∀ i j, mM (rev A a b c) i j ^ 4 =
      1 + (if i = j then (ord V - 1) ^ 4 - 1 else 0) + 22 * mE A a b c i j ^ 2 - 68 * mE A a b c i j := by
    intro i j; rw [t.M_apply]
    have := t.E_cube i j
    by_cases h : i = j
    · subst h; simp only [ite_true, t.E_diag]; ring
    · simp only [ite_eq_right h]; linear_combination (mE A a b c i j - 4) * this
  simp only [K4, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, t.sum_E, t.sum_E2, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

/-! ### The square of `E` -/

theorem D_symm (i j : V) : (mE A a b c * mE A a b c) j i = (mE A a b c * mE A a b c) i j := by
  simp only [Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [t.E_symm j k, t.E_symm k i]; ring

theorem D_aa : (mE A a b c * mE A a b c) a a = 8 * (ord V - 3) := by
  rw [Matrix.mul_apply, t.split, t.E_diag, t.E_ab, t.E_ca, t.out_sum _ 8 0 0 0 0 (-8) 0 0]
  · ring
  · intro k hk; obtain ⟨h1, h2, h3⟩ := t.sqs hk
    rw [t.E_symm k a, t.E_a hk]; linear_combination 4 * h2 + 4 * h3

theorem D_ab : (mE A a b c * mE A a b c) a b = -4 * (ord V - 3) := by
  rw [Matrix.mul_apply, t.split, t.E_diag, t.E_ab, t.E_diag, t.E_symm b c, t.E_bc,
    t.out_sum _ (-4) 0 0 0 (-4) 4 4 0]
  · ring
  · intro k hk; obtain ⟨h1, h2, h3⟩ := t.sqs hk
    rw [t.E_symm k a, t.E_a hk, t.E_b hk]; linear_combination (-4) * h3

theorem D_ka {k : V} (hk : k ∈ out a b c) : (mE A a b c * mE A a b c) k a = 0 := by
  rw [Matrix.mul_apply, t.split, t.E_diag, t.E_symm a b, t.E_ab, t.E_ca, sum_eq_zero]
  · ring
  · intro j hj; rw [t.E_out hk hj]; ring

theorem D_kl {k l : V} (hk : k ∈ out a b c) (_hl : l ∈ out a b c) :
    (mE A a b c * mE A a b c) k l = mE A a b c k a * mE A a b c l a
      + mE A a b c k b * mE A a b c l b + mE A a b c k c * mE A a b c l c := by
  rw [Matrix.mul_apply, t.split, sum_eq_zero, t.E_symm l a, t.E_symm l b, t.E_symm l c]
  · ring
  · intro j hj; rw [t.E_out hk hj]; ring

theorem D_ca : (mE A a b c * mE A a b c) c a = -4 * (ord V - 3) := by
  have := t.rot.rot.D_ab; simpa only [E_rot] using this
theorem D_ba : (mE A a b c * mE A a b c) b a = -4 * (ord V - 3) := by rw [t.D_symm, t.D_ab]

/-- `E` has only the eigenvalues `0` and `± 2 √(3 (n - 3))`. -/
theorem cube : mE A a b c * mE A a b c * mE A a b c = (12 * (ord V - 3)) • mE A a b c := by
  have symm : ∀ i j, (mE A a b c * mE A a b c * mE A a b c) j i =
      (mE A a b c * mE A a b c * mE A a b c) i j := by
    intro i j
    rw [Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [t.D_symm k j, t.E_symm i k]; ring
  have low : ∀ {a b c : V} (t : Tri A a b c), ∀ i, (mE A a b c * mE A a b c * mE A a b c) i a =
      12 * (ord V - 3) * mE A a b c i a := by
    intro a b c t i
    rw [Matrix.mul_assoc, Matrix.mul_apply, t.split, t.D_aa, t.D_ba, t.D_ca,
      sum_eq_zero fun j hj => by rw [t.D_ka hj]; ring]
    rcases t.cases i with rfl | rfl | rfl | hi
    · rw [t.E_diag, t.E_ab, t.E_symm, t.E_ca]; ring
    · rw [t.E_symm, t.E_ab, t.E_diag, t.E_bc]; ring
    · rw [t.E_ca, t.E_symm, t.E_bc, t.E_diag]; ring
    · rw [t.E_a hi, t.E_b hi, t.E_c hi]; ring
  have lowb : ∀ i, (mE A a b c * mE A a b c * mE A a b c) i b = 12 * (ord V - 3) * mE A a b c i b := by
    simpa only [E_rot] using low t.rot
  have lowc : ∀ i, (mE A a b c * mE A a b c * mE A a b c) i c = 12 * (ord V - 3) * mE A a b c i c := by
    simpa only [E_rot] using low t.rot.rot
  have high : ∀ j, ∀ i, i ∈ out a b c → (mE A a b c * mE A a b c * mE A a b c) i j =
      12 * (ord V - 3) * mE A a b c i j := by
    intro j i hi
    rcases t.cases j with rfl | rfl | rfl | hj
    · exact low t i
    · exact lowb i
    · exact lowc i
    · have hb : (mE A a b c * mE A a b c) i b = 0 := by
        have := t.rot.D_ka (k := i) (by rwa [out_rot]); simpa only [E_rot] using this
      have hc : (mE A a b c * mE A a b c) i c = 0 := by
        have := t.rot.rot.D_ka (k := i) (by rwa [out_rot, out_rot]); simpa only [E_rot] using this
      rw [Matrix.mul_apply, t.split, t.D_ka hi, hb, hc, t.E_out hi hj,
        sum_eq_zero fun k hk => by rw [t.E_out hk hj]; ring]
      ring
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  rcases t.cases j with rfl | rfl | rfl | hj
  · exact low t i
  · exact lowb i
  · exact lowc i
  · rw [symm, high i j hj, t.E_symm]

theorem EJ : mE A a b c * mJ = 0 := by
  simp only [mE, add_mul, sub_mul, t.isSign.MJ, smul_mul_assoc, one_mul, JJ]; module
theorem JE : mJ * mE A a b c = 0 := by
  simp only [mE, mul_add, mul_sub, t.isSign.JM, mul_smul_comm, mul_one, JJ]; module

theorem M_eq' : mM (rev A a b c) = ord V • 1 - mJ + mE A a b c := by simp only [mE]; module
theorem L_eq : mL (rev A a b c) = ord V ^ 2 • 1 - ord V • mJ + (2 * ord V) • mE A a b c
    + mE A a b c * mE A a b c := by
  rw [mL, t.M_eq']
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, JJ,
    t.EJ, t.JE]
  module
theorem ML_eq : mM (rev A a b c) * mL (rev A a b c) = ord V ^ 3 • 1 - ord V ^ 2 • mJ
    + (3 * ord V ^ 2) • mE A a b c + (3 * ord V) • (mE A a b c * mE A a b c)
    + (12 * (ord V - 3)) • mE A a b c := by
  rw [← t.cube, t.L_eq, t.M_eq']
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, JJ,
    t.EJ, t.JE, ← Matrix.mul_assoc, zero_mul]
  module
theorem LL_eq : mL (rev A a b c) * mL (rev A a b c) = ord V ^ 4 • 1 - ord V ^ 3 • mJ
    + (4 * ord V ^ 3) • mE A a b c + (6 * ord V ^ 2) • (mE A a b c * mE A a b c)
    + (4 * ord V) • ((12 * (ord V - 3)) • mE A a b c)
    + ((12 * (ord V - 3)) • mE A a b c) * mE A a b c := by
  rw [← t.cube, t.L_eq]
  simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, JJ,
    t.EJ, t.JE, ← Matrix.mul_assoc, zero_mul]
  simp only [Matrix.mul_assoc _ _ mJ, t.EJ, Matrix.mul_zero]
  module

omit t in
theorem trace_J : (mJ : Matrix V V ℚ).trace = ord V := by simp [Matrix.trace, mJ, ord]
omit t in
theorem trace_I : (1 : Matrix V V ℚ).trace = ord V := by simp [ord]
theorem trace_E : (mE A a b c).trace = 0 := by simp [Matrix.trace, t.E_diag]
theorem trace_EE : (mE A a b c * mE A a b c).trace = 48 * (ord V - 3) := by
  rw [← sum_mul_symm _ _ t.E_symm, ← t.sum_E2]; simp only [pow_two]

theorem S6_rev : S6 (rev A a b c) = ord V ^ 3 * (ord V - 1) + 144 * ord V * (ord V - 3) := by
  rw [← t.isSign.trace_ML, t.ML_eq]
  simp only [trace_add, trace_sub, trace_smul, trace_J, trace_I, t.trace_E, t.trace_EE, smul_eq_mul]
  ring
theorem S8_rev : S8 (rev A a b c) = ord V ^ 4 * (ord V - 1) + 288 * ord V ^ 2 * (ord V - 3)
    + 576 * (ord V - 3) ^ 2 := by
  rw [← t.isSign.trace_LL, t.LL_eq]
  simp only [smul_mul_assoc, trace_add, trace_sub, trace_smul, trace_J, trace_I, t.trace_E, t.trace_EE,
    smul_eq_mul]
  ring

theorem Y_rev : Y (rev A a b c) = ord V * (ord V * (ord V - 1)) ^ 2 + 96 * ord V * (ord V - 1) * (ord V - 3)
    + 192 * (ord V - 3) ^ 2 + 768 * (ord V - 3) := by
  have e : ∀ v, mL (rev A a b c) v v ^ 2 = (ord V * (ord V - 1)) ^ 2
      + 2 * (ord V * (ord V - 1)) * (mE A a b c * mE A a b c) v v
      + (mE A a b c * mE A a b c) v v ^ 2 := by
    intro v
    have : mL (rev A a b c) v v = ord V * (ord V - 1) + (mE A a b c * mE A a b c) v v := by
      rw [t.L_eq]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, mJ,
        t.E_diag, smul_eq_mul]
      ring
    rw [this]; ring
  have tr : ∑ v, (mE A a b c * mE A a b c) v v = 48 * (ord V - 3) := t.trace_EE
  have hb : (mE A a b c * mE A a b c) b b = 8 * (ord V - 3) := by
    have := t.rot.D_aa; simpa only [E_rot] using this
  have hc : (mE A a b c * mE A a b c) c c = 8 * (ord V - 3) := by
    have := t.rot.rot.D_aa; simpa only [E_rot] using this
  have sq : ∑ v, (mE A a b c * mE A a b c) v v ^ 2 = 192 * (ord V - 3) ^ 2 + 768 * (ord V - 3) := by
    rw [t.split, t.D_aa, hb, hc, t.out_sum _ 768 0 0 0 (-256) (-256) (-256) 0]
    · ring
    · intro k hk; obtain ⟨h1, h2, h3⟩ := t.sqs hk
      rw [t.D_kl hk hk, t.E_a hk, t.E_b hk, t.E_c hk]
      have e1 : 2 * (A k c - A k b) * (2 * (A k c - A k b)) + 2 * (A k a - A k c) * (2 * (A k a - A k c))
          + 2 * (A k b - A k a) * (2 * (A k b - A k a)) =
          24 - 8 * (A k a * A k b + A k b * A k c + A k c * A k a) := by
        linear_combination 8 * h1 + 8 * h2 + 8 * h3
      have e2 : (A k a * A k b + A k b * A k c + A k c * A k a) ^ 2 =
          3 + 2 * (A k a * A k b + A k b * A k c + A k c * A k a) := by
        linear_combination (A k b * A k b + A k c * A k c + 2 * A k b * A k c) * h1
          + (1 + A k c * A k c + 2 * A k c * A k a) * h2 + (2 + 2 * A k a * A k b) * h3
      rw [e1]
      linear_combination 64 * e2
  simp only [Y, e, sum_add_distrib, ← mul_sum, tr, sq, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

/-! ### The product `A E` -/

/-- The product of the new sign matrix with `E`. -/
theorem N_eq : mN (rev A a b c) = ord V • rev A a b c + rev A a b c * mE A a b c := by
  rw [mN, t.M_eq']
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one, t.isSign.AJ, sub_zero]

theorem AE_a {k : V} (hk : k ∈ out a b c) :
    (rev A a b c * mE A a b c) k a = 2 * (2 * A k a - A k b - A k c) := by
  obtain ⟨n1, n2, n3⟩ := mem_out hk
  rw [Matrix.mul_apply, t.split, t.E_diag, t.E_symm a b, t.E_ab, t.E_ca]
  have e : ∑ j ∈ out a b c, rev A a b c k j * mE A a b c j a =
      2 * ∑ j ∈ out a b c, A k j * (A j c - A j b) := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [rev_out_left hk, t.E_a hj]; ring
  have f : ∑ j, A k j * (A j c - A j b) = 0 := by
    have h1 := t.dr k c n3; have h2 := t.dr k b n2
    rw [mM, Matrix.neg_apply, Matrix.mul_apply] at h1 h2
    simp only [mul_sub, sum_sub_distrib]; linarith
  rw [t.split, t.sign.diag, t.sign.diag, t.ab, t.ac, t.bc, t.cb] at f
  rw [e]; linarith

theorem AE_skew (i j : V) : (rev A a b c * mE A a b c) j i = -(rev A a b c * mE A a b c) i j := by
  have h1 := t.isSign.N_skew i j
  have h2 := t.isSign.skew i j
  rw [t.N_eq] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
  linear_combination h1 - ord V * h2

theorem AE_b {k : V} (hk : k ∈ out a b c) :
    (rev A a b c * mE A a b c) k b = 2 * (2 * A k b - A k c - A k a) := by
  have := t.rot.AE_a (k := k) (by rwa [out_rot]); simpa only [E_rot, rev_rot] using this
theorem AE_c {k : V} (hk : k ∈ out a b c) :
    (rev A a b c * mE A a b c) k c = 2 * (2 * A k c - A k a - A k b) := by
  have := t.rot.rot.AE_a (k := k) (by rwa [out_rot, out_rot]); simpa only [E_rot, rev_rot] using this

theorem sum_AE : ∑ i, ∑ j, rev A a b c i j * mE A a b c i j * (rev A a b c * mE A a b c) i j = 0 := by
  rw [t.cross_sum _ (fun i j => by rw [t.isSign.skew i j, t.E_symm, t.AE_skew i j]; ring)
      (fun i j h => by rw [h]; ring), sum_eq_zero, mul_zero]
  intro k hk; obtain ⟨h1, h2, h3⟩ := t.sqs hk
  simp only [t.E_a hk, t.E_b hk, t.E_c hk, t.AE_a hk, t.AE_b hk, t.AE_c hk, rev_out_left hk]
  linear_combination (-12*A k b + 12*A k c) * h1 + (12*A k a - 12*A k c) * h2 + (-12*A k a + 12*A k b) * h3

theorem sum_AEE : ∑ i, ∑ j, rev A a b c i j * mE A a b c i j ^ 2 * (rev A a b c * mE A a b c) i j =
    192 * (ord V - 3) := by
  rw [t.cross_sum _ (fun i j => by rw [t.isSign.skew i j, t.E_symm, t.AE_skew i j]; ring)
      (fun i j h => by rw [h]; ring),
    t.out_sum _ 96 0 0 0 (-32) (-32) (-32) 0]
  · ring
  · intro k hk; obtain ⟨h1, h2, h3⟩ := t.sqs hk
    simp only [t.E_a hk, t.E_b hk, t.E_c hk, t.AE_a hk, t.AE_b hk, t.AE_c hk, rev_out_left hk]
    linear_combination (-8*A k a*A k b - 8*A k a*A k c + 32*A k b^2 - 16*A k b*A k c + 32*A k c^2) * h1 + (-8*A k a*A k b - 16*A k a*A k c - 8*A k b*A k c + 32*A k c^2 + 32) * h2 + (-16*A k a*A k b - 8*A k a*A k c - 8*A k b*A k c + 64) * h3

theorem sum_revsq (f : V → V → ℚ) (hf : ∀ i, f i i = 0) :
    ∑ i, ∑ j, rev A a b c i j * f i j * rev A a b c i j = ∑ i, ∑ j, f i j := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; rw [hf]; ring
  · linear_combination f i j * t.isSign.sq i j h

theorem Th_rev : Th (rev A a b c) = -S4 (rev A a b c) := by
  have e : ∀ i j, rev A a b c i j * mM (rev A a b c) i j * mN (rev A a b c) i j =
      -(rev A a b c i j * mN (rev A a b c) i j)
      + ord V * (rev A a b c i j * mE A a b c i j * rev A a b c i j)
      + rev A a b c i j * mE A a b c i j * (rev A a b c * mE A a b c) i j := by
    intro i j
    rw [t.M_apply, t.N_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp only [t.isSign.diag]; ring
    · simp only [ite_eq_right h]; ring
  simp only [Th, e, sum_add_distrib, sum_neg_distrib, ← mul_sum, t.isSign.sum_AN, t.sum_AE,
    t.sum_revsq _ t.E_diag, t.sum_E]
  ring

theorem X_rev : X (rev A a b c) = S4 (rev A a b c) + 48 * ord V * (ord V - 3) + 192 * (ord V - 3) := by
  have e : ∀ i j, rev A a b c i j * mM (rev A a b c) i j ^ 2 * mN (rev A a b c) i j =
      rev A a b c i j * mN (rev A a b c) i j
      + ord V * (rev A a b c i j * (mE A a b c i j ^ 2 - 2 * mE A a b c i j) * rev A a b c i j)
      + rev A a b c i j * mE A a b c i j ^ 2 * (rev A a b c * mE A a b c) i j
      - 2 * (rev A a b c i j * mE A a b c i j * (rev A a b c * mE A a b c) i j) := by
    intro i j
    rw [t.M_apply, t.N_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp only [t.isSign.diag]; ring
    · simp only [ite_eq_right h]; ring
  have z : ∀ i, mE A a b c i i ^ 2 - 2 * mE A a b c i i = 0 := fun i => by rw [t.E_diag]; ring
  simp only [X, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, t.isSign.sum_AN, t.sum_AE, t.sum_AEE,
    t.sum_revsq (fun i j => mE A a b c i j ^ 2 - 2 * mE A a b c i j) z, t.sum_E, t.sum_E2]
  ring

end Tri
end SavchenkoEight
