module

public import SavEight.PowersOfB
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Reversing a cyclic triangle in a doubly regular tournament

Here `A` is the sign matrix of a doubly regular tournament, so `M i j = -1` off the diagonal, and
`a → b → c → a`. The matrix `rev A a b c` is the sign matrix after the reversal of the triangle.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- A doubly regular sign matrix with a cyclic triangle. -/
structure Tri (A : Matrix V V ℚ) (a b c : V) : Prop where
  sign : IsSign A
  dr : ∀ i j, i ≠ j → mM A i j = -1
  ab : A a b = 1
  bc : A b c = 1
  ca : A c a = 1

/-- Reverse the arcs inside `{a, b, c}`. -/
def rev (A : Matrix V V ℚ) (a b c : V) : Matrix V V ℚ := fun i j =>
  if (i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c) then -A i j else A i j

/-- The vertices outside the triangle. -/
def out (a b c : V) : Finset V := univ.filter fun k => ¬ (k = a ∨ k = b ∨ k = c)

/-- The change of `M`. -/
def mE (A : Matrix V V ℚ) (a b c : V) : Matrix V V ℚ :=
  mM (rev A a b c) - ord V • 1 + mJ

namespace Tri
variable {A : Matrix V V ℚ} {a b c : V} (t : Tri A a b c)
include t

theorem ne_ab : a ≠ b := by rintro rfl; have := t.ab; rw [t.sign.diag] at this; norm_num at this
theorem ne_bc : b ≠ c := by rintro rfl; have := t.bc; rw [t.sign.diag] at this; norm_num at this
theorem ne_ca : c ≠ a := by rintro rfl; have := t.ca; rw [t.sign.diag] at this; norm_num at this
theorem ba : A b a = -1 := by rw [t.sign.skew a b, t.ab]
theorem cb : A c b = -1 := by rw [t.sign.skew b c, t.bc]
theorem ac : A a c = -1 := by rw [t.sign.skew c a, t.ca]

theorem split (f : V → ℚ) : ∑ k, f k = f a + f b + f c + ∑ k ∈ out a b c, f k := by
  have h1 := t.ne_ab; have h2 := t.ne_bc; have h3 := t.ne_ca
  have e : (univ : Finset V) = insert a (insert b (insert c (out a b c))) := by
    ext k; simp [out]; tauto
  rw [e, sum_insert, sum_insert, sum_insert]
  · ring
  · simp [out]
  · simp [out, h2]
  · simp [out, h1, h3.symm]

omit t in
theorem mem_out {k : V} (hk : k ∈ out a b c) : k ≠ a ∧ k ≠ b ∧ k ≠ c := by
  simpa [out] using hk

/-! ### Sums over the outside vertices -/

theorem out_one : ∑ _k ∈ out a b c, (1 : ℚ) = ord V - 3 := by
  have := t.split fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ord] at this ⊢; linarith
theorem out_x : ∑ k ∈ out a b c, A k a = 0 := by
  have := t.split fun k => A k a
  rw [t.sign.col, t.sign.diag, t.ba, t.ca] at this; linarith
theorem out_y : ∑ k ∈ out a b c, A k b = 0 := by
  have := t.split fun k => A k b
  rw [t.sign.col, t.sign.diag, t.ab, t.cb] at this; linarith
theorem out_z : ∑ k ∈ out a b c, A k c = 0 := by
  have := t.split fun k => A k c
  rw [t.sign.col, t.sign.diag, t.bc, t.ac] at this; linarith

theorem col_mul (i j : V) (h : i ≠ j) : ∑ k, A k i * A k j = -1 := by
  rw [← t.dr i j h, t.sign.M_eq]
  exact sum_congr rfl fun k _ => by rw [t.sign.skew i k, t.sign.skew j k]; ring
theorem row_mul (i j : V) (h : i ≠ j) : ∑ k, A i k * A j k = -1 := by
  rw [← t.dr i j h, t.sign.M_eq]

theorem out_xy : ∑ k ∈ out a b c, A k a * A k b = 0 := by
  have := t.split fun k => A k a * A k b
  simp only [t.col_mul a b t.ne_ab, t.sign.diag, t.ab, t.ba, t.ca, t.cb] at this; linarith
theorem out_yz : ∑ k ∈ out a b c, A k b * A k c = 0 := by
  have := t.split fun k => A k b * A k c
  simp only [t.col_mul b c t.ne_bc, t.sign.diag, t.ab, t.bc, t.ac, t.cb] at this; linarith
theorem out_zx : ∑ k ∈ out a b c, A k c * A k a = 0 := by
  have := t.split fun k => A k c * A k a
  simp only [t.col_mul c a t.ne_ca, t.sign.diag, t.ba, t.bc, t.ac, t.ca] at this; linarith

/-- Every function on the outside vertices is a polynomial in the three signs towards the
triangle. Its sum is read off from two of the coefficients. -/
theorem out_sum (f : V → ℚ) (r x y z xy yz zx s : ℚ)
    (hf : ∀ k ∈ out a b c, f k = r + x * A k a + y * A k b + z * A k c + xy * (A k a * A k b)
      + yz * (A k b * A k c) + zx * (A k c * A k a) + s * (A k a * A k b * A k c)) :
    ∑ k ∈ out a b c, f k = r * (ord V - 3) + s * ∑ k ∈ out a b c, A k a * A k b * A k c := by
  rw [sum_congr rfl hf]
  simp only [sum_add_distrib, ← mul_sum, t.out_x, t.out_y, t.out_z, t.out_xy, t.out_yz, t.out_zx]
  have : ∑ _k ∈ out a b c, r = r * ∑ _k ∈ out a b c, (1 : ℚ) := by rw [mul_sum, mul_one]
  rw [this, t.out_one]; ring

theorem sqs {k : V} (hk : k ∈ out a b c) :
    A k a * A k a = 1 ∧ A k b * A k b = 1 ∧ A k c * A k c = 1 := by
  obtain ⟨h1, h2, h3⟩ := mem_out hk
  exact ⟨t.sign.sq _ _ h1, t.sign.sq _ _ h2, t.sign.sq _ _ h3⟩

/-! ### The reversed matrix -/

omit t in
theorem rev_out_left {k : V} (hk : k ∈ out a b c) (j : V) : rev A a b c k j = A k j := by
  obtain ⟨h1, h2, h3⟩ := mem_out hk; simp [rev, h1, h2, h3]
omit t in
theorem rev_out_right {k : V} (hk : k ∈ out a b c) (j : V) : rev A a b c j k = A j k := by
  obtain ⟨h1, h2, h3⟩ := mem_out hk; simp [rev, h1, h2, h3]
theorem r_ab : rev A a b c a b = -1 := by simp [rev, t.ab]
theorem r_bc : rev A a b c b c = -1 := by simp [rev, t.bc]
theorem r_ca : rev A a b c c a = -1 := by simp [rev, t.ca]
theorem r_ba : rev A a b c b a = 1 := by simp [rev, t.ba]
theorem r_cb : rev A a b c c b = 1 := by simp [rev, t.cb]
theorem r_ac : rev A a b c a c = 1 := by simp [rev, t.ac]
theorem r_diag (i : V) : rev A a b c i i = 0 := by simp [rev, t.sign.diag]

theorem isSign : IsSign (rev A a b c) where
  diag := t.r_diag
  skew i j := by
    simp only [rev, t.sign.skew i j, and_comm]; split_ifs <;> ring
  sq i j h := by
    have := t.sign.sq i j h
    simp only [rev]; split_ifs <;> linarith
  row i := by
    have key := t.sign.row i
    rw [t.split] at key ⊢
    by_cases hi : i ∈ out a b c
    · simpa only [rev_out_left hi] using key
    · rw [sum_congr rfl fun k hk => rev_out_right hk i]
      have : i = a ∨ i = b ∨ i = c := by simp [out] at hi; tauto
      rcases this with rfl | rfl | rfl
      · rw [t.r_diag, t.r_ab, t.r_ac]; rw [t.sign.diag, t.ab, t.ac] at key; linarith
      · rw [t.r_diag, t.r_ba, t.r_bc]; rw [t.sign.diag, t.ba, t.bc] at key; linarith
      · rw [t.r_diag, t.r_ca, t.r_cb]; rw [t.sign.diag, t.ca, t.cb] at key; linarith

/-! ### The change `E` of `M` -/

theorem E_apply (i j : V) : mE A a b c i j =
    mM (rev A a b c) i j - ord V * (if i = j then 1 else 0) + 1 := by
  simp [mE, mJ, Matrix.one_apply]

theorem E_diag (i : V) : mE A a b c i i = 0 := by
  rw [t.E_apply, t.isSign.M_diag]; simp

theorem E_symm (i j : V) : mE A a b c j i = mE A a b c i j := by
  simp only [t.E_apply, t.isSign.M_symm i j, eq_comm]

theorem M_split (i j : V) (h : i ≠ j) : mE A a b c i j =
    rev A a b c i a * rev A a b c j a + rev A a b c i b * rev A a b c j b
      + rev A a b c i c * rev A a b c j c - (A i a * A j a + A i b * A j b + A i c * A j c) := by
  have key := t.row_mul i j h
  rw [t.split] at key
  rw [t.E_apply, ite_eq_right h, t.isSign.M_eq, t.split]
  have : ∑ k ∈ out a b c, rev A a b c i k * rev A a b c j k = ∑ k ∈ out a b c, A i k * A j k :=
    sum_congr rfl fun k hk => by rw [rev_out_right hk, rev_out_right hk]
  rw [this]; linarith

theorem E_out {i j : V} (hi : i ∈ out a b c) (hj : j ∈ out a b c) : mE A a b c i j = 0 := by
  by_cases h : i = j
  · subst h; exact t.E_diag i
  · rw [t.M_split i j h]; simp only [rev_out_left hi, rev_out_left hj]; ring

theorem E_a {k : V} (hk : k ∈ out a b c) : mE A a b c k a = 2 * (A k c - A k b) := by
  rw [t.M_split k a (mem_out hk).1]
  simp only [rev_out_left hk, t.r_diag, t.r_ab, t.r_ac, t.sign.diag, t.ab, t.ac]; ring
theorem E_b {k : V} (hk : k ∈ out a b c) : mE A a b c k b = 2 * (A k a - A k c) := by
  rw [t.M_split k b (mem_out hk).2.1]
  simp only [rev_out_left hk, t.r_diag, t.r_ba, t.r_bc, t.sign.diag, t.ba, t.bc]; ring
theorem E_c {k : V} (hk : k ∈ out a b c) : mE A a b c k c = 2 * (A k b - A k a) := by
  rw [t.M_split k c (mem_out hk).2.2]
  simp only [rev_out_left hk, t.r_diag, t.r_ca, t.r_cb, t.sign.diag, t.ca, t.cb]; ring

theorem E_ab : mE A a b c a b = 0 := by
  rw [t.M_split a b t.ne_ab]
  simp only [t.r_diag, t.r_ab, t.r_ba, t.r_ac, t.r_bc, t.sign.diag, t.ab, t.ba, t.ac, t.bc]; ring
theorem E_bc : mE A a b c b c = 0 := by
  rw [t.M_split b c t.ne_bc]
  simp only [t.r_diag, t.r_ba, t.r_ca, t.r_bc, t.r_cb, t.sign.diag, t.ba, t.ca, t.bc, t.cb]; ring
theorem E_ca : mE A a b c c a = 0 := by
  rw [t.M_split c a t.ne_ca]
  simp only [t.r_diag, t.r_ca, t.r_ac, t.r_ab, t.r_cb, t.sign.diag, t.ca, t.ac, t.ab, t.cb]; ring

/-- A symmetric double sum supported on the entries between the triangle and its complement. -/
theorem cross_sum (f : V → V → ℚ) (hs : ∀ i j, f j i = f i j) (hE : ∀ i j, mE A a b c i j = 0 → f i j = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ k ∈ out a b c, (f k a + f k b + f k c) := by
  have inner : ∀ i, ∑ j, f i j = f i a + f i b + f i c + ∑ k ∈ out a b c, f i k := fun i => t.split (f i)
  simp only [inner]
  rw [t.split]
  have h0 : ∑ i ∈ out a b c, (f i a + f i b + f i c + ∑ k ∈ out a b c, f i k) =
      ∑ i ∈ out a b c, (f i a + f i b + f i c) := by
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_zero fun j hj => hE i j (t.E_out hi hj), add_zero]
  rw [h0]
  have z1 := hE a a (t.E_diag a); have z2 := hE b b (t.E_diag b); have z3 := hE c c (t.E_diag c)
  have z4 := hE a b t.E_ab; have z5 := hE b c t.E_bc; have z6 := hE c a t.E_ca
  have z7 := hs a b; have z8 := hs b c; have z9 := hs c a
  have s : ∀ u, ∑ k ∈ out a b c, f u k = ∑ k ∈ out a b c, f k u := fun u =>
    sum_congr rfl fun k _ => hs k u
  rw [s a, s b, s c]
  simp only [sum_add_distrib]
  linarith

end Tri
end SavchenkoEight
