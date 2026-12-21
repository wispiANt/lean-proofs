module

public import DebSokal.OrderThree.Consecutive

/-!
# Two-row minors and identities for inserting a row

Use the consecutive triple to obtain positive supported pairs, then extend to arbitrary
row pairs. Two determinant identities express a triple with a gap in terms of shorter
triples and two-row minors.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three
open Triangles Peel
variable {s : ℕ → ℝ} {i j k a b c : ℕ}

def pair (s : ℕ → ℝ) (i j a b : ℕ) :=
  row s a i*row s b j-row s a j*row s b i

def minor (s : ℕ → ℝ) (i j k a b c : ℕ) :=
  det (row s a) (row s b) (row s c) i j k

lemma pos (hs : ∀ i, 0 < s i) (u : i ≤ a) : 0 < row s a i := by
  rw [entry]
  exact filled hs _ _ u

lemma zero (s : ℕ → ℝ) (u : a < i) : row s a i = 0 := by
  rw [entry]
  exact (lower s).2 _ _ u

lemma pair_step (hs : ∀ i, 0 < s i) (p : i < j) (u : j ≤ a+1) : 0 < pair s i j a (a+1) := by
  have h : 0 < minor s i j (a+2) a (a+1) (a+2) :=
    (consecutive hs a).2 _ _ _ (by omega) (by omega) (by omega) (by omega)
  apply pos_of_mul_pos_left _ (pos hs (le_refl (a+2))).le
  unfold minor det at h
  rw [zero s (show a < a+2 by omega),zero s (show a+1 < a+2 by omega)] at h
  unfold pair
  linarith only [h]

lemma pair_pos (hs : ∀ i, 0 < s i) (p : i < j) (r : a < b) (u : i ≤ a) (v : j ≤ b) :
    0 < pair s i j a b := by
  induction b, r using Nat.le_induction with
  | base => exact pair_step hs p v
  | succ b r ih =>
    by_cases e : b < j
    · unfold pair
      rw [zero s (show a < j by omega),zero_mul,sub_zero]
      exact mul_pos (pos hs u) (pos hs v)
    have t := ih (by omega)
    have q := pair_step (a:=b) hs p v
    apply pos_of_mul_pos_left _ (pos hs (show i ≤ b by omega)).le
    have h := add_pos (mul_pos (pos hs u) q)
      (mul_pos t (pos hs (show i ≤ b+1 by omega)))
    unfold pair at *
    linarith only [h]

lemma pair_nn (hs : ∀ i, 0 < s i) (p : i < j) (r : a < b) : 0 ≤ pair s i j a b := by
  by_cases u : i ≤ a
  · by_cases v : j ≤ b
    · exact (pair_pos hs p r u v).le
    unfold pair
    rw [zero s (show b < j by omega),zero s (show a < j by omega)]
    simp
  unfold pair
  rw [zero s (show a < i by omega),zero s (show a < j by omega)]
  simp

lemma splice (s : ℕ → ℝ) (i j k a b c d : ℕ) :
    minor s i j k a b d * pair s i j b c =
    minor s i j k a b c * pair s i j b d + pair s i j a b * minor s i j k b c d := by
  unfold minor pair det
  ring

lemma splice' (s : ℕ → ℝ) (i j k a b c d : ℕ) :
    minor s i j k a c d * pair s i j b c =
    minor s i j k a b c * pair s i j c d + pair s i j a c * minor s i j k b c d := by
  unfold minor pair det
  ring
end DebSokal.Three
