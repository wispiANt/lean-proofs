module

public import DebSokal.Monic.Coefficients

/-!
# Pair signs conditional on consecutive triples

State the local three-row property for the normalized recurrence. Under that hypothesis
prove the signs of two-row minors and the two identities used to insert a row into a
triple.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Peel
variable {s : Data} {i j k a b c : ℕ}

def Local (s : Data) := ∀ n, Strong n (det (row s n) (row s (n+1)) (row s (n+2)))

def pair (s : Data) (i j a b : ℕ) :=
  row s a i*row s b j-row s a j*row s b i

def minor (s : Data) (i j k a b c : ℕ) :=
  det (row s a) (row s b) (row s c) i j k

lemma pos (s : Data) (u : i ≤ a) : 0 < row s a i := by
  rw [entry]
  exact filled s _ _ u

lemma zero (s : Data) (u : a < i) : row s a i = 0 := by
  rw [entry]
  exact (lower s).2 _ _ u

lemma pair_step (hs : Local s) (p : i < j) (u : j ≤ a+1) : 0 < pair s i j a (a+1) := by
  have h : 0 < minor s i j (a+2) a (a+1) (a+2) :=
    (hs a).2 _ _ _ (by omega) (by omega) (by omega) (by omega)
  apply pos_of_mul_pos_left _ (pos s (le_refl (a+2))).le
  unfold minor det at h
  rw [zero s (show a < a+2 by omega),zero s (show a+1 < a+2 by omega)] at h
  unfold pair
  linarith only [h]

lemma pair_pos (hs : Local s) (p : i < j) (r : a < b) (u : i ≤ a) (v : j ≤ b) :
    0 < pair s i j a b := by
  induction b, r using Nat.le_induction with
  | base => exact pair_step hs p v
  | succ b r ih =>
    by_cases e : b < j
    · unfold pair
      rw [zero s (show a < j by omega),zero_mul,sub_zero]
      exact mul_pos (pos s u) (pos s v)
    have t := ih (by omega)
    have q := pair_step (a:=b) hs p v
    apply pos_of_mul_pos_left _ (pos s (show i ≤ b by omega)).le
    have h := add_pos (mul_pos (pos s u) q)
      (mul_pos t (pos s (show i ≤ b+1 by omega)))
    unfold pair at *
    linarith only [h]

lemma pair_nn (hs : Local s) (p : i < j) (r : a < b) : 0 ≤ pair s i j a b := by
  by_cases u : i ≤ a
  · by_cases v : j ≤ b
    · exact (pair_pos hs p r u v).le
    unfold pair
    rw [zero s (show b < j by omega),zero s (show a < j by omega)]
    simp
  unfold pair
  rw [zero s (show a < i by omega),zero s (show a < j by omega)]
  simp

lemma splice (s : Data) (i j k a b c d : ℕ) :
    minor s i j k a b d * pair s i j b c =
    minor s i j k a b c * pair s i j b d + pair s i j a b * minor s i j k b c d := by
  unfold minor pair det
  ring

lemma splice' (s : Data) (i j k a b c d : ℕ) :
    minor s i j k a c d * pair s i j b c =
    minor s i j k a b c * pair s i j c d + pair s i j a c * minor s i j k b c d := by
  unfold minor pair det
  ring
end DebSokal.Three.Gen
