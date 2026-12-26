module

public import MCycles.Bridge
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

/-!
# Quadratic residue tournaments

For a prime `p ≡ 3 mod 4` the tournament `x → y` when `y - x` is a nonzero square is doubly
regular. By Dirichlet's theorem there are infinitely many such orders. Every doubly regular
tournament with two vertices or more has order `3` modulo `4`.
-/

namespace SavchenkoEight
open Finset Matrix
open scoped Classical

/-- Relabel the vertices of a tournament. -/
def relabel {V W : Type*} (T : Tournament W) (e : V ≃ W) : Tournament V where
  arc i j := T.arc (e i) (e j)
  irrefl _ := T.irrefl _
  oneArc _ _ h := T.oneArc _ _ (fun x => h (e.injective x))

theorem doublyRegular_relabel {V W : Type*} [Fintype V] [Fintype W] {T : Tournament W}
    (h : T.DoublyRegular) (e : V ≃ W) : (relabel T e).DoublyRegular := by
  rw [doublyRegular_iff] at h ⊢
  have s : ∀ i j, sgn (relabel T e) i j = sgn T (e i) (e j) := fun i j => rfl
  refine ⟨fun i => ?_, fun i j ne => ?_⟩
  · simp only [rs, s]
    rw [e.sum_comp (fun j => sgn T (e i) j)]; exact h.1 _
  rw [(sgn_isSgn _).M_eq]
  simp only [s]
  rw [e.sum_comp (fun k => sgn T (e i) k * sgn T (e j) k), ← (sgn_isSgn T).M_eq]
  exact h.2 _ _ (fun x => ne (e.injective x))

section
variable (p : ℕ) [Fact p.Prime]

theorem chi_neg (h3 : p % 4 = 3) (x : ZMod p) :
    quadraticChar (ZMod p) (-x) = -quadraticChar (ZMod p) x := by
  have h : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff]; simp [h3]
  rw [← neg_one_mul, map_mul, h, neg_one_mul]

/-- The quadratic residue tournament. -/
def paley (h3 : p % 4 = 3) : Tournament (ZMod p) where
  arc x y := quadraticChar (ZMod p) (y - x) = 1
  irrefl x := by simp
  oneArc x y ne := by
    have h : y - x ≠ 0 := sub_ne_zero.mpr ne.symm
    have e : x - y = -(y - x) := by ring
    rw [e, chi_neg p h3]
    rcases quadraticChar_dichotomy h with a | a <;> rw [a] <;> norm_num

theorem sgn_paley (h3 : p % 4 = 3) (x y : ZMod p) :
    sgn (paley p h3) x y = quadraticChar (ZMod p) (y - x) := by
  have e : x - y = -(y - x) := by ring
  by_cases h : y - x = 0
  · obtain rfl : y = x := sub_eq_zero.mp h
    rw [(sgn_isSgn _).diag]; simp
  · rcases quadraticChar_dichotomy h with a | a
    · rw [sgn_of_arc (paley p h3) a, a]; norm_num
    · have : (paley p h3).arc y x := by
        show quadraticChar (ZMod p) (x - y) = 1
        rw [e, chi_neg p h3, a]; norm_num
      rw [(sgn_isSgn _).skew y x, sgn_of_arc _ this, a]; norm_num

theorem paley_doublyRegular (h3 : p % 4 = 3) : (paley p h3).DoublyRegular := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; rintro rfl; norm_num at h3
  rw [doublyRegular_iff]
  have sg : ∀ x, rs (sgn (paley p h3)) x = 0 := by
    intro x
    simp only [rs, sgn_paley]
    have := (Equiv.subRight x).sum_comp (fun y => quadraticChar (ZMod p) y)
    simp only [Equiv.subRight_apply] at this
    rw [← Int.cast_sum, this, quadraticChar_sum_zero hF, Int.cast_zero]
  refine ⟨sg, fun x y ne => ?_⟩
  rw [(sgn_isSgn _).M_eq]
  simp only [sgn_paley]
  have hd : y - x ≠ 0 := sub_ne_zero.mpr ne.symm
  have key : ∑ k, quadraticChar (ZMod p) (k - x) * quadraticChar (ZMod p) (k - y) = -1 := by
    let f : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ (y - x) hd).trans (Equiv.addRight x)
    rw [← f.sum_comp]
    have e : ∀ t, quadraticChar (ZMod p) (f t - x) * quadraticChar (ZMod p) (f t - y) =
        -(quadraticChar (ZMod p) t * quadraticChar (ZMod p) (1 - t)) := by
      intro t
      have e1 : f t - x = (y - x) * t := by simp [f]
      have e2 : f t - y = -((y - x) * (1 - t)) := by simp [f]; ring
      have sq := quadraticChar_sq_one hd
      rw [e1, e2, chi_neg p h3, map_mul, map_mul]
      linear_combination (-(quadraticChar (ZMod p) t * quadraticChar (ZMod p) (1 - t))) * sq
    simp only [e, sum_neg_distrib]
    have j := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic (ZMod p)).inv, chi_neg p h3, map_one] at j
    rw [jacobiSum] at j
    rw [j]; norm_num
  exact_mod_cast key

end

theorem paley_order {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    ∃ D : Tournament (Fin p), D.DoublyRegular := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨_, doublyRegular_relabel (paley_doublyRegular p h3) (ZMod.finEquiv p).toEquiv⟩

theorem prime_order (N : ℕ) : ∃ p > N, p.Prime ∧ p % 4 = 3 := by
  obtain ⟨p, h1, h2, h3⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 4) (a := 3)
    (by norm_num) (by norm_num)
  exact ⟨p, h1, h2, h3⟩

section
variable {V : Type*} [Fintype V]

/-- A doubly regular tournament with at least two vertices has order `3` modulo `4`. -/
theorem dr_order (T : Tournament V) (hT : T.DoublyRegular) (n2 : 2 ≤ Fintype.card V) :
    Fintype.card V % 4 = 3 := by
  have h := sgn_isSgn T
  obtain ⟨r, d⟩ := (doublyRegular_iff T).mp hT
  obtain ⟨a, b, ne⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  -- count the common out-neighbours of two vertices
  have e : ∀ k, (1 + sgn T a k) * (1 + sgn T b k) =
      4 * (if T.arc a k ∧ T.arc b k then 1 else 0)
      + (if a = k then 1 + sgn T b a else 0) + (if b = k then 1 + sgn T a b else 0) := by
    intro k
    have xy : (if T.arc a k ∧ T.arc b k then (1 : ℝ) else 0) =
        (if T.arc a k then 1 else 0) * (if T.arc b k then 1 else 0) := by
      split_ifs <;> first | (exfalso; tauto) | norm_num
    rw [xy]
    by_cases g1 : a = k
    · subst g1; simp [h.diag, ne.symm, T.irrefl]
    · by_cases g2 : b = k
      · subst g2; simp [h.diag, ne, T.irrefl]
      · rw [one_add_sgn T g1, one_add_sgn T g2]
        simp only [ite_eq_right g1, ite_eq_right g2]; ring
  have l : ∑ k, (1 + sgn T a k) * (1 + sgn T b k) = (Fintype.card V : ℝ) - 1 := by
    have e1 : ∀ k, (1 + sgn T a k) * (1 + sgn T b k) =
        1 + sgn T a k + sgn T b k + sgn T a k * sgn T b k := fun k => by ring
    have ra : ∑ k, sgn T a k = 0 := r a
    have rb : ∑ k, sgn T b k = 0 := r b
    simp only [e1, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ra, rb, ← h.M_eq, d a b ne]; ring
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, h.skew a b] at l
  have cn : (({w | T.arc a w ∧ T.arc b w}.ncard : ℕ) : ℝ) =
      ∑ w, if T.arc a w ∧ T.arc b w then 1 else 0 := by convert ncard_sum _
  have l' : (Fintype.card V : ℝ) = ((4 * {w | T.arc a w ∧ T.arc b w}.ncard + 3 : ℕ) : ℝ) := by
    push_cast; rw [cn]; linarith
  have := Nat.cast_injective l'
  omega

end

end SavchenkoEight
