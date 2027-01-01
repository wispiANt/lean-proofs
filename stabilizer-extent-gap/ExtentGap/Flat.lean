module
public import ExtentGap.Binary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n k : ℕ}

theorem xor_comm (x y : Bits n) : add x y = add y x := by
  funext i
  exact Bool.xor_comm _ _

theorem xor_assoc (x y z : Bits n) : add (add x y) z = add x (add y z) := by
  funext i
  exact Bool.xor_assoc _ _ _

def shift (x : Bits n) : Equiv.Perm (Bits n) :=
  ⟨add x, add x, add_cancel x, add_cancel x⟩

def common (A : Finset (Bits n)) (d : Bits n) := A.filter fun x => add x d ∈ A

theorem sum_common (A : Finset (Bits n)) : ∑ d, (common A d).card = A.card ^ 2 := by
  simp only [common, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ A, A.card := by
      refine sum_congr rfl fun x _ => ?_
      exact (Equiv.sum_comp (shift x) (fun y => if y ∈ A then (1 : ℕ) else 0)).trans (by simp)
    _ = _ := by simp [sq]

theorem choose_direction (A B : Finset (Bits n)) (ha : 2 * B.card < A.card) :
    ∃ d ∉ B, A.card ^ 2 ≤ 2 * 2 ^ n * (common A d).card := by
  by_contra! h
  have hs : ∑ d, 2 * 2 ^ n * (common A d).card ≤
      ∑ d : Bits n, (A.card ^ 2 + if d ∈ B then 2 * 2 ^ n * A.card else 0) := by
    apply sum_le_sum
    intro d _
    by_cases hd : d ∈ B
    · rw [ite_eq_left hd]
      exact le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _))
    · rw [ite_eq_right hd, add_zero]
      exact (h d hd).le
  rw [← mul_sum, sum_common, sum_add_distrib, sum_const, ← sum_filter, sum_const] at hs
  simp [Bits] at hs
  have hh := Nat.mul_lt_mul_of_pos_right ha (show 0 < 2 ^ n * A.card by
    have : 0 < A.card := by omega
    positivity)
  nlinarith

def forbidden (e : Bits k → Bits n) :=
  (univ : Finset (Bits k × Bits k)).image fun p => add (e p.1) (e p.2)

def extend (e : Bits k → Bits n) (d : Bits n) (x : Bits (k+1)) :=
  if x 0 then add (e (Fin.tail x)) d else e (Fin.tail x)

theorem extend_affine {e : Bits k → Bits n} (he : Affine add e) {d : Bits n}
    (hd : d ∉ forbidden e) : Affine add (extend e d) := by
  have hne (x y : Bits k) : add (e x) d ≠ e y := by
    intro h
    exact hd (mem_image.mpr ⟨(x,y),mem_univ _, ((unique_shift _ _ _).mp h).symm⟩)
  constructor
  · intro x y h
    have ext (h0 : x 0 = y 0) (ht : Fin.tail x = Fin.tail y) : x = y := by
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i => exact congrFun ht i
    unfold extend at h
    split at h <;> split at h
    · apply ext (by simp_all)
      apply he.1
      rw [xor_comm _ d, xor_comm _ d] at h
      exact (shift d).injective h
    · exact (hne _ _ h).elim
    · exact (hne _ _ h.symm).elim
    · exact ext (by simp_all) (he.1 _ _ h)
  · intro x y z
    have ht (u v : Bits (k+1)) : Fin.tail (add u v) = add (Fin.tail u) (Fin.tail v) := rfl
    unfold extend
    rw [ht, ht, he.2]
    funext i
    cases hx : x 0 <;> cases hy : y 0 <;> cases hz : z 0 <;>
      simp [add, hx, hy, hz, Bool.xor_comm, Bool.xor_left_comm]

theorem translated_flat (A : Finset (Bits n)) (j k : ℕ)
    (hd : 2 * 2 ^ n < A.card * 2 ^ j) (hn : (j+2) * 2 ^ k ≤ n) :
    ∃ (e : Bits k → Bits n) (P : Finset (Bits n)), Affine add e ∧
      2 * 2 ^ n < P.card * 2 ^ (j * 2 ^ k) ∧ ∀ x ∈ P, ∀ y, add x (e y) ∈ A := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => false,A,⟨fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => rfl⟩,
      by simpa using hd, ?_⟩
    intro x hx y
    rw [show add x (fun _ => false) = x by funext i; simp [add]]
    exact hx
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hn
    obtain ⟨e,P,he,hP,hA⟩ := ih (by omega)
    have hk : k < (2 : ℕ)^k := Nat.lt_two_pow_self
    have hh : 2 * (forbidden e).card < P.card := by
      have hc : (forbidden e).card ≤ 2 ^ (k+k) := by
        apply card_image_le.trans
        simp [Bits, pow_add]
      have hpow : k+k + j * 2^k ≤ n := by nlinarith
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2 ^ (j * 2^k)))
      apply lt_of_le_of_lt _ hP
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right _ hc).trans
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hpow))
    obtain ⟨d,hd',hc⟩ := choose_direction P (forbidden e) hh
    refine ⟨extend e d, common P d, extend_affine he hd', ?_, ?_⟩
    · have hh' := Nat.pow_lt_pow_left hP (by decide : 2 ≠ 0)
      rw [mul_pow P.card] at hh'
      rw [pow_succ, ← mul_assoc, pow_mul 2 (j * 2^k)]
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2 * 2^n))
      rw [← sq, ← mul_assoc]
      exact hh'.trans_le (Nat.mul_le_mul_right _ hc)
    · intro x hx y
      obtain ⟨hx,hxd⟩ := mem_filter.mp hx
      unfold extend
      split
      · rw [xor_comm _ d, ← xor_assoc]
        exact hA _ hxd _
      · exact hA _ hx _

theorem dense_flat (A : Finset (Bits n)) (j k : ℕ)
    (hd : 2 * 2 ^ n < A.card * 2 ^ j) (hn : (j+2) * 2 ^ k ≤ n) :
    ∃ e : Bits k → Bits n, Affine add e ∧ ∀ y, e y ∈ A := by
  obtain ⟨e,P,he,hP,hA⟩ := translated_flat A j k hd hn
  have hp : 0 < P.card := (Nat.pos_of_mul_pos_right (by omega : 0 < P.card * 2 ^ (j * 2 ^ k)))
  obtain ⟨x,hx⟩ := card_pos.mp hp
  refine ⟨fun y => add x (e y), ⟨fun _ _ h => he.1 _ _ ((shift x).injective h), ?_⟩, hA x hx⟩
  intro a b c
  dsimp only
  rw [he.2]
  funext i
  simp [add, Bool.xor_comm, Bool.xor_left_comm]

end ExtentGap
