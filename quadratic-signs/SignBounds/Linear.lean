module
public import SignBounds.Walsh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

def lin (a : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, a i * sign (x i)

/-- The analytic estimate is needed only in the normalized box. -/
def LinearBox (n : ℕ) : Prop :=
  ∀ (B : Finset (Cube n)), 4 * B.card ≤ Fintype.card (Cube n) →
  ∀ a : Fin n → ℝ, (∑ i, a i ^ 2) = 3 → (∀ i, a i ^ 2 ≤ 1) →
  9 * (Fintype.card (Cube n) : ℝ) ≤ 4 * ∑ x ∈ B, lin a x ^ 2 →
  (4 * ∑ x ∈ B, lin a x ^ 2) = 9 * (Fintype.card (Cube n) : ℝ) ∧
  ∀ i, a i = 0 ∨ a i ^ 2 = 1

theorem lin_cross (a : Fin n → ℝ) (f : Cube n → ℝ) (B : Finset (Cube n)) :
    ∑ x ∈ B, f x * lin a x = ∑ i, a i * ∑ x ∈ B, f x * sign (x i) := by
  unfold lin
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  ring

theorem lin_orth (i j : Fin n) :
    ∑ x : Cube n, sign (x i) * sign (x j) =
    if i = j then (Fintype.card (Cube n) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
    simp [hs]
  · rw [ite_eq_right h]
    have neg (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]
    have hp : ∑ x : Cube n, sign (x i) * sign (x j) =
        ∑ x : Cube n, -(sign (x i) * sign (x j)) := by
      apply Fintype.sum_equiv (Equiv.mk (flip i) (flip i) (flip_twice i) (flip_twice i))
      intro x
      simp [flip, Ne.symm h, neg]
    rw [sum_neg_distrib] at hp
    linarith

theorem lin_sq (a : Fin n → ℝ) :
    ∑ x, lin a x ^ 2 = (Fintype.card (Cube n) : ℝ) * ∑ i, a i ^ 2 := by
  simp_rw [sq, lin_cross a (lin a), mul_sum]
  apply sum_congr rfl
  intro i _
  have h : ∑ x, lin a x * sign (x i) = a i * Fintype.card (Cube n) := by
    simp_rw [mul_comm (lin a _) (sign _), lin_cross, lin_orth, mul_ite]
    simp
  rw [← mul_sum, h]
  ring

private theorem lin_norm_box (box : LinearBox n) (B : Finset (Cube n))
    (hB : 4 * B.card ≤ Fintype.card (Cube n)) (b : Fin n → ℝ)
    (hb : 0 < ∑ i, b i ^ 2) (hi : ∀ i, 3 * b i ^ 2 ≤ ∑ j, b j ^ 2)
    (h : 3 * (Fintype.card (Cube n) : ℝ) * (∑ i, b i ^ 2) ≤ 4 * ∑ x ∈ B, lin b x ^ 2) :
    4 * (∑ x ∈ B, lin b x ^ 2) = 3 * (Fintype.card (Cube n) : ℝ) * (∑ i, b i ^ 2) ∧
    ∀ i, b i = 0 ∨ 3 * b i ^ 2 = ∑ j, b j ^ 2 := by
  let t := Real.sqrt (3 / ∑ i, b i ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have he : t ^ 2 * (∑ i, b i ^ 2) = 3 := by
    unfold t
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hb.ne']
  let a := fun i => t * b i
  have hm : ∑ x ∈ B, lin a x ^ 2 = t ^ 2 * ∑ x ∈ B, lin b x ^ 2 := by
    simp only [a, lin, mul_assoc, ← mul_sum, mul_pow]
  have ha : ∑ i, a i ^ 2 = 3 := by simp only [a, mul_pow, ← mul_sum, he]
  have hai (i) : a i ^ 2 ≤ 1 := by
    simp only [a, mul_pow]
    linarith [mul_le_mul_of_nonneg_left (hi i) (sq_nonneg t)]
  have hc : 9 * (Fintype.card (Cube n) : ℝ) ≤ 4 * ∑ x ∈ B, lin a x ^ 2 := by
    rw [hm]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg t),
      congrArg (fun u => (Fintype.card (Cube n) : ℝ) * u) he]
  obtain ⟨hp,hq⟩ := box B hB a ha hai hc
  rw [hm] at hp
  constructor
  · apply mul_left_cancel₀ (sq_pos_of_ne_zero ht.ne').ne'
    linarith [congrArg (fun u => (Fintype.card (Cube n) : ℝ) * u) he]
  · intro i
    rcases hq i with h0|h1
    · left; exact (mul_eq_zero.mp h0).resolve_left ht.ne'
    · right
      simp only [a, mul_pow] at h1
      apply mul_left_cancel₀ (sq_pos_of_ne_zero ht.ne').ne'
      linarith

/-- One application of the restricted second moment matrix suffices. -/
theorem lin_reduce (box : LinearBox n) (B : Finset (Cube n))
    (hB : 4 * B.card ≤ Fintype.card (Cube n)) (a : Fin n → ℝ)
    (ha : 0 < ∑ i, a i ^ 2)
    (h : 3/4 * (∑ x, lin a x ^ 2) ≤ ∑ x ∈ B, lin a x ^ 2) :
    (∑ x ∈ B, lin a x ^ 2) = 3/4 * (∑ x, lin a x ^ 2) ∧
    ∀ i, a i = 0 ∨ 3 * a i ^ 2 = ∑ j, a j ^ 2 := by
  let b := fun i => ∑ x ∈ B, lin a x * sign (x i)
  let m := ∑ x ∈ B, lin a x ^ 2
  let N : ℝ := Fintype.card (Cube n)
  let s := ∑ i, a i ^ 2
  let t := ∑ i, b i ^ 2
  have hn : 0 < N := by unfold N; positivity
  rw [lin_sq] at h ⊢
  change 3/4 * (N*s) ≤ m at h
  change 0 < s at ha
  have hm : 0 < m := lt_of_lt_of_le (by positivity) h
  have he : ∑ i, a i * b i = m := by
    unfold b m
    rw [← lin_cross]
    simp only [sq]
  have hab : m^2 ≤ s*t := he ▸
    sum_mul_sq_le_sq_mul_sq univ a b
  have ht : 3*N*m ≤ 4*t := by
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_right h hm.le]
  have ht' : 0 < t := by linarith [show 0 < 3*N*m by positivity]
  have hi (i) : 3*b i ^ 2 ≤ t := by
    have hc := sum_mul_sq_le_sq_mul_sq B (lin a) (fun x => sign (x i))
    have hs (u : Bool) : sign u ^ 2 = 1 := by cases u <;> norm_num [sign]
    simp only [hs, sum_const, nsmul_eq_mul, mul_one] at hc
    change b i ^ 2 ≤ m * B.card at hc
    have hb : 4 * (B.card : ℝ) ≤ N := by unfold N; exact_mod_cast hB
    linarith [mul_le_mul_of_nonneg_left hb hm.le]
  have hc : t^2 ≤ m * (∑ x ∈ B, lin b x ^ 2) := by
    have hv := sum_mul_sq_le_sq_mul_sq B (lin a) (lin b)
    rw [lin_cross] at hv
    simpa only [sq, t, b, m] using hv
  have hu : 3*N*t ≤ 4 * ∑ x ∈ B, lin b x ^ 2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_right ht ht'.le]
  obtain ⟨heq, heqi⟩ := lin_norm_box box B hB b ht' hi hu
  change 4 * (∑ x ∈ B, lin b x ^ 2) = 3*N*t at heq
  have hr : 3*N*m = 4*t := by
    apply le_antisymm ht
    apply le_of_mul_le_mul_right _ ht'
    linarith [congrArg (fun u => m * u) heq]
  have hp : m = 3/4 * (N*s) := by
    apply le_antisymm _ h
    apply le_of_mul_le_mul_right _ hm
    linarith [congrArg (fun u => s*u) hr]
  refine ⟨hp, ?_⟩
  let r := 3/4 * N
  have hrs : r*s = m := by unfold r; linarith
  have hrm : r*m = t := by unfold r; linarith
  have hz : ∑ i, (r*a i - b i)^2 = 0 := by
    simp_rw [sub_sq, mul_pow, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, he]
    change r^2*s - 2*(r*m) + t = 0
    rw [sq, mul_assoc, hrs, hrm]; ring
  intro i
  have hei := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (r*a i-b i))).mp hz i (mem_univ i)
  have hi' : r*a i = b i := sub_eq_zero.mp (sq_eq_zero_iff.mp hei)
  have hr' : 0 < r := by unfold r; positivity
  rcases heqi i with h0|h1
  · left; exact (mul_eq_zero.mp (hi'.trans h0)).resolve_left hr'.ne'
  · right
    apply mul_left_cancel₀ (sq_pos_of_ne_zero hr'.ne').ne'
    rw [mul_left_comm, ← mul_pow, hi', h1, sq, mul_assoc, hrs, hrm]

theorem linear_bound (box : LinearBox n) (B : Finset (Cube n))
    (hB : 4 * B.card ≤ Fintype.card (Cube n)) (a : Fin n → ℝ) :
    (∑ x ∈ B, lin a x ^ 2) ≤ 3/4 * (∑ x, lin a x ^ 2) := by
  rcases (show 0 ≤ ∑ i, a i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h|h
  · have hz (i) : a i = 0 := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp h.symm i (mem_univ _))
    simp [lin, hz]
  · by_contra! hh
    exact hh.ne' (lin_reduce box B hB a h hh.le).1

private theorem lin_sum_sat {α : Type} (S : Finset α) (f : α → ℝ) (b : ℝ)
    (hl : ∀ x ∈ S, f x ≤ b) (hu : (S.card : ℝ) * b ≤ ∑ x ∈ S, f x) :
    ∀ x ∈ S, f x = b := by
  have h : ∑ x ∈ S, (b - f x) ≤ 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  have hn (x) (hx : x ∈ S) := sub_nonneg.mpr (hl x hx)
  intro x hx
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp
    (le_antisymm h (sum_nonneg hn)) x hx)).symm

private theorem three_terms (p q r : ℝ) (hp : p ≠ 0) (hq : p^2 = q^2) (hr : p^2 = r^2) :
    (p = q ∧ p = r ∧ (p+q+r)^2 = 9*p^2) ∨
    (¬(p = q ∧ p = r) ∧ (p+q+r)^2 = p^2) := by
  have hn : p ≠ -p := by intro h; apply hp; linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hq.symm with eq|eq <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hr.symm with er|er <;>
    rw [eq, er] <;> simp [hn]; ring

theorem linear_eq (box : LinearBox n) (B : Finset (Cube n))
    (hB : 4 * B.card ≤ Fintype.card (Cube n)) (a : Fin n → ℝ)
    (ha : 0 < ∑ i, a i^2)
    (h : 3/4 * (∑ x, lin a x ^ 2) ≤ ∑ x ∈ B, lin a x ^ 2) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i ≠ 0 ∧ a i ^ 2 = a j ^ 2 ∧
      a i ^ 2 = a k ^ 2 ∧
      (∀ x, lin a x = a i * sign (x i) + a j * sign (x j) + a k * sign (x k)) ∧
      ∀ x, x ∈ B ↔ a i * sign (x i) = a j * sign (x j) ∧
        a i * sign (x i) = a k * sign (x k) := by
  obtain ⟨he,hi⟩ := lin_reduce box B hB a ha h
  let S := univ.filter fun i => a i ≠ 0
  have hs (i) : i ∈ S ↔ a i ≠ 0 := by simp [S]
  have hv (i) (h : i ∈ S) : 3 * a i ^ 2 = ∑ j, a j ^ 2 :=
    (hi i).resolve_left ((hs i).mp h)
  have hc : S.card = 3 := by
    have hh : (S.card : ℝ) * (∑ i, a i^2) = 3 * ∑ i, a i^2 := by
      calc
        _ = ∑ i ∈ S, 3 * a i ^ 2 := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun i h => (hv i h).symm
        _ = _ := by
          unfold S
          rw [sum_filter, mul_sum]
          apply sum_congr rfl
          intro i _
          by_cases h : a i = 0 <;> simp [h]
    exact_mod_cast mul_right_cancel₀ ha.ne' hh
  obtain ⟨i,j,k,hij,hik,hjk,hS⟩ := card_eq_three.mp hc
  have hi' : i ∈ S := by simp [hS]
  have hj' : j ∈ S := by simp [hS]
  have hk' : k ∈ S := by simp [hS]
  have hp := (hs i).mp hi'
  have hi2 := hv i hi'
  have hj2 : a i ^ 2 = a j ^ 2 := by linarith [hv j hj']
  have hk2 : a i ^ 2 = a k ^ 2 := by linarith [hv k hk']
  have hlin (x : Cube n) :
      lin a x = a i * sign (x i) + a j * sign (x j) + a k * sign (x k) := by
    calc
      _ = ∑ u ∈ S, a u * sign (x u) := by
        unfold S lin
        rw [sum_filter]
        apply sum_congr rfl
        intro u _
        by_cases h : a u = 0 <;> simp [h]
      _ = _ := by simp [hS, hij, hik, hjk, add_assoc]
  refine ⟨i,j,k,hij,hik,hjk,hp,hj2,hk2,hlin,?_⟩
  have hsq (u : Fin n) (x : Cube n) : (a u * sign (x u))^2 = a u^2 := by
    cases h : x u <;> simp [sign]
  have hcase (x : Cube n) := three_terms (a i * sign (x i)) (a j * sign (x j))
    (a k * sign (x k)) (by cases hx : x i <;> simp [sign, hp])
    (by rw [hsq, hsq, hj2]) (by rw [hsq, hsq, hk2])
  simp_rw [hsq, ← hlin] at hcase
  have hpos := sq_pos_of_ne_zero hp
  have hcard : 4 * (B.card : ℝ) ≤ Fintype.card (Cube n) := by exact_mod_cast hB
  rw [lin_sq, ← hi2] at he
  have htop : ∀ x ∈ B, lin a x ^ 2 = 9 * a i^2 := by
    apply lin_sum_sat
    · intro x _
      rcases hcase x with h|h
      · exact h.2.2.le
      · linarith [h.2]
    · linarith [mul_le_mul_of_nonneg_right hcard hpos.le]
  have hbot : ∀ x ∈ Bᶜ, -(lin a x ^ 2) = -(a i^2) := by
    apply lin_sum_sat
    · intro x _
      rcases hcase x with h|h
      · linarith [h.2.2]
      · rw [h.2]
    · have hc := sum_add_sum_compl B (fun x => lin a x ^ 2)
      have hc' : (Bᶜ.card : ℝ) + (B.card : ℝ) = Fintype.card (Cube n) := by
        exact_mod_cast card_compl_add_card B
      rw [lin_sq, ← hi2] at hc
      rw [sum_neg_distrib]
      linarith [mul_le_mul_of_nonneg_right hcard hpos.le,
        congrArg (fun u => u * a i^2) hc']
  intro x
  constructor
  · intro hx
    rcases hcase x with h|h
    · exact ⟨h.1,h.2.1⟩
    · linarith [h.2, htop x hx]
  · intro hx
    by_contra hxb
    rcases hcase x with h|h
    · linarith [h.2.2, hbot x (mem_compl.mpr hxb)]
    · exact h.1 hx

end QuadraticSigns
