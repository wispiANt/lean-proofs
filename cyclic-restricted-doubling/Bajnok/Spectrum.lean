module

public import Bajnok.Wang
public import Bajnok.Lifts
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

open Finset
namespace Bajnok.Wang
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]
local notation "G" => ZMod n

structure Character (n : ℕ) (K : Type*) [Field K] where
  f : ZMod n → K
  inj : Function.Injective f
  nz : ∀ x, f x ≠ 0
  add : ∀ x y, f (x+y) = f x * f y
  zero : f 0 = 1
  root : ∀ x, f x ^ n = 1

lemma exists_char : Nonempty (Character n (AlgebraicClosure ℚ)) := by
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
  refine ⟨⟨fun x => ζ ^ x.val,?_,?_,?_,?_,?_⟩⟩
  · exact fun x y e => ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) e)
  · exact fun _ => pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))
  · intro x y
    rw [ZMod.val_add,← pow_add]
    exact (show ζ ^ ((x.val + y.val) % n) = _ by
      simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ (x.val+y.val))
  · simp
  · intro x
    rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]

def wave (A : Finset G) (c u : G → K) (i : ℤ) := ∑ x ∈ A, u x * c x ^ i

omit [NeZero n] in
lemma weights (A : Finset G) (c : G → K) (inj : Function.Injective c)
    (nz : ∀ x, c x ≠ 0) (s : ℤ) :
    ∃ u : G → K, (∀ x ∈ A, u x ≠ 0) ∧
      ∀ i : ℤ, s ≤ i → i < s + A.card - 1 → wave A c u i = 0 := by
  let D := fun x => ∏ y ∈ A.erase x, (c x - c y)
  refine ⟨fun x => (c x ^ s * D x)⁻¹,?_,?_⟩
  · intro x _
    exact inv_ne_zero (mul_ne_zero (zpow_ne_zero _ (nz _))
      (prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (mt (@inj x y) (mem_erase.mp hy).1.symm)))
  intro i l h
  let j := (i-s).toNat
  have ej : i = s + j := by unfold j; omega
  have hj : j < A.card - 1 := by omega
  have eq := Lagrange.coeff_eq_sum (s := A) inj.injOn (P := Polynomial.X ^ j)
    (by rw [Polynomial.degree_X_pow]; exact_mod_cast (show j < A.card by omega))
  rw [Polynomial.coeff_X_pow,ite_eq_right (by omega)] at eq
  refine Eq.trans ?_ eq.symm
  apply sum_congr rfl
  intro x hx
  simp only [Polynomial.eval_pow,Polynomial.eval_X]
  rw [ej,zpow_add₀ (nz _),zpow_natCast]
  change (c x ^ s * D x)⁻¹ * (c x ^ s * c x ^ j) = c x ^ j / D x
  rw [mul_inv,← mul_assoc,mul_right_comm _ (D x)⁻¹,inv_mul_cancel₀ (zpow_ne_zero _ (nz _)),one_mul,
    div_eq_mul_inv,mul_comm]

def F (U V : ℤ → K) (j i : ℤ) := U i * V (i+j) - U (i+1) * V (i+j-1)
def H (U V : ℤ → K) (i : ℤ) := F U V 2 (i-1)

variable {A B : Finset (ZMod n)} {c : ZMod n → K}

omit [NeZero n] in
lemma expand (u v : G → K) (nz : ∀ x, c x ≠ 0) (i j : ℤ) :
    F (wave A c u) (wave B c v) j i =
      ∑ x ∈ A, ∑ y ∈ B, u x * v y * (c y - c x) * c y ^ (j-1) * (c x*c y)^i := by
  unfold F wave
  simp only [sum_mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show i+j-1 = i+(j-1) by omega,show i+j = i+(j-1)+1 by omega,
    zpow_add₀ (nz y),zpow_add₀ (nz y),zpow_add₀ (nz x),zpow_one,zpow_one,mul_zpow]
  ring

def freqs (C : Finset G) (g : G → K) (r : Fin C.card) : K := g (C.equivFin.symm r).val

omit [NeZero n] in
lemma spectrum (u v : G → K) (nz : ∀ x, c x ≠ 0) (g : G → K)
    (hg : ∀ x y, g (x+y) = c x * c y) (j : ℤ) :
    ExpSeq (freqs (wedge A B) g) (F (wave A c u) (wave B c v) j) := by
  let C := wedge A B
  let w (x y : G) := u x * v y * (c y - c x) * c y ^ (j-1)
  let coeff (z : G) := ∑ x ∈ A, ∑ y ∈ B, if x+y = z then w x y else 0
  refine ⟨fun r => coeff (C.equivFin.symm r).val, fun i => ?_⟩
  rw [expand u v nz]
  have eq : (∑ r, coeff (C.equivFin.symm r).val * freqs C g r ^ i) =
      ∑ z ∈ C, coeff z * g z ^ i := by
    exact (Equiv.sum_comp C.equivFin.symm (fun z : C => coeff z.val * g z.val ^ i)).trans
      (sum_attach C (fun z => coeff z * g z ^ i))
  rw [eq]
  simp only [coeff,sum_mul]
  rw [sum_comm (s := C)]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm (s := C)]
  apply sum_congr rfl
  intro y hy
  by_cases ne : x = y
  · subst y; simp [w]
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq,ite_eq_left (show x+y ∈ C from mem_wedge.mpr ⟨_,hx,_,hy,ne,rfl⟩),hg]

omit [NeZero n] in
lemma periodic_wave (A : Finset G) (u : G → K) (nz : ∀ x, c x ≠ 0)
    (root : ∀ x, c x ^ n = 1) : Function.Periodic (wave A c u) (n : ℤ) := by
  intro i
  apply sum_congr rfl
  intro x _
  rw [zpow_add₀ (nz x),zpow_natCast,root,mul_one]

omit [NeZero n] in
lemma moment (u v : G → K) {a : G} (unique : UniqueAt A B a)
    (nz : ∀ x, c x ≠ 0) (root : ∀ x, c x ^ n = 1) (one : c a = 1)
    (sep : ∀ x y, c x * c y = 1 → x+y = dbl a) (j : ℤ) :
    (∑ i ∈ range n, wave A c u i * wave B c v (i+j)) = u a * v a * n := by
  have aux (x y : G) (bad : c x * c y ≠ 1) :
      (∑ i ∈ range n, u x * c x ^ (i : ℤ) * (v y * c y ^ ((i : ℤ)+j))) = 0 := by
    have geom : (∑ i ∈ range n, (c x*c y)^i) = 0 := by
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr bad)
      rw [geom_sum_mul,mul_pow,root,root,one_mul,sub_self]
    rw [← mul_zero (u x * v y * c y ^ j),← geom,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [zpow_add₀ (nz y),zpow_natCast,zpow_natCast,mul_pow]
    ring
  simp only [wave,sum_mul_sum]
  rw [sum_comm,sum_eq_single_of_mem a unique.1]
  · rw [sum_comm,sum_eq_single_of_mem a unique.2.1]
    · simp [one,mul_comm]
    · intro y hy ne
      exact aux a y (fun eq => ne (unique.2.2 a unique.1 y hy (sep _ _ eq)).2)
  · intro x hx ne
    rw [sum_comm]
    exact sum_eq_zero fun y hy => aux x y (fun eq => ne (unique.2.2 x hx y hy (sep _ _ eq)).1)

end
end Bajnok.Wang
