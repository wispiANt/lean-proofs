module

public import Gram.Average
public import Gram.Iteration

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram.Strings.Pair

structure Params where
  a : ℕ → ℝ
  u : ℕ → ℝ
  ap : ∀ k, 0 < a k
  up : ∀ k, 0 < u k

variable {n N m : ℕ} (P : Params)
def top (k : ℕ) := √(√(P.a k))
def bot (k : ℕ) := √(P.u k) / top P k
lemma ts (k : ℕ) : (top P k * top P k)^2 = P.a k := by
  unfold top
  rw [mul_self_sqrt (by positivity), sq_sqrt (P.ap _).le]
lemma tb (k : ℕ) : top P k * bot P k = √(P.u k) := by
  unfold bot
  exact mul_div_cancel₀ _ (by have := P.ap k; unfold top; positivity)
lemma bs (k : ℕ) : (bot P k * bot P k)^2 = P.u k ^ 2 / P.a k := by
  have he : (top P k * bot P k)^2 = P.u k := by rw [tb,sq_sqrt (P.up k).le]
  rw [← ts P, eq_div_iff (by rw [ts]; exact (P.ap _).ne'), ← he]
  ring

def sign (b : Bool) : ℝ := if b then 1 else -1
def basis (w : V N) : V N → ℝ := Pi.single w 1
def v (i : Fin N) (b : Bool) (w : V N) :=
  top P (depth w) • basis w + (sign b * bot P (depth w)) • basis (child w i)
def B (m : ℕ) (i : Fin N) (b : Bool) : Mat (dim N) :=
  ∑ w ∈ parents m i, vecMulVec (v P i b w) (v P i b w)
abbrev Lab (N n : ℕ) := (Fin N × Bool) ↪ Fin n
def A (m : ℕ) (e : Lab N n) : Fin n → Mat (dim N) :=
  Function.extend e (fun t => B P m t.1 t.2) (fun _ => 0)
@[simp] lemma on (e : Lab N n) (i : Fin N) (b : Bool) :
    A P m e (e (i,b)) = B P m i b := e.injective.extend_apply _ _ _

theorem psd (e : Lab N n) (j : Fin n) : (A P m e j).PosSemidef := by
  by_cases he : ∃ t, e t = j
  · obtain ⟨⟨i,b⟩,rfl⟩ := he
    rw [on, ← nonneg_iff_posSemidef]
    apply Finset.sum_nonneg
    intro w _
    apply nonneg_iff_posSemidef.mpr
    simpa using posSemidef_vecMulVec_self_star (v P i b w)
  · rw [A, Function.extend_apply' _ _ _ he]
    exact PosSemidef.zero

lemma diff {i : Fin N} {w : V N} (hi : i ∈ fresh w) : child w i ≠ w := by
  intro he; have := child_depth hi; rw [he] at this; omega

lemma used {i : Fin N} {w : V N} (hi : i ∈ fresh w) : i ∉ fresh (child w i) := by
  simp [fresh,word_child hi]

lemma support {i : Fin N} {b : Bool} {w z : V N} (he : v P i b w z ≠ 0) :
    z = w ∨ z = child w i := by
  by_contra! hh
  simp [v,basis, Pi.single_eq_of_ne hh.1, Pi.single_eq_of_ne hh.2] at he

lemma disjoint {i : Fin N} {b : Bool} {w u z : V N}
    (hw : i ∈ fresh w) (hu : i ∈ fresh u)
    (h1 : v P i b w z ≠ 0) (h2 : v P i b u z ≠ 0) : w = u := by
  rcases support P h1 with rfl|rfl <;> rcases support P h2 with he|he
  · exact he
  · rw [he] at hw; exact (used hu hw).elim
  · rw [← he] at hu; exact (used hw hu).elim
  · exact (child_inj hw hu he).2

lemma action {i : Fin N} {w : V N} (hw : depth w < m) (hi : i ∈ fresh w) (b : Bool) :
    B P m i b *ᵥ basis w =
      (top P (depth w)*top P (depth w)) • basis w +
      (sign b * √(P.u (depth w))) • basis (child w i) := by
  have h : w ∈ parents m i := by simp [parents,hw,hi]
  rw [basis, mulVec_single_one]
  ext z
  rw [col_apply, B, Matrix.sum_apply, sum_eq_single_of_mem w h, vecMulVec_apply]
  · have hv : v P i b w w = top P (depth w) := by
      simp [v,basis, Pi.single_eq_of_ne (diff hi).symm]
    rw [hv, ← tb P]
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basis]
    ring
  · intro u hu he
    rw [vecMulVec_apply]
    have hv : v P i b u w = 0 := by
      by_contra h'
      rcases support P h' with rfl|e
      · contradiction
      rw [e] at hi
      exact used (mem_filter.mp hu).2.2 hi
    rw [hv, mul_zero]

lemma eval (i : Fin N) (b : Bool) (w : V N) (x : V N → ℝ) :
    v P i b w ⬝ᵥ x = top P (depth w)*x w + sign b*bot P (depth w)*x (child w i) := by
  simp [v,basis,add_dotProduct,smul_dotProduct,single_dotProduct]

lemma row_sq (i : Fin N) (b : Bool) (x : V N → ℝ) (z : V N) (m : ℕ) :
    ((B P m i b *ᵥ x) z)^2 =
      ∑ w ∈ parents m i, (v P i b w z)^2 * (v P i b w ⬝ᵥ x)^2 := by
  let D := fun w => v P i b w ⬝ᵥ x
  have e : (B P m i b *ᵥ x) z = ∑ w ∈ parents m i, v P i b w z * D w := by
    rw [B, sum_mulVec, Finset.sum_apply]
    apply sum_congr rfl
    intro w _
    rw [vecMulVec_mulVec]
    rfl
  rw [e,sq,Finset.sum_mul]
  apply sum_congr rfl
  intro w hw
  by_cases he : v P i b w z = 0
  · simp [he]
  rw [sum_eq_single_of_mem w hw]
  · rw [← sq, mul_pow]
  intro u hu hne
  have hv : v P i b u z = 0 := by
    by_contra h'
    exact hne (disjoint P (mem_filter.mp hu).2.2 (mem_filter.mp hw).2.2 h' he)
  rw [hv,zero_mul]
end Gram.Strings.Pair
