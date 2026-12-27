module

public import Four.SmallCost

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 2000000
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable {P Q E X Z : Mat d ℂ} {n : ℕ} [NeZero n]

/-- The same compressed cubic at every translate. -/
def Family (C : Fin n → Matrix m d ℂ) (X Z : Mat d ℂ) :=
  ∀ i, (C i)ᴴ * C i = X ∧ (C i)ᴴ * T (fun j => C j * (C j)ᴴ) i * C i = Z

def Vanish (C : Fin n → Matrix m d ℂ) (P Q : Mat d ℂ) :=
  ∀ i j, i ≠ j → C i * Q = 0 ∧ (C j)ᴴ * (C i * P) = 0

lemma one_estimate (g : Goal m n T) (C : Fin n → Matrix m d ℂ)
    (U : unitaryGroup d ℂ) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (e : Family C (spec U x) Z) (p : Proj P) (q : Proj Q) (o : P*Q = 0) :
    tr ((P-Q)*Z) ≤ tr (P+Q) + ∑ i, max (x i ^ 4 - 1) 0 ∧
    (Sharp m n T → tr ((P-Q)*Z) = tr (P+Q) + ∑ i, max (x i ^ 4 - 1) 0 →
      Vanish C P Q) := by
  choose s sx su sv sb using fun i => normalized (C i) U x hx (e i).1 p q o
  have r : score T s = 20 * ((n:ℝ) * tr ((P-Q)*Z)) := by
    have f (i : Fin n) :
        tr (((s i).u - (s i).v) * T (fun j => (s j).X) i) = tr ((P-Q)*Z) := by
      simp only [su,sv,sx,Matrix.sub_mul,tr_sub,Three.lift_tr,(e i).2]
    simp [score,f]
  have b := sum_le_sum (s := univ) fun i _ => sb i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have a := g s
  have u := a.trans b
  rw [r,mul_left_comm] at u
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨le_of_mul_le_mul_left (le_of_mul_le_mul_left u hn) (by norm_num),?_⟩
  intro sh eq i j ne
  have ae : score T s = ∑ i, bill (s i) := by
    refine le_antisymm a (b.trans ?_)
    rw [r,eq,mul_left_comm]
  obtain ⟨v,h⟩ := sh s ae i j ne
  rw [sv,lift_eq _ q] at v
  rw [sx,su,lift_eq _ p] at h
  exact ⟨self_mul_conjTranspose_eq_zero.mp v,Three.orthogonal _ _ h⟩

omit [DecidableEq m] in
lemma T_scale (M : Fin n → Mat m ℂ) (a : ℝ) (i : Fin n) :
    T (fun j => a • M j) i = a^3 • T M i := by
  simp only [T,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Finset.smul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun l _ => ?_
  congr 1; ring

omit [DecidableEq d] [DecidableEq m] in
lemma family_scale {C : Fin n → Matrix m d ℂ} (e : Family C X Z) (r : ℝ) :
    Family (fun j => r • C j) ((r*r) • X) ((r*r)^4 • Z) := by
  intro i
  have h (j : Fin n) : (r • C j) * (r • C j)ᴴ = (r*r) • (C j * (C j)ᴴ) := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [h,T_scale]
  simp only [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,(e i).1,(e i).2]
  refine ⟨trivial,?_⟩
  congr 1
  ring

lemma spec_scale (U : unitaryGroup d ℂ) (x : d → ℝ) (r : ℝ) :
    r • spec U x = spec U (fun i => r*x i) := by
  rw [← spec_mul U (fun _ => r) x, spec_const,Matrix.smul_mul,Matrix.one_mul]

/-- Cutoff estimate (9) at arbitrary positive t, including propagation of
equality in the trace certificate. -/
lemma scaled_estimate (g : Goal m n T) (C : Fin n → Matrix m d ℂ)
    (U : unitaryGroup d ℂ) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (e : Family C (spec U x) Z) (p : Proj P) (q : Proj Q) (o : P*Q = 0)
    {t : ℝ} (ht : 0 < t) :
    tr ((P-Q)*Z) ≤ tr (P+Q)*t^4 + ∑ i, max (x i ^ 4 - t^4) 0 ∧
    (Sharp m n T → tr ((P-Q)*Z) = tr (P+Q)*t^4 + ∑ i, max (x i ^ 4 - t^4) 0 →
      Vanish C P Q) := by
  let r := Real.sqrt t⁻¹
  have rp : 0 < r := Real.sqrt_pos.mpr (inv_pos.mpr ht)
  have rr : r*r = t⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr ht.le)
  have h := family_scale e r
  rw [rr,spec_scale] at h
  have b := one_estimate g _ U _ (fun i => mul_nonneg (inv_nonneg.mpr ht.le) (hx i)) h p q o
  have u := pow_pos (inv_pos.mpr ht) 4
  have v : t⁻¹^4 * t^4 = 1 := by rw [inv_pow,inv_mul_cancel₀ (pow_pos ht 4).ne']
  have c : tr (P+Q) + ∑ i, max ((t⁻¹*x i)^4-1) 0 =
      t⁻¹^4 * (tr (P+Q)*t^4 + ∑ i, max (x i ^ 4 - t^4) 0) := by
    rw [mul_add,mul_left_comm,v,mul_one,mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_max_of_nonneg _ _ u.le,mul_sub,mul_zero,v,mul_pow]
  rw [c,Matrix.mul_smul,tr_smul] at b
  refine ⟨le_of_mul_le_mul_left b.1 u,fun sh eq i j ne => ?_⟩
  obtain ⟨a,l⟩ := b.2 sh (by rw [eq]) i j ne
  rw [Matrix.smul_mul] at a
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul] at l
  exact ⟨(smul_eq_zero.mp a).resolve_left rp.ne',
    (smul_eq_zero.mp ((smul_eq_zero.mp l).resolve_left rp.ne')).resolve_left rp.ne'⟩

end
end UI4.Small
