module

public import Four.SmallLarge
public import Four.Relative

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1600000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {n k : ℕ} {A : Fin n → Mat d K} {P Q : Mat d K}

lemma high_equal [NeZero n] (p : Cyclic n) {B : Fin n → Mat d ℂ} (hb : ∀ i, 0 ≤ B i)
    (v : Mat d ℂ)
    (h : ∀ a : Fin n, a ≠ 0 → (colMap B)ᴴ * ((p.unitaryPhase a).val * (colMap B * v)) = (0 : Mat d ℂ)) :
    ∀ i, B i * v = avg n • (S B * v) := by
  have e (a : Fin n) : (p.unitaryPhase a (d := d)).val =
      ∑ j : Fin n, p.w a j • coord d ℂ j := by
    ext i j
    by_cases t : i = j
    · subst j
      simp [Cyclic.unitaryPhase,coord,Matrix.sum_apply]
    · simp [Cyclic.unitaryPhase,coord,Matrix.sum_apply,diagonal_apply_ne _ t]
  have g (a : Fin n) (ha : a ≠ 0) : ∑ j, p.w a j • (B j * v) = 0 := by
    have w := h a ha
    rw [e] at w
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul] at w
    simpa only [← Matrix.mul_assoc,col_coord hb] using w
  intro i
  let f (a : Fin n) := star (p.w a i) • ∑ j, p.w a j • (B j * v)
  have u : ∑ a, f a = S B * v := by
    rw [sum_eq_single 0]
    · simp only [f,p.symm 0,p.zero,star_one,one_smul,S,Matrix.sum_mul]
    · intro a _ ne
      simp only [f,g a ne,smul_zero]
    · simp
  have m (j) : ∑ a, star (p.w a i) * p.w a j = if j = i then (n:ℂ) else 0 := by
    simp_rw [mul_comm (star (p.w _ i))]
    exact p.ortho j i
  unfold f at u
  simp only [Finset.smul_sum,smul_smul] at u
  rw [sum_comm] at u
  simp only [← Finset.sum_smul,m,ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true] at u
  rw [← u,avg,Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

lemma large_top_complex (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (p : Proj P) (q : Proj Q) (o : P*Q=0) (et : tr P + tr Q = k)
    (eq : tr ((P-Q)*scaled A) = ky (fourthHerm ha) k)
    (U : unitaryGroup d K) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i) (s : S A = spec U x)
    {t : ℝ} (ht : 0 ≤ t)
    (high : ∀ i, Three.cm (A i) * spec (Three.cmU U) (fun j => if t < x j then 1 else 0) =
      avg n • (S (fun j => Three.cm (A j)) * spec (Three.cmU U) (fun j => if t < x j then 1 else 0)))
    (base : 0 < t → ∃ f : d → ℝ, (∀ j, x j ≤ t → f j = 1) ∧
      let R := spec (Three.cmU U) f
      S (fun i => R*Three.cm (A i)*R) ≤ t • (1 : Mat d ℂ) ∧
      tr ((Three.cm P-Three.cm Q)*scaled (fun i => R*Three.cm (A i)*R)) = k*t^4) :
    TopCommon ha k := by
  refine large_top hn ha hk p q o et eq U x hx s ht ?_ ?_
  · intro i
    apply Three.cm_inj
    rw [map_mul,Three.cm_scale,map_mul,Three.cm_spec]
    simpa only [S,map_sum] using high i
  · intro a
    obtain ⟨f,b,u,v⟩ := base a
    refine ⟨f,b,?_⟩
    dsimp only
    constructor
    · rw [← sub_nonneg]
      apply reflect_pos
      simpa only [map_sub,Three.cm_scale,map_one,S,map_sum,map_mul,Three.cm_spec] using
        sub_nonneg.mpr u
    · rw [← Three.cm_tr,map_mul,map_sub,← complex_scaled]
      simpa only [map_mul,Three.cm_spec] using v

end
end UI4.Small
