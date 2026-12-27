module

public import Four.SmallScale
public import Four.SmallSupport

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1800000
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable {P Q E X Z R : Mat d ℂ} {n : ℕ} [NeZero n] {k : ℕ}

omit [DecidableEq d] in
lemma support_cutoff (x : d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ t : ℝ, 0 < t ∧ ∑ i, x i ^ 4 =
      ((univ.filter fun i => 0 < x i).card : ℝ) * t^4 + ∑ i, max (x i ^ 4 - t^4) 0 := by
  let A := univ.filter fun i => 0 < x i
  obtain ⟨t,ht,lo⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ A, t ≤ x i := by
    by_cases h : A.Nonempty
    · obtain ⟨i,hi,lo⟩ := exists_min_image A x h
      exact ⟨_,(mem_filter.mp hi).2,lo⟩
    · exact ⟨1,one_pos,fun i hi => (h ⟨i,hi⟩).elim⟩
  refine ⟨t,ht,?_⟩
  have h (i) (hi : i ∉ A) : x i = 0 :=
    le_antisymm (le_of_not_gt (fun u => hi (mem_filter.mpr ⟨mem_univ _,u⟩))) (hx i)
  rw [← sum_subset (subset_univ A) (f := fun i => x i ^ 4) (fun i _ hi => by simp [h i hi]),
    ← sum_subset (subset_univ A) (f := fun i => max (x i ^ 4 - t^4) 0)
      (fun i _ hi => by simp [h i hi, max_eq_right (show -(t^4) ≤ 0 by simpa using pow_nonneg ht.le 4)])]
  rw [sum_congr (s₁ := A) (f := fun i => max (x i ^ 4 - t^4) 0) rfl
    (fun i hi => max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ ht.le (lo i hi) 4))),
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [A]; ring

lemma full_bound (g : Goal m n T) (C : Fin n → Matrix m d ℂ)
    (U : unitaryGroup d ℂ) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (e : Family C (spec U x) Z) (z : Z.IsHermitian) (p : Proj P) (q : Proj Q) :
    tr ((P-Q)*Z) ≤ ∑ i, x i ^ 4 ∧
    (Sharp m n T → tr ((P-Q)*Z) = ∑ i, x i ^ 4 → Vanish C 1 0) := by
  obtain ⟨R,r,rt,xr⟩ := spectral_support U x hx
  have rc (i) := column_support (C i) (e i).1 xr
  have rz : R * Z = Z := by
    have d : R * (C 0)ᴴ = (C 0)ᴴ := by
      rw [← r.adj,← conjTranspose_mul,rc]
    rw [← (e 0).2,← Matrix.mul_assoc,← Matrix.mul_assoc,d]
  obtain ⟨J,L,j,l,ol,le,high⟩ := signed_support z r rz p q
  obtain ⟨t,ht,cut⟩ := support_cutoff x hx
  obtain ⟨u,v⟩ := scaled_estimate g C U x hx e j l ol ht
  rw [← rt] at cut
  have tp := pow_pos ht 4
  have b := add_le_add_left (mul_le_mul_of_nonneg_right (tr_mono le) tp.le)
    (∑ i, max (x i ^ 4 - t ^ 4) 0)
  rw [cut]
  refine ⟨high.trans (u.trans b),fun sh eq => ?_⟩
  have jl : J+L = R := by
    apply sub_eq_zero.mp
    have a := tr_zero (sub_nonneg.mpr le) (by
      rw [tr_sub]
      have eq' := le_antisymm b (eq.ge.trans (high.trans u))
      exact sub_eq_zero.mpr (mul_right_cancel₀ tp.ne' (add_right_cancel eq').symm))
    exact (neg_eq_zero.mp (by rw [neg_sub,a]))
  have c := v sh (le_antisymm u (b.trans (eq.ge.trans high)))
  intro i k ne
  obtain ⟨cl,cj⟩ := c i k ne
  refine ⟨Matrix.mul_zero _,?_⟩
  have cc : C i * J = C i := by
    have h := rc i
    rw [← jl,Matrix.mul_add,cl,add_zero] at h
    exact h
  rw [Matrix.mul_one,← cc]
  exact cj

/-- The original support gives a comparison even at a zero cutoff.
For a positive cutoff use the smallest selected eigenvalue. -/
theorem family_bound (g : Goal m n T) (C : Fin n → Matrix m d ℂ)
    (U : unitaryGroup d ℂ) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (e : Family C (spec U x) Z) (z : Z.IsHermitian)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) (et : tr (P+Q) = k)
    (hk : k ≤ Fintype.card d) :
    tr ((P-Q)*Z) ≤ fan (fun i => x i ^ 4) k ∧
    (Sharp m n T → tr ((P-Q)*Z) = fan (fun i => x i ^ 4) k →
      Vanish C P Q ∨ Vanish C 1 0) := by
  by_cases h : k = 0
  · subst k
    rw [tr_add,Nat.cast_zero] at et
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (tr_nn p.pos) (tr_nn q.pos)).mp et
    rw [tr_zero p.pos a,tr_zero q.pos b]
    simp [tr,fan,pref,Vanish]
  let y := fun i => x i ^ 4
  let I := tops y hk
  have sz : I.card = k := size y hk
  obtain ⟨i,hi,lo⟩ := exists_min_image I y (card_pos.mp (sz.symm ▸ Nat.pos_of_ne_zero h))
  rcases (hx i).eq_or_lt with hz|ht
  · have f : fan y k = ∑ j, x j ^ 4 := by
      rw [fan_eq _ hk]
      refine sum_subset (subset_univ I) fun j _ hj => ?_
      apply le_antisymm _ (pow_nonneg (hx j) _)
      exact (best y hk i hi j hj).trans (by simp [y,← hz])
    change tr ((P-Q)*Z) ≤ fan y k ∧ (Sharp m n T → tr ((P-Q)*Z) = fan y k → _)
    rw [f]
    obtain ⟨u,v⟩ := full_bound g C U x hx e z p q
    exact ⟨u,fun sh eq => Or.inr (v sh eq)⟩
  · obtain ⟨u,v⟩ := scaled_estimate g C U x hx e p q o ht
    rw [et] at u v
    have f := fan_cutoff y hk (t := y i) lo (fun j hj => best y hk i hi j hj)
    change tr ((P-Q)*Z) ≤ fan y k ∧ (Sharp m n T → tr ((P-Q)*Z) = fan y k → _)
    rw [f]
    exact ⟨u,fun sh eq => Or.inl (v sh eq)⟩

end
end UI4.Small
