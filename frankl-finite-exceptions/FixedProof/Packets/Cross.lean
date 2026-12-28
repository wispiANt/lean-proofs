module

public import FixedProof.Packets.End
public import FixedProof.Packets.WordOp

@[expose] public section

/-!
# Second moments of the differences `Z_j = t_j - V_j`, inequality (C)

`zeta j` is the conditional mean of `Z_j` given the word of row `j` at time `0`.
-/

open Finset LastTools

namespace Packets
namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ} {D : Fin r → Finset (X.ι → Fin r)}

lemma U_um (g : (X.ι → Fin r) → ℝ) : X.U g = um g := rfl

/-- **(B)** -/
theorem cmpB {i m : Fin r} (him : i ≠ m) {y z : ℤ} (hy : |y| ≤ X.N) (hz : |z| ≤ X.N) (α β : (X.ι → Fin r) → ℝ) :
    |X.E (fun ω => trW X.N X.η X.v i y α (X.Y i 0 0 ω) * trW X.N X.η X.v m z β (X.Y m 0 0 ω)) -
        X.E (fun ω => α (X.Y i 0 y ω) * β (X.Y m 0 z ω))| ≤
      cC r * (X.τ * X.η * (|(y : ℝ)| + |(z : ℝ)| + 1)) *
        (√(X.E fun ω => α (X.Y i 0 y ω) ^ 2) * √(X.E fun ω => β (X.Y m 0 z ω) ^ 2)) := by
  have p1 := X.τ_pos; have p2 := X.η_pos; have hr := X.r3
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  have hy' : |(y : ℝ)| ≤ X.N := by exact_mod_cast hy
  have hz' : |(z : ℝ)| ≤ X.N := by exact_mod_cast hz
  have hN : (1 : ℝ) ≤ X.N := by
    have h1 := X.L_pos; have h2 := X.hr
    have : 1 ≤ X.N := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h1
    exact_mod_cast this
  set H : ℝ := |(y : ℝ)| + |(z : ℝ)| + 1 with hH
  have hH0 : 0 < H := by positivity
  have hd := X.ηdist (H := H) (by linarith)
  have h10 : (r : ℝ) * X.τ ≤ 1 / 8 := by
    have h1 := X.small1; have h2 := X.R_ge
    have : (r : ℝ) * X.τ ≤ r ^ 6 * r.factorial * (X.τ * X.R) := by
      calc (r : ℝ) * X.τ = r * 1 * (X.τ * 1) := by ring
        _ ≤ r ^ 6 * r.factorial * (X.τ * X.R) := by gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have key := pairCompare (N := X.N) (η := X.η) (a0 := r * X.τ) (S := r) (a := X.a) (v := X.v) X.sm X.a_le h10 X.sum_a_sq.le
    him X.hr hy hz (H := H) (by rw [Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; linarith) (by positivity)
    (by have : 32 * r * r.factorial * (r * X.τ) * X.η * H = 32 / 1600 * (1600 * r ^ 2 * r.factorial * X.τ * (X.η * H)) := by ring
        rw [this]; linarith) α β
  have e1 : ∀ i ω, X.Y i 0 0 ω = fun p => (ω p).1 i := fun i ω => by funext p; simp [Y]
  simp only [e1]
  refine key.trans (le_of_eq ?_)
  unfold cC; unfold E Y; ring

/-- the joint law of two rows at time `0` -/
lemma joint {i m : Fin r} (him : i ≠ m) (f g : (X.ι → Fin r) → ℝ) :
    X.E (fun ω => f (X.Y i 0 0 ω) * g (X.Y m 0 0 ω)) =
      um fun x => um fun y => f x * g y * ∏ p, (1 - 1 / ((r : ℝ) - 1) * kp (x p) (y p)) := by
  have hr := X.r3
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have h1 := sum_push (fun ω : X.ι → Out r X.N => ∏ p, wt X.η (X.v p) (ω p)) (fun ω p => ((ω p).1 i, (ω p).1 m))
    fun u : X.ι → Fin r × Fin r => f (fun p => (u p).1) * g fun p => (u p).2
  have h2 : X.E (fun ω => f (X.Y i 0 0 ω) * g (X.Y m 0 0 ω)) = ∑ ω : X.ι → Out r X.N, (∏ p, wt X.η (X.v p) (ω p)) *
      (f (fun p => (ω p).1 i) * g fun p => (ω p).1 m) := by
    unfold E EW imean
    refine sum_congr rfl fun ω _ => ?_
    have e1 : ∀ i, X.Y i 0 0 ω = fun p => (ω p).1 i := fun i => by funext p; simp [Y]
    beta_reduce; rw [e1, e1]
  rw [h2, ← h1, ← (Equiv.arrowProdEquivProdArrow X.ι (fun _ => Fin r) (fun _ => Fin r)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [um_eq, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← push_prod (fun p => wt X.η (X.v p)) (fun ω : Out r X.N => (ω.1 i, ω.1 m))]
  have e : ∀ p, push (wt X.η (X.v p)) (fun ω : Out r X.N => (ω.1 i, ω.1 m))
      ((Equiv.arrowProdEquivProdArrow X.ι (fun _ => Fin r) (fun _ => Fin r)).symm (x, y) p) =
      1 / r * (1 / r) * (1 - 1 / ((r : ℝ) - 1) * kp (x p) (y p)) := by
    intro p
    have e2 : ((Equiv.arrowProdEquivProdArrow X.ι (fun _ => Fin r) (fun _ => Fin r)).symm (x, y) p) = (x p, y p) := rfl
    rw [e2]
    have e3 : push (wt X.η (X.v p)) (fun ω : Out r X.N => (ω.1 i, ω.1 m)) (x p, y p) =
        ∑ ω : Out r X.N, wt X.η (X.v p) ω * (if ω.1 i = x p ∧ ω.1 m = y p then 1 else 0) := by
      unfold push; refine sum_congr rfl fun ω _ => ?_
      simp only [Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    rw [e3, sum_wt']
    simp only [sub_self, mul_zero, sum_const_zero, add_zero]
    rw [sum_perm_two X.r2 him fun a b => if a = x p ∧ b = y p then 1 else 0]
    have hf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have a1 : ∑ j, ∑ l, (if j = x p ∧ l = y p then (1 : ℝ) else 0) = 1 := by
      rw [Fintype.sum_eq_single (x p) (fun j hj => by simp [hj])]; simp
    have a2 : ∑ j, (if j = x p ∧ j = y p then (1 : ℝ) else 0) = if x p = y p then 1 else 0 := by
      rw [Fintype.sum_eq_single (x p) (fun j hj => by simp [hj])]; simp
    rw [a1, a2]; unfold kp
    split_ifs <;> field_simp <;> ring
  simp only [e, prod_mul_distrib]
  simp [Equiv.arrowProdEquivProdArrow]; ring

/-! ### the difference as a finite sum -/

/-- times, functions and coefficients of the terms of `Z_j` -/
def tim : Option ℤ → ℤ := fun k => k.elim 0 id
noncomputable def fn (X : World r) (D : Finset (X.ι → Fin r)) (k : Option ℤ) : (X.ι → Fin r) → ℝ :=
  k.elim (fun x => -X.V x) (X.bet D)
noncomputable def co (X : World r) (k : Option ℤ) : ℝ := k.elim 1 fun _ => X.η
/-- the index set -/
def ix (X : World r) : Finset (Option ℤ) := insertNone X.win

/-- the difference of cutoff and score -/
noncomputable def Zj (X : World r) (D : Finset (X.ι → Fin r)) (j : Fin r) (ω : X.Ω) : ℝ := X.t D j ω - X.V0 j ω

/-- its conditional mean given the word at time `0` -/
noncomputable def zeta (X : World r) (D : Finset (X.ι → Fin r)) (j : Fin r) (x : X.ι → Fin r) : ℝ :=
  ∑ k ∈ X.ix, X.co k * trW X.N X.η X.v j (tim k) (X.fn D k) x

lemma Zj_eq (D : Finset (X.ι → Fin r)) (j : Fin r) (ω : X.Ω) :
    X.Zj D j ω = ∑ k ∈ X.ix, X.co k * X.fn D k (X.Y j 0 (tim k) ω) := by
  unfold ix; rw [sum_insertNone]
  unfold Zj t; rw [X.T_eq, mul_sum]
  simp only [co, fn, tim, Option.elim_none, Option.elim_some, zero_add, id, one_mul]
  unfold V0; ring

lemma zeta_spec (D : Finset (X.ι → Fin r)) (j : Fin r) (l : (X.ι → Fin r) → ℝ) :
    X.E (fun ω => l (X.Y j 0 0 ω) * X.zeta D j (X.Y j 0 0 ω)) = X.E fun ω => l (X.Y j 0 0 ω) * X.Zj D j ω := by
  have e1 : ∀ ω, X.Y j 0 0 ω = fun p => (ω p).1 j := fun ω => by funext p; simp [Y]
  simp only [Zj_eq, zeta, mul_sum, X.E_sum]
  refine sum_congr rfl fun k _ => ?_
  have h := trW_spec (N := X.N) (η := X.η) (a := X.a) (v := X.v) X.sm j (tim k) l (X.fn D k)
  have a1 : ∀ F : X.Ω → ℝ, ∀ G : X.Ω → ℝ, X.E (fun ω => F ω * (X.co k * G ω)) = X.co k * X.E fun ω => F ω * G ω :=
    fun F G => by rw [← X.E_mul]; congr 1; funext ω; ring
  rw [a1, a1]; congr 1
  simp only [e1]; exact h

lemma zeta_norm (D : Finset (X.ι → Fin r)) (j : Fin r) : um (fun x => X.zeta D j x ^ 2) ≤ X.E fun ω => X.Zj D j ω ^ 2 := by
  have h1 := zeta_spec D j (X.zeta D j)
  have h2 := X.word_zero j fun x => X.zeta D j x ^ 2
  rw [U_um] at h2
  have h3 := X.E_cs (fun ω => X.zeta D j (X.Y j 0 0 ω)) (X.Zj D j)
  rw [← h1] at h3
  simp only [← sq] at h3
  rw [h2] at h3
  set a := um fun x => X.zeta D j x ^ 2
  have a0 : 0 ≤ a := um_nonneg fun _ => sq_nonneg _
  have b0 : 0 ≤ X.E fun ω => X.Zj D j ω ^ 2 := X.E_nonneg fun _ _ => sq_nonneg _
  by_contra hc; push Not at hc
  have h4 : √(X.E fun ω => X.Zj D j ω ^ 2) < √a := Real.sqrt_lt_sqrt b0 hc
  have h5 : 0 < √a := lt_of_le_of_lt (Real.sqrt_nonneg _) h4
  nlinarith [Real.mul_self_sqrt a0]

/-- second moment of a score -/
lemma V0_sq (j : Fin r) : X.E (fun ω => X.V0 j ω ^ 2) = 1 := by
  have h1 := X.word_zero j fun x => X.V x ^ 2
  have h2 := imean_sq_sum X.U_isProb (fun p j => X.v p j) fun p => by
    simp only [cmean, ← mul_sum, X.v0 p, mul_zero]
  have h3 : ∑ p, cmean (fun _ : Fin r => 1 / (r : ℝ)) (fun j => X.v p j ^ 2) = 1 := by
    refine Eq.trans (sum_congr rfl fun p _ => ?_) X.sum_var
    unfold cmean; rw [← mul_sum]; ring
  rw [h3] at h2
  exact h1.trans h2

/-- constant of the cross terms -/
noncomputable def c9 (r : ℕ) : ℝ := cC r * (1 + 10 * √cW) ^ 2

/-- **Cross terms** -/
theorem cross (h : ∀ j, X.Test ϑ (D j)) {i m : Fin r} (him : i ≠ m) :
    -((1 / ((r : ℝ) - 1)) ^ 2 * (√(X.E fun ω => X.Zj (D i) i ω ^ 2) * √(X.E fun ω => X.Zj (D m) m ω ^ 2)) +
      √(degOne (X.zeta (D i) i)) * √(degOne (X.zeta (D m) m)) + c9 r * X.τ) ≤ X.E fun ω => X.Zj (D i) i ω * X.Zj (D m) m ω := by
  have hη := X.η_pos; have hτ := X.τ_pos; have hc := cC_pos (r := r)
  have tN : ∀ k ∈ X.ix, |tim k| ≤ X.N := by
    intro k hk
    rcases k with _ | u
    · simp [tim]
    · exact win_N (some_mem_insertNone.1 hk)
  set nm : Fin r → Option ℤ → ℝ := fun j k => √(X.E fun ω => X.fn (D j) k (X.Y j 0 (tim k) ω) ^ 2) with hnm
  have co0 : ∀ k, 0 ≤ X.co k := fun k => by rcases k with _ | u <;> simp [co, hη.le]
  -- replace by the words at time zero
  have d : |X.E (fun ω => X.zeta (D i) i (X.Y i 0 0 ω) * X.zeta (D m) m (X.Y m 0 0 ω)) - X.E fun ω => X.Zj (D i) i ω * X.Zj (D m) m ω| ≤
      c9 r * X.τ := by
    have e1 : X.E (fun ω => X.zeta (D i) i (X.Y i 0 0 ω) * X.zeta (D m) m (X.Y m 0 0 ω)) = ∑ k ∈ X.ix, ∑ k' ∈ X.ix, X.co k * X.co k' *
        X.E fun ω => trW X.N X.η X.v i (tim k) (X.fn (D i) k) (X.Y i 0 0 ω) * trW X.N X.η X.v m (tim k') (X.fn (D m) k') (X.Y m 0 0 ω) := by
      simp only [← X.E_mul, ← X.E_sum]; congr 1; funext ω
      unfold zeta; rw [sum_mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
    have e2 : X.E (fun ω => X.Zj (D i) i ω * X.Zj (D m) m ω) = ∑ k ∈ X.ix, ∑ k' ∈ X.ix, X.co k * X.co k' *
        X.E fun ω => X.fn (D i) k (X.Y i 0 (tim k) ω) * X.fn (D m) k' (X.Y m 0 (tim k') ω) := by
      simp only [← X.E_mul, ← X.E_sum]; congr 1; funext ω
      rw [Zj_eq, Zj_eq, sum_mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring
    rw [e1, e2, ← sum_sub_distrib]
    simp only [← sum_sub_distrib, ← mul_sub]
    have b : ∀ k ∈ X.ix, ∀ k' ∈ X.ix, |X.co k * X.co k' * (X.E (fun ω => trW X.N X.η X.v i (tim k) (X.fn (D i) k) (X.Y i 0 0 ω) *
        trW X.N X.η X.v m (tim k') (X.fn (D m) k') (X.Y m 0 0 ω)) - X.E fun ω => X.fn (D i) k (X.Y i 0 (tim k) ω) *
        X.fn (D m) k' (X.Y m 0 (tim k') ω))| ≤ cC r * X.τ * ((X.co k * (1 + X.η * |(tim k : ℝ)|) * nm i k) *
          (X.co k' * (1 + X.η * |(tim k' : ℝ)|) * nm m k')) := by
      intro k hk k' hk'
      have := cmpB him (tN k hk) (tN k' hk') (X.fn (D i) k) (X.fn (D m) k')
      rw [abs_mul, abs_of_nonneg (mul_nonneg (co0 k) (co0 k'))]
      refine (mul_le_mul_of_nonneg_left this (mul_nonneg (co0 k) (co0 k'))).trans ?_
      have h1 := X.η_le_one
      have h2 : X.η * (|(tim k : ℝ)| + |(tim k' : ℝ)| + 1) ≤ (1 + X.η * |(tim k : ℝ)|) * (1 + X.η * |(tim k' : ℝ)|) := by
        have : 0 ≤ (X.η * |(tim k : ℝ)|) * (X.η * |(tim k' : ℝ)|) := by positivity
        linarith
      have c1 := co0 k; have c2 := co0 k'
      calc _ = cC r * X.τ * (X.co k * X.co k' * nm i k * nm m k') * (X.η * (|(tim k : ℝ)| + |(tim k' : ℝ)| + 1)) := by
            simp only [hnm]; ring
        _ ≤ cC r * X.τ * (X.co k * X.co k' * nm i k * nm m k') * ((1 + X.η * |(tim k : ℝ)|) * (1 + X.η * |(tim k' : ℝ)|)) := by
            gcongr
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k' hk' => b k hk k' hk')).trans ?_)
    simp only [← mul_sum]
    rw [← sum_mul]
    have s : ∀ j, ∑ k ∈ X.ix, X.co k * (1 + X.η * |(tim k : ℝ)|) * nm j k ≤ 1 + 10 * √cW := by
      intro j
      unfold ix; rw [sum_insertNone]
      have a1 : nm j none = 1 := by
        simp only [hnm, fn, tim, Option.elim_none, neg_sq]
        have := V0_sq (X := X) j
        unfold V0 at this; rw [this, Real.sqrt_one]
      rw [a1]
      refine add_le_add (le_of_eq (by simp [co, tim])) ?_
      have a2 : ∀ u ∈ X.win, X.co (some u) * (1 + X.η * |(tim (some u) : ℝ)|) * nm j (some u) ≤ 2 * √cW * (X.η * w (X.η * u)) := by
        intro u hu
        have n1 := (h j).norm j (x := 0) (y := u) (by simp) (win_N hu) (u := u) (by ring)
        have hw := w_pos (X.η * u)
        have q1 := abs_mul_w (X.η * u); rw [abs_mul, abs_of_pos hη] at q1
        have q2 := w_le_one (X.η * u)
        calc _ ≤ X.η * (1 + X.η * |(u : ℝ)|) * (√cW * w (X.η * u) ^ 2) := by
              simp only [co, tim, Option.elim_some, id]
              exact mul_le_mul_of_nonneg_left n1 (by positivity)
          _ = √cW * (X.η * w (X.η * u)) * (w (X.η * u) + X.η * |(u : ℝ)| * w (X.η * u)) := by ring
          _ ≤ √cW * (X.η * w (X.η * u)) * (1 + 1) := by gcongr
          _ = _ := by ring
      refine (sum_le_sum a2).trans ?_
      rw [← mul_sum]
      calc _ ≤ 2 * √cW * 5 := by have := sum_w hη X.η_le_one X.win; gcongr
        _ = _ := by ring
    have n0 : ∀ j, 0 ≤ ∑ k ∈ X.ix, X.co k * (1 + X.η * |(tim k : ℝ)|) * nm j k := fun j =>
      sum_nonneg fun k _ => mul_nonneg (mul_nonneg (co0 k) (by positivity)) (Real.sqrt_nonneg _)
    calc _ ≤ cC r * X.τ * ((1 + 10 * √cW) * (1 + 10 * √cW)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s m) (n0 m) (by positivity)) (by positivity)
      _ = _ := by unfold c9; ring
  have t1 := two_words X.r2 (X.zeta (D i) i) (X.zeta (D m) m)
  rw [← joint him] at t1
  have t2 := (abs_le.1 t1).1; have t3 := (abs_le.1 d).2
  have t4 : √(um fun x => X.zeta (D i) i x ^ 2) * √(um fun x => X.zeta (D m) m x ^ 2) ≤
      √(X.E fun ω => X.Zj (D i) i ω ^ 2) * √(X.E fun ω => X.Zj (D m) m ω ^ 2) :=
    mul_le_mul (Real.sqrt_le_sqrt (zeta_norm _ _)) (Real.sqrt_le_sqrt (zeta_norm _ _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have t5 := mul_le_mul_of_nonneg_left t4 (sq_nonneg (1 / ((r : ℝ) - 1)))
  linarith

end World

/-- sums of a matrix with small negative entries -/
lemma block_sum {κ : Type*} [DecidableEq κ] (T : Finset κ) {M : κ → κ → ℝ} {A z : κ → ℝ} (h1 : ∀ i ∈ T, M i i = z i)
    (h2 : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → -((A i + A j) / 2) ≤ M i j) :
    ∑ i ∈ T, z i - ((T.card : ℝ) - 1) * ∑ i ∈ T, A i ≤ ∑ i ∈ T, ∑ j ∈ T, M i j := by
  have h3 : ∀ i ∈ T, z i - (((T.card : ℝ) - 1) * A i / 2 + (∑ j ∈ T, A j - A i) / 2) ≤ ∑ j ∈ T, M i j := by
    intro i hi
    rw [← add_sum_erase T (M i) hi, h1 i hi]
    have h4 : ∑ j ∈ T.erase i, -((A i + A j) / 2) ≤ ∑ j ∈ T.erase i, M i j :=
      sum_le_sum fun j hj => h2 i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
    have h5 : ∑ j ∈ T.erase i, -((A i + A j) / 2) = -(((T.card : ℝ) - 1) * A i / 2 + (∑ j ∈ T, A j - A i) / 2) := by
      rw [sum_neg_distrib, ← sum_div, sum_add_distrib, sum_const, card_erase_of_mem hi, nsmul_eq_mul,
        Nat.cast_sub (card_pos.2 ⟨i, hi⟩), ← add_sum_erase T A hi]
      push_cast; ring
    linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum h3)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring

namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ} {D : Fin r → Finset (X.ι → Fin r)}

/-- **Inequality (C)** -/
theorem ineqC (h : ∀ j, X.Test ϑ (D j)) (hf : X.Forbidden D) :
    1 / 2 * ∑ j, X.E (fun ω => X.Zj (D j) j ω ^ 2) ≤ r ^ 2 * ∑ j, degOne (X.zeta (D j) j) +
      4 * r ^ 2 * ϑ * (-∑ j, X.E (X.t (D j) j)) + (r ^ 3 * c9 r + r * c6 r) * X.τ := by
  have hr := X.r3; have hτ := X.τ_pos
  set z : Fin r → ℝ := fun j => X.E fun ω => X.Zj (D j) j ω ^ 2 with hz
  set p : Fin r → ℝ := fun j => degOne (X.zeta (D j) j) with hp
  set b : ℝ := r - 1 with hb
  have hb2 : 2 ≤ b := by linarith
  have z0 : ∀ j, 0 ≤ z j := fun j => X.E_nonneg fun _ _ => sq_nonneg _
  have p0 : ∀ j, 0 ≤ p j := fun j => degOne_nonneg _
  have c90 : 0 ≤ c9 r := by have := cC_pos (r := r); unfold c9; positivity
  set P := ∑ j, p j with hP
  set S := -∑ j, X.E (X.t (D j) j) with hS
  set A : Fin r → ℝ := fun j => (1 / b) ^ 2 * z j + p j + c9 r * X.τ with hA
  have one : ∀ s : Fin r, (1 - (b - 1) * (1 / b) ^ 2) * ∑ j ∈ univ.erase s, z j - b * P - b * (r * (c9 r * X.τ)) ≤
      z s + 4 * r * ϑ * S + c6 r * X.τ := by
    intro s
    have e := endpoint h hf (s + 1)
    rw [add_sub_cancel_right] at e
    have e1 : ∀ ω, ∑ j ∈ univ.erase s, X.t (D j) j ω + X.V0 s ω = ∑ j ∈ univ.erase s, X.Zj (D j) j ω := by
      intro ω
      have := sum_V0 (X := X) ω
      rw [← add_sum_erase univ (fun j => X.V0 j ω) (mem_univ s)] at this
      unfold Zj; rw [sum_sub_distrib]; linarith
    have e2 : X.E (fun ω => (∑ j ∈ univ.erase s, X.t (D j) j ω + X.V0 s ω) ^ 2) =
        ∑ i ∈ univ.erase s, ∑ j ∈ univ.erase s, X.E fun ω => X.Zj (D i) i ω * X.Zj (D j) j ω := by
      simp only [e1, ← X.E_sum]; congr 1; funext ω; rw [sq, sum_mul_sum]
    rw [e2] at e
    have k := block_sum (univ.erase s) (M := fun i j => X.E fun ω => X.Zj (D i) i ω * X.Zj (D j) j ω) (A := A) (z := z)
      (fun i _ => by simp only [hz, sq]) fun i _ j _ hij => by
        have c := cross h hij
        refine le_trans ?_ c
        have a1 : √(z i) * √(z j) ≤ (z i + z j) / 2 := by
          nlinarith [sq_nonneg (√(z i) - √(z j)), Real.sq_sqrt (z0 i), Real.sq_sqrt (z0 j)]
        have a2 : √(p i) * √(p j) ≤ (p i + p j) / 2 := by
          nlinarith [sq_nonneg (√(p i) - √(p j)), Real.sq_sqrt (p0 i), Real.sq_sqrt (p0 j)]
        have a3 := mul_le_mul_of_nonneg_left a1 (sq_nonneg (1 / b))
        simp only [hA]; linarith
    have cd : ((univ.erase s).card : ℝ) - 1 = b - 1 := by
      rw [card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin, Nat.cast_sub (by have := X.hr; omega)]; push_cast; rw [hb]
    rw [cd] at k
    have a4 : ∑ i ∈ univ.erase s, A i ≤ (1 / b) ^ 2 * ∑ j ∈ univ.erase s, z j + P + r * (c9 r * X.τ) := by
      simp only [hA]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have : ∑ j ∈ univ.erase s, p j ≤ P := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => p0 j
      have c1 : ((univ.erase s).card : ℝ) ≤ r := by linarith
      gcongr
    have a5 := mul_le_mul_of_nonneg_left a4 (by linarith : 0 ≤ b - 1)
    have a6 : 0 ≤ P := sum_nonneg fun j _ => p0 j
    have a7 : 0 ≤ r * (c9 r * X.τ) := by positivity
    have e3 : X.E (fun ω => (X.t (D s) s ω - X.V0 s ω) ^ 2) = z s := rfl
    rw [e3] at e
    linarith
  have tot := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin r))) => one s
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at tot
  have dbl : ∑ s, ∑ j ∈ univ.erase s, z j = b * ∑ j, z j := by
    have : ∀ s, ∑ j ∈ univ.erase s, z j = ∑ j, z j - z s := fun s => by
      rw [← add_sum_erase univ z (mem_univ s)]; ring
    rw [sum_congr rfl fun s _ => this s, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [dbl] at tot
  have zz : 0 ≤ ∑ j, z j := sum_nonneg fun j _ => z0 j
  have PP : 0 ≤ P := sum_nonneg fun j _ => p0 j
  have cf : 1 / 2 ≤ (1 - (b - 1) * (1 / b) ^ 2) * b - 1 := by
    have : (1 - (b - 1) * (1 / b) ^ 2) * b - 1 = (b - 1) ^ 2 / b := by field_simp; ring
    rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have t1 := mul_le_mul_of_nonneg_right cf zz
  have t2 : (r : ℝ) * (b * P) ≤ r ^ 2 * P := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) PP
  have t3 : (r : ℝ) * (b * (r * (c9 r * X.τ))) ≤ r ^ 3 * (c9 r * X.τ) := by
    have : 0 ≤ (r : ℝ) ^ 2 * (c9 r * X.τ) := by positivity
    calc _ = b * ((r : ℝ) ^ 2 * (c9 r * X.τ)) := by ring
      _ ≤ r * ((r : ℝ) ^ 2 * (c9 r * X.τ)) := by gcongr; linarith
      _ = _ := by ring
  linarith

end World
end Packets
