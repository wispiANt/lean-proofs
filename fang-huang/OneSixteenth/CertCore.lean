module
public import OneEighth.Compare

@[expose] public section


/-! Fast integer columns of Krawtchouk values, for certificates evaluated by the kernel. -/
namespace FangHuang
open Finset Polynomial

/-- Three term recurrence along the level index. -/
theorem kr_rec (j e m : ℕ) : ((e:ℤ)+1) * kr (j+2) e m =
    ((j+e+2 : ℕ) - 2*m) * kr (j+1) (e+1) m - (j+1) * kr j (e+2) m := by
  have h : ((e:ℤ[X])+1) * krPoly (j+2) e = ((j+e+2 : ℕ) : ℤ[X]) * krPoly (j+1) (e+1)
      - 2 * (X * derivative (krPoly (j+1) (e+1))) - ((j:ℤ[X])+1) * krPoly j (e+2) := by
    unfold krPoly
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_add, derivative_one,
      derivative_X, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast; ring
  have hc := congrArg (fun p => p.coeff m) h
  have c1 (k : ℕ) (p : ℤ[X]) : ((k:ℤ[X]) * p).coeff m = k * p.coeff m := by
    rw [← map_natCast (C : ℤ →+* ℤ[X]), coeff_C_mul]
  have c2 (k : ℕ) (p : ℤ[X]) : (((k:ℤ[X])+1) * p).coeff m = (k+1) * p.coeff m := by
    rw [add_mul, one_mul, coeff_add, c1]; ring
  have c3 (p : ℤ[X]) : ((2:ℤ[X]) * p).coeff m = 2 * p.coeff m := by
    have := c1 2 p; exact_mod_cast this
  have c4 (p : ℤ[X]) : (X * derivative p).coeff m = m * p.coeff m := by
    cases m with
    | zero => simp
    | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  simp only [coeff_sub, c1, c2, c3, c4] at hc
  unfold kr
  rw [hc]; ring

/-- Binomial coefficient and the partial row sum before it. -/
def binGo (N : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m+1 => let p := binGo N m; (p.1 * (N-m) / (m+1), p.2 + p.1)

theorem binGo_eq (N m : ℕ) : binGo N m = (N.choose m, ∑ i ∈ range m, N.choose i) := by
  induction m with
  | zero => simp [binGo]
  | succ m ih =>
    simp only [binGo, ih, sum_range_succ, Prod.mk.injEq, and_true]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos m)]

/-- `colGo c f j a b` lists the values from level `j` on; `c = N - 2m`, `f` is the level count left. -/
def colGo (c : ℤ) : ℕ → ℤ → ℤ → ℤ → List ℤ
  | 0, _, a, _ => [a]
  | f+1, j, a, b => a :: colGo c f (j+1) b ((c*b - (j+1)*a)/f)

/-- Values `kr j (N-j) m` for `j = 0,…,N`. -/
def col (N m : ℕ) : List ℤ :=
  let C : ℤ := (binGo N m).1
  colGo ((N:ℤ) - 2*m) N 0 C (((N:ℤ) - 2*m)*C/N)

theorem colGo_get (N m : ℕ) (f j : ℕ) (h : j + f = N) (a b : ℤ) (ha : a = kr j f m)
    (hb : 0 < f → b = kr (j+1) (f-1) m) (i : ℕ) (hi : i ≤ f) :
    (colGo ((N:ℤ) - 2*m) f j a b).getD i 0 = kr (j+i) (f-i) m := by
  induction f generalizing j a b i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [colGo, ha]
  | succ f ih =>
    rcases i with _ | i
    · simp [colGo, ha]
    rw [colGo, List.getD_cons_succ]
    have hb' := hb (Nat.succ_pos f)
    rw [Nat.add_sub_cancel] at hb'
    have := ih (j+1) (by omega) b ((((N:ℤ) - 2*m)*b - (j+1)*a)/f) hb' (by
      intro hf
      obtain ⟨e, rfl⟩ : ∃ e, f = e+1 := ⟨f-1, by omega⟩
      have r := kr_rec j e m
      have hN : ((j+e+2 : ℕ) : ℤ) = N := by omega
      rw [hN] at r
      rw [ha, hb', Nat.add_sub_cancel]
      have : ((e+1 : ℕ) : ℤ) ≠ 0 := by positivity
      refine Int.ediv_eq_of_eq_mul_right this ?_
      push_cast at r ⊢; linarith) i (by omega)
    push_cast at this ⊢
    rw [this]
    congr 1 <;> omega

theorem col_get (N m j : ℕ) (hj : j ≤ N) : (col N m).getD j 0 = kr j (N-j) m := by
  have := colGo_get N m N 0 (by omega) ((binGo N m).1 : ℤ) (((N:ℤ) - 2*m)*((binGo N m).1:ℤ)/N)
    (by rw [binGo_eq, kr_zero_left]) (by
      intro hN
      obtain ⟨e, rfl⟩ : ∃ e, N = e+1 := ⟨N-1, by omega⟩
      rw [binGo_eq, Nat.add_sub_cancel]
      have h := kr_one e m
      refine Int.ediv_eq_of_eq_mul_right (by positivity) ?_
      push_cast; linarith) j hj
  simpa [col] using this

theorem colGo_length (c : ℤ) (f : ℕ) (j a b : ℤ) : (colGo c f j a b).length = f+1 := by
  induction f generalizing j a b with
  | zero => rfl
  | succ f ih => simp [colGo, ih]
theorem col_length (N m : ℕ) : (col N m).length = N+1 := colGo_length ..

/-! ### Linear combinations of columns -/

/-- `acc + c * l`, entrywise. -/
def axpy (c : ℤ) : List ℤ → List ℤ → List ℤ
  | a :: l, b :: r => (b + c * a) :: axpy c l r
  | _, r => r

theorem axpy_get (c : ℤ) (l r : List ℤ) (h : l.length = r.length) (i : ℕ) :
    (axpy c l r).getD i 0 = r.getD i 0 + c * l.getD i 0 := by
  induction l generalizing r i with
  | nil => cases r <;> simp_all [axpy]
  | cons a l ih =>
    rcases r with _ | ⟨b, r⟩
    · simp at h
    cases i with
    | zero => simp [axpy]
    | succ i => simpa [axpy] using ih r (by simpa using h) i

theorem axpy_length (c : ℤ) (l r : List ℤ) (h : l.length = r.length) :
    (axpy c l r).length = r.length := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rcases r with _ | ⟨b, r⟩
    · simp at h
    · simp [axpy, ih r (by simpa using h)]

/-- A combination of columns. -/
def comb (N : ℕ) : List (ℕ × ℕ) → List ℤ
  | [] => List.replicate (N+1) 0
  | p :: P => axpy p.2 (col N p.1) (comb N P)

theorem comb_length (N : ℕ) (P) : (comb N P).length = N+1 := by
  induction P with
  | nil => simp [comb]
  | cons p P ih => rw [comb, axpy_length _ _ _ (by rw [ih, col_length]), ih]

theorem comb_get (N : ℕ) (P : List (ℕ × ℕ)) (j : ℕ) (hj : j ≤ N) :
    (comb N P).getD j 0 = (P.map fun p => (p.2 : ℤ) * kr j (N-j) p.1).sum := by
  induction P with
  | nil => simp [comb]
  | cons p P ih =>
    rw [comb, axpy_get _ _ _ (by rw [comb_length, col_length]), ih, col_get _ _ _ hj]
    simp; ring

/-- Combinations of nonnegative rows are nonnegative. -/
theorem comb_nonneg (N : ℕ) (P : List (ℕ × ℕ)) (w : ℕ → ℝ)
    (h : ∀ m, 0 ≤ ∑ j ∈ range (N+1), (kr j (N-j) m : ℝ) * w j) :
    0 ≤ ∑ j ∈ range (N+1), (((comb N P).getD j 0 : ℤ) : ℝ) * w j := by
  induction P with
  | nil => refine sum_nonneg fun j _ => ?_; simp [comb]
  | cons p P ih =>
    have e : ∑ j ∈ range (N+1), (((comb N (p :: P)).getD j 0 : ℤ) : ℝ) * w j =
        ∑ j ∈ range (N+1), (((comb N P).getD j 0 : ℤ) : ℝ) * w j +
          p.2 * ∑ j ∈ range (N+1), (kr j (N-j) p.1 : ℝ) * w j := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [comb_get _ _ _ this, comb_get _ _ _ this]
      simp; ring
    rw [e]
    exact add_nonneg ih (mul_nonneg (Nat.cast_nonneg _) (h _))

end FangHuang
