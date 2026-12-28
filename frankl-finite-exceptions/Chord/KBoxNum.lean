module

public import Chord.ECBoxSound

@[expose] public section

/-! Fixed-point operations with units 2^-20, rounded in a given direction. Natural numbers for
quantities that are not negative, integers in constructor form for the others. -/

namespace Chord.AnalyticKernel.MeanBox

noncomputable def seqI (z : Int) (k : Int → Bool) : Bool :=
  Int.rec (fun n => seq n fun n => k (Int.ofNat n)) (fun n => seq n fun n => k (Int.negSucc n)) z

theorem seq_elim {n : ℕ} {k : ℕ → Bool} (h : seq n k = true) : ∃ x, x = n ∧ k x = true := ⟨n,rfl,seq_eq n k ▸ h⟩
theorem seqI_elim {z : ℤ} {k : ℤ → Bool} (h : seqI z k = true) : ∃ x, x = z ∧ k x = true := by
  refine ⟨z,rfl,?_⟩
  cases z with
  | ofNat n => exact (seq_eq n fun n => k (Int.ofNat n)).symm.trans h
  | negSucc n => exact (seq_eq n fun n => k (Int.negSucc n)).symm.trans h

def ml (x y : Nat) : Nat := Nat.div (Nat.mul x y) 1048576
def mh (x y : Nat) : Nat := Nat.succ (Nat.div (Nat.mul x y) 1048576)
/-- products with a, which has units 2^-10 -/
def al (a y : Nat) : Nat := Nat.div (Nat.mul a y) 1024
def ah (a y : Nat) : Nat := Nat.succ (Nat.div (Nat.mul a y) 1024)
noncomputable def il (x₀ x₁ : Nat) (y : Int) : Int :=
  Int.rec (fun n => Int.ofNat (ml x₀ n)) (fun n => Int.negSucc (ml x₁ (Nat.succ n))) y
noncomputable def ih (x₀ x₁ : Nat) (y : Int) : Int :=
  Int.rec (fun n => Int.ofNat (mh x₁ n)) (fun n => Int.neg (Int.ofNat (ml x₀ (Nat.succ n)))) y
noncomputable def isNN (z : Int) : Bool := Int.rec (fun _ => true) (fun _ => false) z

/-- p+qm and p-qm -/
def upl (p q m₀ : Nat) : Nat := Nat.add p (Nat.div (Nat.mul q m₀) 16384)
def uph (p q m₁ : Nat) : Nat := Nat.add (Nat.add p (Nat.div (Nat.mul q m₁) 16384)) 3
def dnl (p q m₁ : Nat) : Nat := Nat.sub p (Nat.add (Nat.div (Nat.mul q m₁) 16384) 2)
def dnh (p q m₀ : Nat) : Nat := Nat.add (Nat.sub p (Nat.div (Nat.mul q m₀) 16384)) 2

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num
private theorem q (n d : ℕ) : ((Nat.div n d : ℕ) : ℝ) = ((n/d : ℕ) : ℝ) := congrArg _ (nat_div_eq n d)

variable {x y x₀ x₁ a : ℕ} {X Y A m : ℝ}

theorem ml_le (hX : 0 ≤ X) (hx : (x : ℝ) ≤ 1048576*X) (hy : (y : ℝ) ≤ 1048576*Y) :
    ((ml x y : ℕ) : ℝ) ≤ 1048576*(X*Y) := by
  have h := fl (x*y) 1048576
  have h' := mul_le_mul hx hy (c y) (mul_nonneg hH.le hX)
  unfold ml; rw [nat_div_eq,nat_mul_eq]; push_cast at h ⊢; linarith

theorem le_mh (hY : 0 ≤ Y) (hx : 1048576*X ≤ x) (hy : 1048576*Y ≤ y) : 1048576*(X*Y) ≤ ((mh x y : ℕ) : ℝ) := by
  have h := cl (x*y) (d := 1048576) (by norm_num)
  have h' := mul_le_mul hx hy (mul_nonneg hH.le hY) (c x)
  unfold mh; rw [nat_div_eq,nat_mul_eq]; push_cast at h ⊢; linarith

theorem al_le (hA : 0 ≤ A) (hx : (a : ℝ)/1024 ≤ A) (hy : (y : ℝ) ≤ 1048576*Y) :
    ((al a y : ℕ) : ℝ) ≤ 1048576*(A*Y) := by
  have h := fl (a*y) 1024
  have h' := mul_le_mul hx hy (c y) hA
  unfold al; rw [nat_div_eq,nat_mul_eq]; push_cast at h ⊢; linarith

theorem le_ah (hY : 0 ≤ Y) (hx : A ≤ (a : ℝ)/1024) (hy : 1048576*Y ≤ y) :
    1048576*(A*Y) ≤ ((ah a y : ℕ) : ℝ) := by
  have h := cl (a*y) (d := 1024) (by norm_num)
  have h' := mul_le_mul hx hy (mul_nonneg hH.le hY) (by positivity)
  unfold ah; rw [nat_div_eq,nat_mul_eq]; push_cast at h ⊢; linarith

theorem il_le {z : ℤ} (hX : 0 ≤ X) (h₀ : (x₀ : ℝ) ≤ 1048576*X) (h₁ : 1048576*X ≤ x₁) (hz : (z : ℝ) ≤ 1048576*Y) :
    ((il x₀ x₁ z : ℤ) : ℝ) ≤ 1048576*(X*Y) := by
  cases z with
  | ofNat n =>
    change ((ml x₀ n : ℕ) : ℤ) ≤ (_ : ℝ)
    rw [Int.cast_natCast]
    have hn : (n : ℝ) ≤ 1048576*Y := by simpa using hz
    exact ml_le hX h₀ hn
  | negSucc n =>
    change ((Int.negSucc (ml x₁ (n+1)) : ℤ) : ℝ) ≤ _
    rw [Int.cast_negSucc] at hz ⊢
    rcases le_total 0 Y with hY | hY
    · refine le_trans ?_ (mul_nonneg hH.le (mul_nonneg hX hY)); have := c (ml x₁ (n+1)+1); linarith
    have h := le_mh (y := n+1) (neg_nonneg.mpr hY) h₁ (by push_cast at hz ⊢; linarith)
    unfold mh at h; unfold ml; push_cast at h ⊢; linarith

theorem le_ih {z : ℤ} (hX : 0 ≤ X) (h₀ : (x₀ : ℝ) ≤ 1048576*X) (h₁ : 1048576*X ≤ x₁) (hz : 1048576*Y ≤ (z : ℝ)) :
    1048576*(X*Y) ≤ ((ih x₀ x₁ z : ℤ) : ℝ) := by
  cases z with
  | ofNat n =>
    change (_ : ℝ) ≤ (((mh x₁ n : ℕ) : ℤ) : ℝ)
    rw [Int.cast_natCast]
    have hn : 1048576*Y ≤ (n : ℝ) := by simpa using hz
    rcases le_total 0 Y with hY | hY
    · exact le_mh hY h₁ hn
    · exact (mul_nonpos_of_nonneg_of_nonpos hH.le (mul_nonpos_of_nonneg_of_nonpos hX hY)).trans (c _)
  | negSucc n =>
    change _ ≤ ((-((ml x₀ (n+1) : ℕ) : ℤ) : ℤ) : ℝ)
    rw [Int.cast_negSucc] at hz
    have h := ml_le (Y := -Y) (y := n+1) hX h₀ (by push_cast at hz ⊢; linarith)
    rw [Int.cast_neg,Int.cast_natCast]; linarith

theorem isNN_nonneg {z : ℤ} (h : isNN z = true) : (0 : ℝ) ≤ z := by
  cases z with
  | ofNat n => simp
  | negSucc n => exact absurd h (by simp [isNN])

theorem cast_add' (x y : ℤ) : ((Int.add x y : ℤ) : ℝ) = x+y := Int.cast_add x y
theorem cast_sub' (x y : ℤ) : ((Int.sub x y : ℤ) : ℝ) = x-y := Int.cast_sub x y
theorem cast_ofNat' (n : ℕ) : ((Int.ofNat n : ℤ) : ℝ) = n := Int.cast_natCast n
theorem cast_nadd (x y : ℕ) : ((Nat.add x y : ℕ) : ℝ) = x+y := Nat.cast_add x y
theorem cast_nmul (x y : ℕ) : ((Nat.mul x y : ℕ) : ℝ) = x*y := Nat.cast_mul x y
theorem cast_nsucc (x : ℕ) : ((Nat.succ x : ℕ) : ℝ) = x+1 := Nat.cast_succ x
theorem nsub_le {x y : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : (x : ℝ)-y ≤ z) : ((Nat.sub x y : ℕ) : ℝ) ≤ z := by
  rcases le_total y x with h' | h'
  · rw [nat_sub_eq,Nat.cast_sub h']; exact h
  · rw [nat_sub_eq,Nat.sub_eq_zero_of_le h']; simpa using hz
theorem le_nsub (x y : ℕ) : (x : ℝ)-y ≤ ((Nat.sub x y : ℕ) : ℝ) := by
  rw [nat_sub_eq]; have : (x : ℝ) ≤ (x-y : ℕ)+y := by exact_mod_cast Nat.sub_le_iff_le_add.mp le_rfl
  linarith

/-- `x` is p+qm up to rounding. -/
def IsUp (p q : ℕ) (X m : ℝ) : Prop := p+q*m ≤ 1048576*X ∧ 1048576*X ≤ p+q*m+2
def IsDn (p q : ℕ) (X m : ℝ) : Prop := p-q*m-1 ≤ 1048576*X ∧ 1048576*X ≤ p-q*m+2

theorem IsUp.lo {p q m₀ : ℕ} (h : IsUp p q X m) (hm : (m₀ : ℝ)/16384 ≤ m) : ((upl p q m₀ : ℕ) : ℝ) ≤ 1048576*X := by
  have h₁ := fl (q*m₀) 16384; have h₂ := mul_le_mul_of_nonneg_left hm (c q)
  unfold upl; rw [cast_nadd,nat_div_eq,nat_mul_eq]; push_cast at h₁ ⊢; linarith [h.1]
theorem IsUp.hi {p q m₁ : ℕ} (h : IsUp p q X m) (hm : m ≤ (m₁ : ℝ)/16384) : 1048576*X ≤ ((uph p q m₁ : ℕ) : ℝ) := by
  have h₁ := cl (q*m₁) (d := 16384) (by norm_num); have h₂ := mul_le_mul_of_nonneg_left hm (c q)
  unfold uph; rw [cast_nadd,cast_nadd,nat_div_eq,nat_mul_eq]; push_cast at h₁ ⊢; linarith [h.2]
theorem IsDn.lo {p q m₁ : ℕ} (h : IsDn p q X m) (hX : 0 ≤ X) (hm : m ≤ (m₁ : ℝ)/16384) : ((dnl p q m₁ : ℕ) : ℝ) ≤ 1048576*X := by
  have h₁ := cl (q*m₁) (d := 16384) (by norm_num); have h₂ := mul_le_mul_of_nonneg_left hm (c q)
  refine nsub_le (mul_nonneg hH.le hX) ?_
  rw [cast_nadd,nat_div_eq,nat_mul_eq]; push_cast at h₁ ⊢; linarith [h.1]
theorem IsDn.hi {p q m₀ : ℕ} (h : IsDn p q X m) (hm : (m₀ : ℝ)/16384 ≤ m) : 1048576*X ≤ ((dnh p q m₀ : ℕ) : ℝ) := by
  have h₁ := fl (q*m₀) 16384; have h₂ := mul_le_mul_of_nonneg_left hm (c q)
  have h₃ := le_nsub p (Nat.div (Nat.mul q m₀) 16384)
  unfold dnh; rw [cast_nadd]; rw [nat_div_eq,nat_mul_eq] at h₃ ⊢; push_cast at h₁ h₃ ⊢; linarith [h.2]

end Chord.AnalyticKernel.MeanBox
