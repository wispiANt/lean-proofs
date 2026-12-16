module

public import Gram.B

@[expose] public section

open Finset Real Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
open Transfer Transfer.Unsigned Strings.Unsigned

variable {n m h : ℕ}

def width (m n : ℕ) := ⌈(m:ℝ)/√n⌉₊ + 1024
def error (m n : ℕ) := (√n)⁻¹ + (m:ℝ)/n

lemma width_ok (hn : m ≤ n) (hp : 0 < √n) :
    √n - √(n-m : ℕ) ≤ (width m n : ℝ) := by
  have e : √n - √(n-m : ℕ) ≤ (m:ℝ)/√n := by
    rw [le_div_iff₀ hp]
    have he := sqrt_le_sqrt (show (↑(n-m : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n m)
    have he' := mul_le_mul_of_nonneg_left he (sqrt_nonneg (↑(n-m : ℕ)))
    rw [mul_self_sqrt (by positivity), Nat.cast_sub hn] at he'
    rw [Nat.cast_sub hn]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  unfold width
  push_cast
  linarith [Nat.le_ceil ((m:ℝ)/√n)]

lemma middle_rows (hm : 2*m ≤ n) (hs : 64*exp 52 ≤ √n)
    (i : Fin (m+1)) :
    let h := width m n
    (∑ j, (U n m h ^ m) i j) / gain n m h m ≤
      exp (52*(64/√n)*h) + 64*exp 52/√n := by
  intro h
  have hh : 1024 ≤ h := by unfold h width; omega
  have hl : 64 ≤ √n := by linarith [add_one_le_exp 52]
  have hp : 0 < √n := by linarith
  have hn : m ≤ n := by omega
  let z := 64/√n
  have hz : 0 < z := by unfold z; positivity
  have hu : z ≤ 1 := (div_le_one hp).mpr hl
  have he : 32/√(n-m+1 : ℕ) ≤ z := by
    unfold z
    rw [div_le_div_iff₀ (by positivity) hp]
    have e : (n:ℝ) ≤ 4*↑(n-m+1 : ℕ) := by exact_mod_cast (show n ≤ 4*(n-m+1) by omega)
    nlinarith only [e,hp,sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      sq_sqrt (Nat.cast_nonneg (α := ℝ) (n-m+1)), sqrt_nonneg (↑(n-m+1 : ℕ))]
  have env (j : Fin (m+1)) :
      gain n m h j.val / (gain n m h i.val * gain n m h m) ≤
        1 * z^(m+i.val-j.val) + z^h := by
    obtain ⟨p,hp',_,h1⟩ := both_ends hn h i j
    have e := (h1.trans (pow_le_pow_left₀ (by positivity) he p)).trans
      (pow_le_pow_of_le_one hz.le hu hp')
    rw [one_mul]
    cases min_choice h (m+i.val-j.val) with
    | inl eq => rw [eq] at e; exact e.trans (le_add_of_nonneg_left (by positivity))
    | inr eq => rw [eq] at e; exact e.trans (le_add_of_nonneg_right (by positivity))
  have hc := cost_aux hn hh (width_ok hn hp)
  have r := two_scales (rates hn hh) (fun _ hk => gain_pos (hk.trans hn))
    hz hu zero_le_one (pow_nonneg hz.le h) i env
  rw [one_mul] at r
  refine r.trans (add_le_add (exp_le_exp.mpr ?_) ?_)
  · change 2*z*_ ≤ 52*z*h
    linarith [mul_le_mul_of_nonneg_left hc hz.le]
  · refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (show 2*(∑ k ∈ range m, cost (stay (d n m h)) (down (d n m h)) k) ≤
        h*52 by linarith)) (pow_nonneg hz.le h)).trans ?_
    rw [exp_nat_mul, ← mul_pow]
    have hz' : z*exp 52 = 64*exp 52/√n := by unfold z; ring
    rw [hz']
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity)
      ((div_le_one hp).mpr hs) (show 1 ≤ h by omega)

lemma middle_norm (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : 64*exp 52 ≤ √n) :
    let h := width m n
    ‖iid (A n m h) m‖ ≤ (exp (52*(64/√n)*h) + 64*exp 52/√n) * gain n m h m := by
  intro h
  have hh : 1024 ≤ h := by unfold h width; omega
  have hn' : m ≤ n := by omega
  have hp : 0 < gain n m h m := gain_pos hn'
  have he (i j : Fin (m+1)) : 0 ≤ U n m h i j :=
    div_nonneg (mul_nonneg ((rates hn' hh).entry zero_le_one i j)
      (gain_pos (by omega)).le) (gain_pos (by omega)).le
  apply level_norm (A n m h) (idx m ∘ Strings.depth) _ he (step_bound hn' (by omega)) m
    (by positivity)
  intro i
  exact (div_le_iff₀ hp).mp (middle_rows hn hs i)


lemma unnormalize {a b c u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 1)
    (hu : u ≤ 1) (he : u ≤ c * (exp a + b)) :
    1-c ≤ 1-u+a+b := by
  have ha' : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e : u - b ≤ c*exp a := by nlinarith
  have e' := mul_le_mul_of_nonneg_right e (exp_pos (-a)).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at e'
  nlinarith [add_one_le_exp (-a), mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr ha'), mul_le_of_le_one_right hb ha']

def midConstant := 4000000 + 64*exp 52

theorem gap (hm : 2 ≤ m) (hn : 2*m ≤ n) (hs : 64*exp 52 ≤ √n) :
    1 - Gram.q m n * C m n ≤ midConstant * error m n := by
  have hn' : m ≤ n := by omega
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < √n := by positivity
  let h := width m n
  let u := ((n-m+1 : ℕ) : ℝ)/((n:ℝ)+1)
  have hu : u = 1 - (m : ℝ)/(n+1) := by
    unfold u
    rw [Nat.cast_add, Nat.cast_sub hn', Nat.cast_one]
    field_simp; ring
  have hu' : u ≤ 1 := by rw [hu]; exact sub_le_self _ (by positivity)
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hu3 : u^3 ≤ 1 := pow_le_one₀ hu0 hu'
  have eb : 1-u^3 ≤ 3*((m:ℝ)/n) := by
    have e := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m) hp
      (show (n:ℝ) ≤ n+1 by linarith)
    nlinarith [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ u+2 by linarith)]
  have hc := range_C hm hn'
  have e := (lower hm hn' h).trans ((family_le hm hn' _ psd).trans
    (mul_le_mul_of_nonneg_left (middle_norm hm hn hs)
      (mul_nonneg (q_range hm hn').1.le (zero_le_one.trans hc.1))))
  rw [mul_comm (gain n m h m), ← mul_assoc] at e
  have e' := le_of_mul_le_mul_right e (gain_pos hn')
  have key := unnormalize (by positivity) (by positivity) hc.2 hu3 e'
  have ew : (h:ℝ) ≤ m/√n + 1025 := by
    unfold h width
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/√n)]
  have hw := mul_le_mul_of_nonneg_left ew (by positivity : 0 ≤ 52*(64/√n))
  have eq : 52*(64/√n)*((m:ℝ)/√n+1025) =
      3328*((m:ℝ)/n) + 3411200*(√n)⁻¹ := by
    field_simp
    nlinarith [sq_sqrt hp.le]
  rw [eq] at hw
  refine key.trans ?_
  change 1 - u^3 + _ + _ ≤ _
  unfold midConstant error
  rw [div_eq_mul_inv (64*exp 52)]
  linarith [show (0:ℝ) ≤ m/n by positivity, inv_pos.mpr hr,
    show 0 ≤ exp 52 * ((m:ℝ)/n) by positivity]

end Gram
