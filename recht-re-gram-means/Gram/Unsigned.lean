module

public import Gram.Factorial

@[expose] public section

open Finset Real
noncomputable section
namespace Gram.Transfer.Unsigned

def d (n m h k : ℕ) : ℝ :=
  if k < m then edge n m h k / √(n-k : ℕ) else 0

def prev (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => f k

def stay (f : ℕ → ℝ) (k : ℕ) := 2*(f k + prev f k)
def down (f : ℕ → ℝ) (k : ℕ) := 4*(prev f k)^2

variable {n m h k : ℕ}

lemma interval (hn : m ≤ n) (hh : 1024 ≤ h) (k : ℕ) :
    0 ≤ d n m h k ∧ d n m h k ≤ 1/32 := by
  unfold d
  split
  next hk =>
    have hp : 0 < √(n-k : ℕ) := by
      have : 0 < n-k := by omega
      positivity
    refine ⟨div_nonneg (edge_pos (by omega)).le hp.le, ?_⟩
    rw [div_le_iff₀ hp]
    unfold edge
    split
    · linarith
    next e =>
      have he : (32:ℝ) ≤ √(n-k : ℕ) := by
        have : (1024 : ℝ) ≤ (↑(n-k : ℕ) : ℝ) := by
          exact_mod_cast (show 1024 ≤ n-k by omega)
        nlinarith [Real.sq_sqrt (show 0 ≤ (↑(n-k : ℕ) : ℝ) by positivity)]
      linarith
  · norm_num

lemma prev_interval (hn : m ≤ n) (hh : 1024 ≤ h) (k : ℕ) :
    0 ≤ prev (d n m h) k ∧ prev (d n m h) k ≤ 1/32 := by
  cases k with
  | zero => norm_num [prev]
  | succ k => exact interval hn hh k

lemma rates (hn : m ≤ n) (hh : 1024 ≤ h) :
    Rates m (stay (d n m h)) (down (d n m h)) := by
  constructor
  · intro k _
    unfold stay
    linarith [(interval hn hh k).1, (prev_interval hn hh k).1]
  · intro k _
    unfold down
    positivity
  · intro k _
    unfold cost stay down
    obtain ⟨ha,hb⟩ := prev_interval hn hh k
    nlinarith [(interval hn hh k).2]

lemma harmonic (hn : m ≤ n) :
    (∑ k ∈ range m, (√(n-k : ℕ))⁻¹) ≤ 2*(√n - √(n-m : ℕ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hp : 0 < n-m := by omega
    have h1 : 0 < √(n-m : ℕ) := by positivity
    have h2 : (↑(n-m : ℕ) : ℝ) = ↑(n-(m+1) : ℕ) + (1:ℝ) := by
      exact_mod_cast (show n-m = n-(m+1)+1 by omega)
    have h3 : (√(n-m : ℕ))⁻¹ ≤ 2*(√(n-m : ℕ) - √(n-(m+1) : ℕ)) := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [sq_sqrt (show (0:ℝ) ≤ ↑(n-m : ℕ) by positivity),
        sq_sqrt (show (0:ℝ) ≤ ↑(n-(m+1) : ℕ) by positivity),
        sq_nonneg (√(n-m : ℕ) - √(n-(m+1) : ℕ))]
    linarith [ih (by omega)]

lemma mass_aux (hn : m ≤ n) (hs : √n - √(n-m : ℕ) ≤ (h : ℝ)) :
    (∑ k ∈ range m, d n m h k) ≤ 3*h := by
  let f := fun k : ℕ => if k < h then (1:ℝ)/32 else 0
  have hf : (∑ k ∈ range m, f k) ≤ (h : ℝ)/32 := by
    unfold f
    rw [← sum_filter]
    have he : (range m).filter (fun k => k < h) = range (min m h) := by
      ext; simp [lt_min_iff]
    rw [he, sum_const, card_range, nsmul_eq_mul]
    have e : ((min m h : ℕ) : ℝ) ≤ h := by exact_mod_cast min_le_right m h
    linarith
  have hr : (∑ k ∈ range m, f (m-1-k)) ≤ (h : ℝ)/32 := by
    rwa [Finset.sum_range_reflect]
  have hi : (∑ k ∈ range m, d n m h k) ≤
      ∑ k ∈ range m, (f k + f (m-1-k) + (√(n-k : ℕ))⁻¹) := by
    apply sum_le_sum
    intro k hk
    have hk' := mem_range.mp hk
    have hp : 0 < n-k := by omega
    have ht : 0 < √(n-k : ℕ) := by positivity
    simp only [d, edge, hk', ite_true, f]
    split_ifs <;> first | omega | (field_simp; linarith)
  rw [sum_add_distrib, sum_add_distrib] at hi
  linarith [harmonic hn, Real.sqrt_nonneg (↑(n-m : ℕ)), Nat.cast_nonneg (α := ℝ) h]


lemma cost_aux (hn : m ≤ n) (hh : 1024 ≤ h) (hs : √n - √(n-m : ℕ) ≤ (h : ℝ)) :
    (∑ k ∈ range m, cost (stay (d n m h)) (down (d n m h)) k) ≤ 26*h := by
  let f := d n m h
  have hp : (∑ k ∈ range m, prev f k) ≤ ∑ k ∈ range m, f k := by
    have e : (∑ k ∈ range (m+1), prev f k) = ∑ k ∈ range m, f k := by
      rw [sum_range_succ']; simp [prev]
    rw [sum_range_succ] at e
    exact e ▸ le_add_of_nonneg_right (prev_interval hn hh m).1
  have hc : (∑ k ∈ range m, cost (stay f) (down f) k) ≤
      ∑ k ∈ range m, (2*f k + 4*prev f k) := by
    apply sum_le_sum
    intro k _
    unfold cost stay down
    obtain ⟨a,b⟩ := prev_interval hn hh k
    unfold f
    nlinarith
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hc
  change (∑ k ∈ range m, cost (stay f) (down f) k) ≤ _
  have e : (∑ k ∈ range m, f k) ≤ 3*h := mass_aux hn hs
  linarith [Nat.cast_nonneg (α := ℝ) h]

lemma total_cost (hn : m ≤ n) (hh : 1024 ≤ h) (hs : √n ≤ (h : ℝ)) :
    (∑ k ∈ range m, cost (stay (d n m h)) (down (d n m h)) k) ≤ 26*h :=
  cost_aux hn hh (by linarith [sqrt_nonneg (↑(n-m : ℕ))])

def U (n m h : ℕ) :=
  T m (stay (d n m h)) (down (d n m h)) (gain n m h)

def tail := exp ((32 / exp (-52))^2)

theorem cube (hn : m ≤ n) (hh : 1024 ≤ h) (hs : √n ≤ (h : ℝ))
    (x : ℝ) (hx : 1 ≤ x) (he : (h : ℝ) ≤ 2*x^3) (i : Fin (m+1)) :
    (∑ j, (U n m h ^ m) i j) / gain n m h m ≤ exp (1128*x^2) + tail := by
  have hp : 0 < x := by linarith
  refine (variable_rows hn (rates hn hh) (total_cost hn hh hs) (inv_pos.mpr hp)
    (inv_le_one_of_one_le₀ hx) (exp_pos ((32/x⁻¹)^2)).le (Or.inl le_rfl) i).trans ?_
  apply add_le_add_left
  rw [← Real.exp_add, Real.exp_le_exp, div_inv_eq_mul, ← div_eq_mul_inv]
  field_simp
  linarith

theorem root (hn : m ≤ n) (hh : 1024 ≤ h) (hs : √n ≤ (h : ℝ))
    (he : (h : ℝ) ≤ 2*√n) (hr : 32 ≤ √(n-m+1 : ℕ)) (i : Fin (m+1)) :
    (∑ j, (U n m h ^ m) i j) / gain n m h m ≤
      exp (3328 * √n / √(n-m+1 : ℕ)) + tail := by
  have hp : 0 < √(n-m+1 : ℕ) := by positivity
  refine (variable_rows hn (rates hn hh) (total_cost hn hh hs)
    (show 0 < 32 / √(n-m+1 : ℕ) by positivity) ((div_le_one hp).mpr hr)
    zero_le_one (Or.inr ⟨le_rfl, le_rfl⟩) i).trans ?_
  rw [one_mul]
  apply add_le_add_left
  rw [Real.exp_le_exp]
  field_simp
  linarith

/-- Both scales for the explicit unsigned tridiagonal matrix, with one
absolute constant independent of the number of draws. -/
theorem sharp_rows (hn : m ≤ n) (hm : 2 ≤ m) (hn' : 1024 ≤ √n)
    (i : Fin (m+1)) :
    let h := ⌈√n⌉₊
    (∑ j, (U n m h ^ m) i j) / gain n m h m ≤
      exp ((36100 + tail) * min ((n : ℝ)^(1/3 : ℝ)) (√((n : ℝ)/(n-m+1 : ℕ)))) := by
  let h := ⌈√n⌉₊
  have hs : √n ≤ (h : ℝ) := Nat.le_ceil _
  have hh : 1024 ≤ h := by exact_mod_cast (hn'.trans hs)
  have he : (h : ℝ) ≤ 2*√n := by
    have ht : (h : ℝ) < √n+1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
    linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) ≤ n := by positivity
  have cx := cube hn hh hs ((n : ℝ)^(1/6 : ℝ))
    (one_le_rpow hn1 (by norm_num)) (by
      rw [← rpow_mul_natCast hn0, show (1/6 : ℝ)*(↑(3:ℕ)) = 1/2 by norm_num,
        ← sqrt_eq_rpow]; exact he) i
  rw [← rpow_mul_natCast hn0, show (1/6 : ℝ)*(↑(2:ℕ)) = 1/3 by norm_num] at cx
  let r := √(n-m+1 : ℕ)
  have hp : 0 < r := by unfold r; positivity
  have hy : 1 ≤ √n/r := by
    rw [le_div_iff₀ hp, one_mul]
    exact sqrt_le_sqrt (by exact_mod_cast (show n-m+1 ≤ n by omega))
  let x := (n : ℝ)^(1/3 : ℝ)
  have hx : 1 ≤ x := one_le_rpow hn1 (by norm_num)
  have ry : (∑ j, (U n m h ^ m) i j) / gain n m h m ≤
      exp (36100*(√n/r)) + tail := by
    by_cases e : 32 ≤ r
    · refine (root hn hh hs he e i).trans (add_le_add_left (exp_le_exp.mpr ?_) _)
      rw [mul_div_assoc]
      change 3328 * (√n/r) ≤ _
      linarith
    · have xx : x ≤ √n := by
        rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      refine cx.trans (add_le_add_left (exp_le_exp.mpr ?_) _)
      rw [← mul_div_assoc, le_div_iff₀ hp]
      change 1128*x*r ≤ _
      nlinarith
  have mx : 1 ≤ min x (√n/r) := le_min hx hy
  have e : (∑ j, (U n m h ^ m) i j) / gain n m h m ≤
      exp (36100 * min x (√n/r)) + tail := by
    rcases min_choice x (√n/r) with eq|eq <;> rw [eq]
    · refine cx.trans (add_le_add_left (exp_le_exp.mpr ?_) _)
      change 1128*x ≤ _
      linarith
    · exact ry
  dsimp only
  rw [sqrt_div hn0]
  refine e.trans ?_
  rw [add_mul, exp_add]
  have ht : 0 ≤ tail := (exp_pos _).le
  have ht' := le_mul_of_one_le_right ht mx
  have ht'' := add_one_le_exp (tail * min x (√n/r))
  have hb : 1 ≤ exp (36100 * min x (√n/r)) := one_le_exp_iff.mpr (by linarith)
  change exp (36100 * min x (√n/r)) + tail ≤
    exp (36100 * min x (√n/r)) * exp (tail * min x (√n/r))
  nlinarith [mul_le_mul_of_nonneg_left (show 1+tail ≤ exp (tail * min x (√n/r)) by linarith)
    (exp_pos (36100 * min x (√n/r))).le]

end Gram.Transfer.Unsigned
