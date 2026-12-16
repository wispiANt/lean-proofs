module

public import Gram.Transfer

@[expose] public section

open Real Finset
noncomputable section
namespace Gram.Transfer

/-- Variable boosts near the two boundaries. -/
def edge (n m h k : ℕ) : ℝ :=
  if k < h ∨ m ≤ k+h then √(n-k : ℕ) / 32 else 1

def gain (n m h k : ℕ) : ℝ := ∏ i ∈ range k, edge n m h i

variable {n m h a l : ℕ} {z : ℝ}

lemma edge_pos (hk : a < n) : 0 < edge n m h a := by
  have hp : 0 < n-a := by omega
  unfold edge
  split <;> positivity

lemma gain_pos (hk : a ≤ n) : 0 < gain n m h a :=
  prod_pos fun _ hi => edge_pos ((mem_range.mp hi).trans_le hk)

/-- Count boosted edges in an interval from the right. This works even
when the two boosted regions overlap. -/
lemma segment (hn : m ≤ n) (hl : a+l ≤ m) (h : ℕ) :
    ∃ p : ℕ, p ≤ l ∧ min h (a+l) ≤ p + min h a ∧
      min h (m-a) ≤ p + min h (m-(a+l)) ∧
      √(p.factorial : ℝ) / 32^p ≤ ∏ k ∈ range l, edge n m h (a+k) ∧
      (√(n-m+1 : ℕ) / 32)^p ≤ ∏ k ∈ range l, edge n m h (a+k) := by
  induction l generalizing a with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨p,hp,hf,hs,h1,h2⟩ := ih (a := a+1) (by omega)
    rw [prod_range_succ']
    rw [show (∏ k ∈ range l, edge n m h (a+(k+1))) = ∏ k ∈ range l, edge n m h (a+1+k) from
      prod_congr rfl (fun k _ => congrArg (edge n m h) (by omega)), add_zero]
    by_cases e : a < h ∨ m ≤ a+h
    · refine ⟨p+1, by omega, by omega, by omega, ?_, ?_⟩
      · rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity),
          pow_succ, show edge n m h a = _ from ite_eq_left e]
        have hs' : √((p+1 : ℕ) : ℝ) ≤ √(n-a : ℕ) :=
          sqrt_le_sqrt (by exact_mod_cast (show p+1 ≤ n-a by omega))
        calc
          _ = √(p.factorial : ℝ) / 32^p * (√((p+1 : ℕ) : ℝ) / 32) := by ring
          _ ≤ _ := mul_le_mul h1 (by gcongr) (by positivity)
            (le_trans (by positivity) h1)
      · rw [pow_succ, show edge n m h a = _ from ite_eq_left e]
        have hs' : √(n-m+1 : ℕ) ≤ √(n-a : ℕ) :=
          sqrt_le_sqrt (by exact_mod_cast (show n-m+1 ≤ n-a by omega))
        exact mul_le_mul h2 (by gcongr) (by positivity) (le_trans (by positivity) h2)
    · rw [show edge n m h a = 1 from ite_eq_right e, mul_one]
      exact ⟨p, by omega, by omega, by omega, h1,h2⟩

lemma factorial_exp (p : ℕ) (hz : 0 < z) :
    1 ≤ (exp ((32/z)^2 / 2) * z^p) * (√(p.factorial : ℝ) / 32^p) := by
  have hp : (0 : ℝ) < p.factorial := by positivity
  have e := Real.pow_div_factorial_le_exp ((32/z)^2) (by positivity) p
  rw [div_le_iff₀ hp, ← pow_mul, mul_comm 2 p, pow_mul] at e
  have key := Real.sqrt_le_sqrt e
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), ← exp_half,
    div_pow, div_le_iff₀ (by positivity)] at key
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith


/-- The prefix and suffix are bounded separately, allowing overlap.
Both estimates use the same number of boosted factors. -/
lemma both_ends (hn : m ≤ n) (h : ℕ) (i j : Fin (m+1)) :
    ∃ p : ℕ, min h (m+i.val-j.val) ≤ p ∧
      (∀ z : ℝ, 0 < z → gain n m h j.val / (gain n m h i.val * gain n m h m) ≤
        exp ((32/z)^2) * z^p) ∧
      gain n m h j.val / (gain n m h i.val * gain n m h m) ≤
        (32 / √(n-m+1 : ℕ)) ^ p := by
  obtain ⟨x,_,hx,_,fx,bx⟩ := segment hn (a := 0) (l := i.val) (by omega) h
  obtain ⟨y,_,_,hy,fy,by'⟩ := segment hn (a := j.val) (l := m-j.val) (by omega) h
  simp only [zero_add] at fx bx
  let P := ∏ k ∈ range (m-j.val), edge n m h (j.val+k)
  have hp : 0 < P := prod_pos fun k hk => edge_pos (by have := mem_range.mp hk; omega)
  have hi : 0 < gain n m h i.val := gain_pos (by omega)
  have hj : 0 < gain n m h j.val := gain_pos (by omega)
  have eg : gain n m h m = gain n m h j.val * P := by
    unfold gain
    simpa only [Nat.add_sub_of_le (show j.val ≤ m by omega)] using
      prod_range_add (edge n m h) j.val (m-j.val)
  have reduce (B : ℝ) (e : 1 ≤ B * (gain n m h i.val * P)) :
      gain n m h j.val / (gain n m h i.val * gain n m h m) ≤ B := by
    rw [eg, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left e hj.le]
  refine ⟨x+y, by omega, ?_, ?_⟩
  · intro z hz
    apply reduce
    have a := (factorial_exp x hz).trans (mul_le_mul_of_nonneg_left fx (by positivity))
    have b := (factorial_exp y hz).trans (mul_le_mul_of_nonneg_left fy (by positivity))
    have ab := one_le_mul_of_one_le_of_one_le a b
    rw [pow_add, show exp ((32/z)^2) = exp ((32/z)^2 / 2) * exp ((32/z)^2 / 2) by
      rw [← exp_add, add_halves]]
    unfold gain P
    linarith
  · apply reduce
    have hr : 0 < √(n-m+1 : ℕ) := by positivity
    have e := mul_le_mul bx by' (by positivity) hi.le
    rw [← pow_add] at e
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
    rw [← mul_pow, div_mul_div_cancel₀ hr.ne', div_self (by norm_num : (32:ℝ) ≠ 0), one_pow]

/-- At lag at least h, a fixed tilt pays the entire untilted row bound.
This avoids a separate Stirling estimate for the tail. -/
theorem variable_rows {t v : ℕ → ℝ} (hn : m ≤ n)
    (hr : Rates m t v) (hc : ∑ k ∈ range m, cost t v k ≤ 26*h)
    (hz : 0 < z) (hu : z ≤ 1)
    {a : ℝ} (ha : 0 ≤ a)
    (choice : exp ((32/z)^2) ≤ a ∨ (32 / √(n-m+1 : ℕ) ≤ z ∧ 1 ≤ a))
    (i : Fin (m+1)) :
    (∑ j, (T m t v (gain n m h) ^ m) i j) / gain n m h m ≤
      a * exp (52*z*h) + exp ((32 / exp (-52))^2) := by
  let w := exp (-52)
  let b := exp ((32/w)^2)
  have hw : 0 < w := exp_pos _
  have hw' : w ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hb : 0 < b := exp_pos _
  have env (j : Fin (m+1)) :
      gain n m h j.val / (gain n m h i.val * gain n m h m) ≤
      a * z^(m+i.val-j.val) + b*w^h := by
    obtain ⟨p,hp,f,g⟩ := both_ends hn h i j
    rcases le_total h (m+i.val-j.val) with he|he
    · rw [min_eq_left he] at hp
      exact ((f w hw).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hw.le hw' hp) hb.le)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [min_eq_right he] at hp
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      have c := pow_le_pow_of_le_one hz.le hu hp
      rcases choice with ha' | ⟨hz',ha'⟩
      · exact (f z hz).trans (mul_le_mul ha' c (by positivity) ha)
      · exact (g.trans ((pow_le_pow_left₀ (by positivity) hz' p).trans c)).trans
          (le_mul_of_one_le_left (by positivity) ha')
  refine (two_scales hr (fun _ hk => gain_pos (hk.trans hn)) hz hu ha
    (by positivity) i env).trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ ha
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hc hz.le]
  · rw [mul_assoc]
    apply mul_le_of_le_one_right hb.le
    unfold w
    rw [← exp_nat_mul, ← exp_add, exp_le_one_iff]
    linarith

end Gram.Transfer
