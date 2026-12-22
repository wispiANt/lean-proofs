module

-- Adapted from erdos-frankl-cross EF.Gain (Apache-2.0). Local dependencies and above-half scope.
public import Many.WeightedBlocks

@[expose] public section


/-! B §Finding the maximizing block. Compute the loss recursively by
adjoining one label at a time, normalized by q^(a+1) choose(m,a). -/
noncomputable section
namespace EF.Weighted
variable {r t a k : ℕ} {q : ℝ}

def growth (r t a k : ℕ) : ℝ :=
  ((t+r*a+k).choose a:ℝ) / (t+r*a).choose a

def loss (q : ℝ) (r t a : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1+q)*loss q r t a i + growth r t a i

def cost (q : ℝ) (r t a : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => cost q r t a i + q*loss q r t a i

def gain (r t a : ℕ) := ((t:ℝ)+(r-1:ℝ)*a)/(a+1:ℝ)
def diff (q : ℝ) (r t a : ℕ) := gain r t a - cost q r t a r

theorem base_le (hr : 3 ≤ r) : a ≤ t+r*a := by
  have := Nat.mul_le_mul_right a hr
  omega

theorem growth_step (hr : 3 ≤ r) :
    growth r t a (k+1) = growth r t a k *
      (((t:ℝ)+r*a+k+1)/(t+r*a+k+1-a:ℝ)) := by
  have ha := base_le (a := a) (t := t) hr
  have e : ((t+r*a+k).choose a:ℝ)*((t:ℝ)+r*a+k+1) =
      ((t+r*a+k+1).choose a:ℝ)*((t:ℝ)+r*a+k+1-a) := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq (t+r*a+k) a)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at h
    push_cast at h
    exact h
  have h : (a:ℝ) ≤ t+r*a := by exact_mod_cast ha
  unfold growth
  rw [← Nat.add_assoc,div_mul_div_comm,e, mul_div_mul_right _ _ (by linarith)]

theorem growth_mono (hr : 3 ≤ r) : Monotone (fun a => growth r t a k) := by
  induction k with
  | zero =>
    have h (a : ℕ) : growth r t a 0 = 1 := by
      unfold growth
      rw [Nat.add_zero, div_self (by exact_mod_cast (Nat.choose_pos (base_le hr)).ne')]
    simp only [h]
    exact monotone_const
  | succ k ih =>
    intro a b hab
    dsimp only
    rw [growth_step hr,growth_step hr]
    have ha : (a:ℝ) ≤ t+r*a := by exact_mod_cast base_le hr
    have hb : (b:ℝ) ≤ t+r*b := by exact_mod_cast base_le hr
    refine mul_le_mul (ih hab) ?_ (div_nonneg (by positivity) (by linarith)) (by unfold growth; positivity)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith only [mul_le_mul_of_nonneg_left hab' (show 0 ≤ (t:ℝ)+k+1 by positivity)]

theorem cost_mono (hr : 3 ≤ r) (hq : 0 < q) :
    Monotone (fun a => cost q r t a k) := by
  have aux (i : ℕ) : Monotone (fun a => loss q r t a i) := by
    induction i with
    | zero => exact monotone_const
    | succ i ih =>
      intro a b hab
      simp only [loss]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih hab) (by positivity)) (growth_mono hr hab)
  induction k with
  | zero => exact monotone_const
  | succ k ih =>
    intro a b hab
    simp only [cost]
    exact add_le_add (ih hab) (mul_le_mul_of_nonneg_left (aux k hab) hq.le)

theorem gap_formula (hr : 3 ≤ r) :
    S q (t+r*a+k) (a+1) - (1+q)^k*S q (t+r*a) a =
    (gain r t a-cost q r t a k) * ((t+r*a).choose a*q^(a+1)) := by
  let m := t+r*a
  have ha : a ≤ m := base_le hr
  have hp : (0:ℝ) < m.choose a := by exact_mod_cast Nat.choose_pos ha
  have recu (i : ℕ) : S q (m+i+1) a = (1+q)*S q (m+i) a - (m+i).choose a*q^(a+1) := by
    cases a with
    | zero => simp [S]
    | succ a => rw [S_pascal,S_succ (m+i) a,pow_succ q (a+1)]; ring
  have aux (i : ℕ) : (1+q)^i*S q m a - S q (m+i) a =
      loss q r t a i * (m.choose a*q^(a+1)) := by
    induction i with
    | zero => simp [loss]
    | succ i ih =>
      have e : growth r t a i * m.choose a = (m+i).choose a := div_mul_cancel₀ _ hp.ne'
      rw [← Nat.add_assoc,recu,loss,pow_succ]
      linear_combination (1+q)*ih - q^(a+1)*e
  induction k with
  | zero =>
    have e : gain r t a * m.choose a = m.choose (a+1) := by
      have h : (m.choose (a+1):ℝ)*(a+1:ℝ) = m.choose a*((m-a:ℕ):ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq m a
      rw [Nat.cast_sub ha] at h
      unfold gain
      rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
      dsimp [m] at *
      push_cast at h
      linarith
    rw [Nat.add_zero,pow_zero,one_mul,S_succ,cost,sub_zero,← mul_assoc,← show m = t+r*a from rfl,e]
    ring
  | succ k ih =>
    rw [← Nat.add_assoc,S_pascal,cost,pow_succ]
    unfold m at aux
    linear_combination ih - q*aux k

end EF.Weighted
