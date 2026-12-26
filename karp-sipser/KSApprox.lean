module

public import KSScalar

@[expose] public section

/-! Uniform estimates for a finite column resampling. -/
namespace KSApprox
noncomputable section
open Filter Topology KSScalar
variable {p c ε : ℝ}

private def z (p : ℝ) (k : ℕ) := (1-p)^k
private def o (p : ℝ) (k : ℕ) := k * p * (1-p)^(k-1)
private def t (p : ℝ) (k : ℕ) := 1 - z p k - o p k

private theorem z_step (p : ℝ) (k : ℕ) : z p (k+1) = z p k * (1-p) := pow_succ _ _
private theorem o_step (p : ℝ) (k : ℕ) : o p (k+1) = o p k * (1-p) + p * z p k := by
  cases k with
  | zero => simp [o,z]
  | succ k =>
    simp only [o,z,Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
    ring

private theorem t_step (p : ℝ) (k : ℕ) : t p (k+1) = t p k + p * o p k := by
  unfold t
  rw [z_step,o_step]; ring

theorem zero_range (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    0 ≤ (1-p)^k ∧ (1-p)^k ≤ 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr hq) k, pow_le_one₀ (sub_nonneg.mpr hq) (sub_le_self _ hp)⟩

theorem one_range (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    0 ≤ k * p * (1-p)^(k-1) ∧ k * p * (1-p)^(k-1) ≤ 1 := by
  change 0 ≤ o p k ∧ o p k ≤ 1
  induction k with
  | zero => simp [o]
  | succ k ih =>
    rw [o_step]
    obtain ⟨h1,h2⟩ : 0 ≤ z p k ∧ z p k ≤ 1 := zero_range hp hq k
    exact ⟨add_nonneg (mul_nonneg ih.1 (sub_nonneg.mpr hq)) (mul_nonneg hp h1),
      by linarith [mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr hq),
        mul_le_mul_of_nonneg_left h2 hp]⟩

theorem two_range (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    0 ≤ 1 - (1-p)^k - k*p*(1-p)^(k-1) ∧ 1 - (1-p)^k - k*p*(1-p)^(k-1) ≤ 1 := by
  constructor
  · change 0 ≤ t p k
    induction k with
    | zero => simp [t,z,o]
    | succ k ih =>
      rw [t_step]
      exact add_nonneg ih (mul_nonneg hp (one_range hp hq k).1)
  · linarith [(zero_range hp hq k).1,(one_range hp hq k).1]

private theorem lip_step (f : ℕ → ℝ) (h : ∀ k, |f (k+1) - f k| ≤ p) (k l : ℕ) :
    |f k - f l| ≤ p * |(k:ℝ) - l| := by
  have ord {i j : ℕ} (le : i ≤ j) : |f j - f i| ≤ p * |(j:ℝ) - i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr le))]
    induction j,le using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      rw [Nat.cast_succ]
      linarith [abs_sub_le (f (j+1)) (f j) (f i), h j]
  rcases le_total l k with le | le
  · exact ord le
  · rw [abs_sub_comm,abs_sub_comm (k:ℝ)]
    exact ord le

theorem zero_lip (hp : 0 ≤ p) (hq : p ≤ 1) (k l : ℕ) :
    |(1-p)^k - (1-p)^l| ≤ p * |(k:ℝ) - l| := by
  apply lip_step (z p) _ k l
  intro i
  rw [z_step]
  have a : 0 ≤ z p i := (zero_range hp hq i).1
  have b : z p i ≤ 1 := (zero_range hp hq i).2
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hp a, mul_le_mul_of_nonneg_left b hp]

theorem one_lip (hp : 0 ≤ p) (hq : p ≤ 1) (k l : ℕ) :
    |k*p*(1-p)^(k-1) - l*p*(1-p)^(l-1)| ≤ p * |(k:ℝ) - l| := by
  apply lip_step (o p) _ k l
  intro i
  rw [o_step]
  obtain ⟨a,b⟩ : 0 ≤ z p i ∧ z p i ≤ 1 := zero_range hp hq i
  obtain ⟨e,f⟩ : 0 ≤ o p i ∧ o p i ≤ 1 := one_range hp hq i
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hp a, mul_le_mul_of_nonneg_left b hp,
    mul_nonneg hp e, mul_le_mul_of_nonneg_left f hp]

theorem two_lip (hp : 0 ≤ p) (hq : p ≤ 1) (k l : ℕ) :
    |(1-(1-p)^k-k*p*(1-p)^(k-1)) - (1-(1-p)^l-l*p*(1-p)^(l-1))| ≤ p * |(k:ℝ) - l| := by
  apply lip_step (t p) _ k l
  intro i
  obtain ⟨e,f⟩ : 0 ≤ o p i ∧ o p i ≤ 1 := one_range hp hq i
  rw [t_step, abs_le]
  constructor <;> linarith [mul_nonneg hp e, mul_le_mul_of_nonneg_left f hp]

private theorem linear_error (hp : 0 ≤ p) :
    |(1-p) - Real.exp (-p)| ≤ p^2 := by
  have h := Real.add_one_le_exp p
  have b : 1 ≤ (1-p+p^2)*(p+1) := by linarith [pow_nonneg hp 3]
  have a : 0 ≤ 1-p+p^2 := by nlinarith [sq_nonneg (p-(1/2:ℝ))]
  have e : Real.exp (-p) ≤ 1-p+p^2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos p)]
    exact b.trans (mul_le_mul_of_nonneg_left h a)
  rw [abs_le]
  constructor <;> linarith [Real.add_one_le_exp (-p), sq_nonneg p]

private theorem pow_error (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    |(1-p)^k - Real.exp (-p)^k| ≤ k*p^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := (1-p)^k
    let b := Real.exp (-p)
    have hb : 0 ≤ b := (Real.exp_pos _).le
    have hb' : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    have r : |a*(1-p) - a*b| ≤ p^2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ a from (zero_range hp hq k).1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (show a ≤ 1 from (zero_range hp hq k).2)).trans
        (linear_error hp)
    have s : |a*b - b^k*b| ≤ k*p^2 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hb]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb').trans ih
    rw [Nat.cast_succ, pow_succ, pow_succ (Real.exp (-p))]
    exact (abs_sub_le (a*(1-p)) (a*b) (b^k*b)).trans ((add_le_add r s).trans (le_of_eq (by ring)))

private theorem step_error (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    |(1-p)^(k-1) - (1-p)^k| ≤ p := by
  cases k with
  | zero => simpa
  | succ k => simpa using zero_lip hp hq k (k+1)

theorem zero_bound {n k : ℕ} (hn : 0 < n) (hc : 0 ≤ c) (hcn : c ≤ n) (hk : k ≤ n) :
    |(1-c/n)^k - g c (k/n)| ≤ c*(c/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ c/n := div_nonneg hc hn'.le
  have hq : c/n ≤ 1 := (div_le_one hn').mpr hcn
  have eq : g c (k/n) = Real.exp (-(c/n))^k := by
    unfold g
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [eq]
  refine (pow_error hp hq k).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ n)
    (sq_nonneg (c/n))).trans (le_of_eq (by field_simp))

theorem one_bound {n k : ℕ} (hn : 0 < n) (hc : 0 ≤ c) (hcn : c ≤ n) (hk : k ≤ n) :
    |k*(c/n)*(1-c/n)^(k-1) - c*(k/n)*g c (k/n)| ≤ c*(1+c)*(c/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ c/n := div_nonneg hc hn'.le
  have hq : c/n ≤ 1 := (div_le_one hn').mpr hcn
  have ku : k*(c/n) ≤ c :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ n) hp).trans
      (le_of_eq (by field_simp))
  rw [show c*((k:ℝ)/n) = k*(c/n) by ring, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ (k:ℝ)*(c/n) by positivity)]
  have err := (abs_sub_le ((1-c/n)^(k-1)) ((1-c/n)^k) (g c (k/n))).trans
    (add_le_add (step_error hp hq k) (zero_bound hn hc hcn hk))
  exact (mul_le_mul ku err (abs_nonneg _) hc).trans (le_of_eq (by ring))

theorem two_bound {n k : ℕ} (hn : 0 < n) (hc : 0 ≤ c) (hcn : c ≤ n) (hk : k ≤ n) :
    |(1-(1-c/n)^k-k*(c/n)*(1-c/n)^(k-1)) - (1-(1+c*(k/n))*g c (k/n))| ≤
      c*(2+c)*(c/n) := by
  have h := abs_le.mp (zero_bound hn hc hcn hk)
  have j := abs_le.mp (one_bound hn hc hcn hk)
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_rate (c : ℝ) : Tendsto (fun n : ℕ => c/n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem eventually_linear (c a : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a*(c/n) ≤ ε := by
  have h : Tendsto (fun n : ℕ => a*(c/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rate c).const_mul a
  exact (h.eventually (gt_mem_nhds he)).mono fun _ hx => le_of_lt hx

theorem eventually_valid (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ c ≤ (n : ℝ) :=
  (eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c))

theorem zero_approx (hc : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n →
      |(1-c/n)^k - g c (k/n)| ≤ ε := by
  filter_upwards [eventually_valid c,eventually_linear c c he] with n hn h k hk
  exact (zero_bound hn.1 hc hn.2 hk).trans h

theorem one_approx (hc : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n →
      |k*(c/n)*(1-c/n)^(k-1) - c*(k/n)*g c (k/n)| ≤ ε := by
  filter_upwards [eventually_valid c,eventually_linear c (c*(1+c)) he] with n hn h k hk
  exact (one_bound hn.1 hc hn.2 hk).trans h

theorem two_approx (hc : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n →
      |(1-(1-c/n)^k-k*(c/n)*(1-c/n)^(k-1)) - (1-(1+c*(k/n))*g c (k/n))| ≤ ε := by
  filter_upwards [eventually_valid c,eventually_linear c (c*(2+c)) he] with n hn h k hk
  exact (two_bound hn.1 hc hn.2 hk).trans h

theorem vacancy_lower (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c) / 2 ≤ (1-c/n)^n := by
  filter_upwards [eventually_valid c, zero_approx hc (half_pos (Real.exp_pos (-c)))] with n hn h
  have ne : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.1.ne'
  have h' := h n le_rfl
  rw [div_self ne,g,mul_one] at h'
  linarith [(abs_le.mp h').1]

#print axioms zero_lip
#print axioms one_lip
#print axioms two_lip
#print axioms vacancy_lower
#print axioms two_approx
end
end KSApprox
