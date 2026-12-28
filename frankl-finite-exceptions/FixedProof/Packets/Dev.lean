module

public import FixedProof.Packets.Means

@[expose] public section

/-!
# Uniform deviation of the scores along the grid

`F e x - η x` is small uniformly in `x`: fourth moments of increments and a dyadic decomposition.
-/

open Finset LastTools

namespace Packets
namespace World
variable {r : ℕ} [NeZero r] (X : World r)

lemma pow4_add (p q : ℝ) : (p + q) ^ 4 ≤ 3 / 2 * p ^ 4 + 729 * q ^ 4 := by
  have h1 : (p + q) ^ 2 ≤ 9 / 8 * p ^ 2 + 9 * q ^ 2 := by nlinarith [sq_nonneg (p - 8 * q)]
  have h2 : ((p + q) ^ 2) ^ 2 ≤ (9 / 8 * p ^ 2 + 9 * q ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (9 / 8 * p ^ 2 - 8 * (9 * q ^ 2)), sq_nonneg (p ^ 2), sq_nonneg (q ^ 2)]

/-- dyadic maxima of a process with fourth moments of increments -/
lemma chain4 {g : ℤ → X.Ω → ℝ} {κ : ℝ} (h : ∀ x y, X.E (fun ω => (g x ω - g y ω) ^ 4) ≤ κ * ((x : ℝ) - y) ^ 2) (n : ℕ) :
    ∀ a : ℤ, ∃ M : X.Ω → ℝ, (∀ ω, 0 ≤ M ω) ∧ (∀ ω, ∀ x : ℤ, 0 ≤ x → x ≤ 2 ^ n → (g (a + x) ω - g a ω) ^ 4 ≤ M ω) ∧
      X.E M ≤ 500 * κ * 4 ^ n := by
  have hκ : 0 ≤ κ := by
    have := (X.E_nonneg (F := fun ω => (g 1 ω - g 0 ω) ^ 4) fun ω _ => (by decide : Even 4).pow_nonneg _).trans (h 1 0); simpa using this
  induction n with
  | zero =>
    intro a
    refine ⟨fun ω => (g (a + 1) ω - g a ω) ^ 4, fun ω => by positivity, fun ω x h0 h1 => ?_, (h _ _).trans ?_⟩
    · rcases (by simp at h1; omega : x = 0 ∨ x = 1) with rfl | rfl
      · simp only [add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
      · exact le_rfl
    · push_cast; ring_nf; linarith
  | succ n ih =>
    intro a
    obtain ⟨M1, a1, b1, c1⟩ := ih a
    obtain ⟨M2, a2, b2, c2⟩ := ih (a + 2 ^ n)
    refine ⟨fun ω => M1 ω + (3 / 2 * M2 ω + 729 * (g (a + 2 ^ n) ω - g a ω) ^ 4), fun ω => ?_, fun ω x h0 h1 => ?_, ?_⟩
    · have := a1 ω; have := a2 ω; positivity
    · have p1 := a1 ω; have p2 := a2 ω
      rcases le_or_gt x (2 ^ n) with h2 | h2
      · refine (b1 ω x h0 h2).trans ?_
        have : 0 ≤ 3 / 2 * M2 ω + 729 * (g (a + 2 ^ n) ω - g a ω) ^ 4 := by positivity
        linarith
      · have h3 := b2 ω (x - 2 ^ n) (by omega) (by rw [pow_succ] at h1; omega)
        rw [show a + 2 ^ n + (x - 2 ^ n) = a + x by ring] at h3
        have h4 := pow4_add (g (a + x) ω - g (a + 2 ^ n) ω) (g (a + 2 ^ n) ω - g a ω)
        rw [sub_add_sub_cancel] at h4
        linarith
    · rw [X.E_add, X.E_add, X.E_mul, X.E_mul]
      have h5 := h (a + 2 ^ n) a
      push_cast at h5
      rw [show ((a : ℝ) + 2 ^ n - a) ^ 2 = 4 ^ n by rw [add_sub_cancel_left, ← pow_mul, mul_comm, pow_mul]; norm_num] at h5
      have : 0 ≤ κ * 4 ^ n := by positivity
      rw [pow_succ]; nlinarith

/-- constant of the fourth moments -/
noncomputable def c4 (r : ℕ) : ℝ := 48 * Real.exp 1 * (32 * r ^ 2) ^ 2

/-- fourth moment of an increment -/
lemma incr4 (e : Fin r) {x y : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) (hyx : y < x) :
    X.E (fun ω => ((X.F e x ω - X.η * x) - (X.F e y ω - X.η * y)) ^ 4) ≤ c4 r * (X.τ * X.η) ^ 2 * ((x : ℝ) - y) ^ 2 := by
  have hη := X.η_pos; have hτ := X.τ_pos; have hr := X.r3
  set h : ℝ := (x : ℝ) - y with hh
  have h1 : 1 ≤ h := by rw [hh]; have : y + 1 ≤ x := hyx; have : (y : ℝ) + 1 ≤ x := by exact_mod_cast this
                        linarith
  set q : ℝ := 32 * r ^ 2 * (X.τ * (X.η * h)) with hq
  have hq0 : 0 < q := by positivity
  set l : ℝ := √q⁻¹ with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (inv_pos.2 hq0)
  have hl2 : l ^ 2 = q⁻¹ := Real.sq_sqrt (inv_pos.2 hq0).le
  have hl3 : l * (4 * (r * X.τ)) ≤ 1 := by
    have : (l * (4 * (r * X.τ))) ^ 2 ≤ 1 := by
      rw [mul_pow, hl2, inv_mul_le_iff₀ hq0, hq, mul_one]
      have h3 : X.τ ≤ 2 * (X.η * h) := X.τη.trans (by have : X.η * 1 ≤ X.η * h := by gcongr
                                                      unfold η at this ⊢; linarith)
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r ^ 2 * X.τ)]
    nlinarith [mul_pos hl0 (by positivity : 0 < 4 * (r * X.τ))]
  -- exponential moments of the increment with either sign
  have key : ∀ s : ℝ, |s| = l → X.E (fun ω => Real.exp (s * ((X.F e x ω - X.η * x) - (X.F e y ω - X.η * y)))) ≤ Real.exp 1 := by
    intro s hs
    have b : ∀ p (ω : Out r X.N), |jump (X.v p) e x ω - jump (X.v p) e y ω| ≤ 4 * (r * X.τ) := fun p ω => by
      have b1 := abs_le.1 (jump_abs (X.v_le p) e x ω); have b2 := abs_le.1 (jump_abs (X.v_le p) e y ω)
      have b3 := X.a_le p
      rw [abs_le]; constructor <;> linarith
    have h2 := imean_exp X.isProb (g := fun p ω => s * (jump (X.v p) e x ω - jump (X.v p) e y ω)) fun p ω => by
      rw [abs_mul, hs]; exact (mul_le_mul_of_nonneg_left (b p ω) hl0.le).trans hl3
    have m1 : ∀ p, (cmean (wt (N := X.N) X.η (X.v p)) fun ω => jump (X.v p) e x ω - jump (X.v p) e y ω) =
        X.η * h * ((∑ j, X.v p j ^ 2) / r) := fun p => by
      simp only [cmean, mul_sub, sum_sub_distrib]
      rw [jump_mean X.r2 X.η (X.v0 p) e hx, jump_mean X.r2 X.η (X.v0 p) e hy, hh]; ring
    have m2 : ∀ p, (cmean (wt (N := X.N) X.η (X.v p)) fun ω => (s * (jump (X.v p) e x ω - jump (X.v p) e y ω)) ^ 2) ≤
        l ^ 2 * (4 * (r * X.τ)) * (X.η * h * ((∑ j, X.v p j ^ 2) / r)) := fun p => by
      rw [← m1 p, cmean, cmean, mul_sum]
      refine sum_le_sum fun ω _ => ?_
      rcases ((X.sm p).wt_nonneg ω).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      have d := jump_mono hη X.r2 h0 e hyx.le
      have d2 := (abs_le.1 (b p ω)).2
      rw [mul_pow, ← sq_abs s, hs]
      have : (jump (X.v p) e x ω - jump (X.v p) e y ω) ^ 2 ≤ 4 * (r * X.τ) * (jump (X.v p) e x ω - jump (X.v p) e y ω) := by nlinarith
      calc _ ≤ wt X.η (X.v p) ω * (l ^ 2 * (4 * (r * X.τ) * (jump (X.v p) e x ω - jump (X.v p) e y ω))) := by gcongr
        _ = _ := by ring
    have e1 : (fun ω : X.Ω => Real.exp (s * ((X.F e x ω - X.η * x) - (X.F e y ω - X.η * y)))) =
        fun ω => Real.exp (-(s * (X.η * h))) * Real.exp (∑ p, s * (jump (X.v p) e x (ω p) - jump (X.v p) e y (ω p))) := by
      funext ω
      rw [← Real.exp_add, ← mul_sum, sum_sub_distrib]; congr 1; unfold F; rw [hh]; ring
    rw [e1, X.E_mul]
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [sum_add_distrib]
    have m3 : ∑ p, (cmean (wt (N := X.N) X.η (X.v p)) fun ω => s * (jump (X.v p) e x ω - jump (X.v p) e y ω)) = s * (X.η * h) := by
      have : ∀ p, (cmean (wt (N := X.N) X.η (X.v p)) fun ω => s * (jump (X.v p) e x ω - jump (X.v p) e y ω)) =
          s * (X.η * h) * ((∑ j, X.v p j ^ 2) / r) := fun p => by
        calc _ = s * (cmean (wt (N := X.N) X.η (X.v p)) fun ω => jump (X.v p) e x ω - jump (X.v p) e y ω) := by
              rw [cmean, cmean, mul_sum]; exact sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [m1 p]; ring
      rw [sum_congr rfl fun p _ => this p, ← mul_sum, X.sum_var, mul_one]
    have m4 := sum_le_sum fun p (_ : p ∈ univ) => m2 p
    rw [← mul_sum, ← mul_sum, X.sum_var, mul_one, hl2] at m4
    have m5 : q⁻¹ * (4 * (r * X.τ)) * (X.η * h) ≤ 1 := by
      rw [mul_assoc, inv_mul_le_iff₀ hq0, hq, mul_one]
      have : (r : ℝ) * (X.τ * (X.η * h)) ≤ r ^ 2 * (X.τ * (X.η * h)) := by gcongr; nlinarith
      nlinarith [(by positivity : 0 ≤ (r : ℝ) ^ 2 * (X.τ * (X.η * h)))]
    rw [m3]; linarith
  have p1 : ∀ z : ℝ, z ^ 4 ≤ 24 * (Real.exp (l * z) + Real.exp (-l * z)) * q ^ 2 := by
    intro z
    have a1 := Real.pow_div_factorial_le_exp (|l * z|) (abs_nonneg _) 4
    have a2 : Real.exp |l * z| ≤ Real.exp (l * z) + Real.exp (-l * z) := by
      rcases abs_cases (l * z) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · linarith [Real.exp_pos (-l * z)]
      · rw [neg_mul]; linarith [Real.exp_pos (l * z)]
    rw [div_le_iff₀ (by positivity)] at a1
    have a3 : |l * z| ^ 4 * q ^ 2 = z ^ 4 := by
      rw [show |l * z| ^ 4 = (|l * z| ^ 2) ^ 2 by ring, sq_abs, mul_pow, hl2]; field_simp
    rw [← a3]
    rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at a1
    gcongr; linarith
  refine (X.E_mono fun ω _ => p1 _).trans ?_
  have e2 : (fun ω : X.Ω => 24 * (Real.exp (l * ((X.F e x ω - X.η * x) - (X.F e y ω - X.η * y))) +
      Real.exp (-l * ((X.F e x ω - X.η * x) - (X.F e y ω - X.η * y)))) * q ^ 2) = fun ω => (24 * q ^ 2) *
      (Real.exp (l * ((X.F e x ω - X.η * x) - (X.F e y ω - X.η * y))) +
      Real.exp (-l * ((X.F e x ω - X.η * x) - (X.F e y ω - X.η * y)))) := by funext ω; ring
  rw [e2, X.E_mul, X.E_add]
  have k1 := key l (abs_of_pos hl0); have k2 := key (-l) (by rw [abs_neg, abs_of_pos hl0])
  calc _ ≤ 24 * q ^ 2 * (Real.exp 1 + Real.exp 1) := by gcongr
    _ = _ := by rw [hq]; unfold c4; ring

/-- constant of the maximal deviation -/
noncomputable def cQ (r : ℕ) : ℝ := 16000 * r * c4 r

/-- **Uniform deviation.** -/
theorem dev : ∃ Q : X.Ω → ℝ, (∀ ω, 0 ≤ Q ω) ∧ X.E Q ≤ cQ r * X.τ ^ 2 ∧
    ∀ ω e, ∀ x : ℤ, |x| ≤ X.N → (X.F e x ω - X.η * x) ^ 4 ≤ (1 + X.η * |(x : ℝ)|) ^ 3 * Q ω := by
  have hη := X.η_pos; have hτ := X.τ_pos
  have hc4 : 0 < c4 r := by have := X.r3; unfold c4; positivity
  -- the clamped process, in both directions
  set cl : ℤ → ℤ := fun x => max (-(X.N : ℤ)) (min x X.N) with hcl
  have cl1 : ∀ x : ℤ, |cl x| ≤ X.N := fun x => by rw [abs_le]; simp only [hcl]; omega
  have cl2 : ∀ x : ℤ, |x| ≤ X.N → cl x = x := fun x h => by rw [abs_le] at h; simp only [hcl]; omega
  set g : Fin r → ℤ → X.Ω → ℝ := fun e x ω => X.F e (cl x) ω - X.η * (cl x : ℤ) with hg
  have inc : ∀ e, ∀ x y : ℤ, y < x → X.E (fun ω => (g e x ω - g e y ω) ^ 4) ≤ c4 r * (X.τ * X.η) ^ 2 * ((x : ℝ) - y) ^ 2 := by
    intro e x y hyx
    have h1 : cl y ≤ cl x := by simp only [hcl]; omega
    have h2 : cl x - cl y ≤ x - y := by simp only [hcl]; omega
    rcases h1.eq_or_lt with h3 | h3
    · simp only [hg, h3, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, X.E_const]; positivity
    · refine (X.incr4 e (cl1 x) (cl1 y) h3).trans ?_
      have h4 : ((cl x : ℤ) : ℝ) - (cl y : ℤ) ≤ x - y := by exact_mod_cast h2
      have h5 : (0 : ℝ) ≤ ((cl x : ℤ) : ℝ) - (cl y : ℤ) := sub_nonneg.2 (by exact_mod_cast h1)
      gcongr
  have inc' : ∀ e, ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ x y : ℤ, X.E (fun ω => (g e (s * x) ω - g e (s * y) ω) ^ 4) ≤
      c4 r * (X.τ * X.η) ^ 2 * ((x : ℝ) - y) ^ 2 := by
    intro e s hs x y
    have flip : ∀ x y : ℤ, X.E (fun ω => (g e x ω - g e y ω) ^ 4) = X.E fun ω => (g e y ω - g e x ω) ^ 4 :=
      fun x y => by congr 1; funext ω; ring
    have all : ∀ x y : ℤ, X.E (fun ω => (g e x ω - g e y ω) ^ 4) ≤ c4 r * (X.τ * X.η) ^ 2 * ((x : ℝ) - y) ^ 2 := by
      intro x y
      rcases lt_trichotomy x y with h | rfl | h
      · rw [flip, show ((x : ℝ) - y) ^ 2 = (y - x) ^ 2 by ring]; exact inc e y x h
      · simp [X.E_const]
      · exact inc e x y h
    refine (all _ _).trans (le_of_eq ?_)
    rcases hs with rfl | rfl <;> push_cast <;> ring
  have ex := fun (i : ℕ) (e : Fin r) (b : Bool) =>
    X.chain4 (inc' e (if b then 1 else -1) (by cases b <;> simp)) (X.e + i) 0
  choose M m0 m1 m2 using ex
  obtain ⟨I, hI⟩ : ∃ I : ℕ, X.η * X.N ≤ 2 ^ I := by
    obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (X.η * X.N) (by norm_num : (1 : ℝ) < 2)
    exact ⟨I, hI.le⟩
  have hη2 : X.η * 2 ^ X.e = 1 := by unfold η; field_simp
  refine ⟨fun ω => ∑ i ∈ range (I + 1), ∑ e, ∑ b, 8 / 8 ^ i * M i e b ω, fun ω => ?_, ?_, fun ω e x hx => ?_⟩
  · exact sum_nonneg fun i _ => sum_nonneg fun e _ => sum_nonneg fun b _ => mul_nonneg (by positivity) (m0 _ _ _ _)
  · simp only [X.E_sum, X.E_mul]
    have h1 : ∀ i ∈ range (I + 1), ∑ e : Fin r, ∑ b : Bool, 8 / 8 ^ i * X.E (M i e b) ≤
        8000 * r * c4 r * X.τ ^ 2 * (1 / 2) ^ i := by
      intro i _
      have h2 : ∀ (e : Fin r) (b : Bool), 8 / 8 ^ i * X.E (M i e b) ≤ 4000 * c4 r * X.τ ^ 2 * (1 / 2) ^ i := by
        intro e b
        refine (mul_le_mul_of_nonneg_left (m2 i e b) (by positivity)).trans (le_of_eq ?_)
        have h3 : (X.η * 2 ^ X.e) ^ 2 = 1 := by rw [hη2]; norm_num
        have h4 : (4 : ℝ) ^ (X.e + i) = (2 ^ X.e) ^ 2 * 4 ^ i := by
          rw [pow_add, ← pow_mul, mul_comm X.e 2, pow_mul]; norm_num
        rw [h4]
        calc _ = 4000 * c4 r * X.τ ^ 2 * (X.η * 2 ^ X.e) ^ 2 * (4 ^ i / 8 ^ i) := by ring
          _ = _ := by rw [h3, ← div_pow]; norm_num
      refine (sum_le_sum fun e _ => sum_le_sum fun b _ => h2 e b).trans (le_of_eq ?_)
      simp; ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 : ∑ i ∈ range (I + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
      have := sum_geometric_two_le (I + 1); exact this
    calc _ ≤ 8000 * r * c4 r * X.τ ^ 2 * 2 := by gcongr
      _ = _ := by unfold cQ; ring
  · -- the scale of `x`
    have hP : ∃ i, X.η * |(x : ℝ)| ≤ 2 ^ i := ⟨I, le_trans (by gcongr; exact_mod_cast hx) hI⟩
    classical
    set i := Nat.find hP with hi
    have i1 : X.η * |(x : ℝ)| ≤ 2 ^ i := Nat.find_spec hP
    have i2 : i ≤ I := Nat.find_min' hP (le_trans (by gcongr; exact_mod_cast hx) hI)
    have i3 : (8 : ℝ) ^ i ≤ 8 * (1 + X.η * |(x : ℝ)|) ^ 3 := by
      have pos : 0 ≤ X.η * |(x : ℝ)| := by positivity
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]; have : 1 ≤ (1 + X.η * |(x : ℝ)|) ^ 3 := one_le_pow₀ (by linarith)
        simp; linarith
      · have h1 := Nat.find_min hP (m := i - 1) (by omega)
        push Not at h1
        have h2 : (8 : ℝ) ^ i = 8 * (2 ^ (i - 1)) ^ 3 := by
          obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [hj, Nat.add_sub_cancel, pow_succ, ← pow_mul, mul_comm j 3, pow_mul]; norm_num [mul_comm]
        rw [h2]; gcongr; linarith
    have i4 : |x| ≤ 2 ^ (X.e + i) := by
      have : |(x : ℝ)| ≤ 2 ^ (X.e + i) := by
        rw [pow_add]
        calc |(x : ℝ)| = 2 ^ X.e * (X.η * |(x : ℝ)|) := by rw [← mul_assoc, mul_comm _ X.η, hη2, one_mul]
          _ ≤ _ := by gcongr
      exact_mod_cast this
    have h0 : g e 0 ω = 0 := by
      have : cl 0 = 0 := cl2 0 (by simp)
      simp only [hg, this, F]; simp [jump]
    have i5 : (X.F e x ω - X.η * x) ^ 4 ≤ M i e (decide (0 ≤ x)) ω := by
      have := m1 i e (decide (0 ≤ x)) ω |x| (abs_nonneg _) i4
      have e1 : (if decide (0 ≤ x) = true then 1 else -1) * (0 + |x|) = x := by
        by_cases h : 0 ≤ x
        · simp [h]
        · simp [h, abs_of_neg (not_le.1 h)]
      rw [e1, mul_zero, h0, sub_zero] at this
      simpa only [hg, cl2 x hx] using this
    refine i5.trans ?_
    have i6 : 8 / 8 ^ i * M i e (decide (0 ≤ x)) ω ≤ ∑ i ∈ range (I + 1), ∑ e, ∑ b, 8 / 8 ^ i * M i e b ω := by
      have nn : ∀ i e b, 0 ≤ 8 / 8 ^ i * M i e b ω := fun i e b => mul_nonneg (by positivity) (m0 _ _ _ _)
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ e, ∑ b, 8 / 8 ^ i * M i e b ω)
        (fun i _ => sum_nonneg fun e _ => sum_nonneg fun b _ => nn i e b) (mem_range.2 (by omega : i < I + 1)))
      refine le_trans ?_ (single_le_sum (f := fun e => ∑ b, 8 / 8 ^ i * M i e b ω) (fun e _ => sum_nonneg fun b _ => nn i e b) (mem_univ e))
      exact single_le_sum (f := fun b => 8 / 8 ^ i * M i e b ω) (fun b _ => nn i e b) (mem_univ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left i6 (by positivity))
    have i7 := m0 i e (decide (0 ≤ x)) ω
    rw [← mul_assoc]
    refine le_mul_of_one_le_left i7 ?_
    rw [← mul_div_assoc, one_le_div (by positivity)]; linarith

end World
end Packets
