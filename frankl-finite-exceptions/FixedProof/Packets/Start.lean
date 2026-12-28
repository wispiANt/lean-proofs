module

public import FixedProof.Packets.Path

@[expose] public section

/-!
# A random start changes the means of a cutoff by `O(τ)`

`X.T B j x` is the cutoff of the test `B j` on row `j` with the start `x`. The start `H` is random, but `{H ≥ s}` depends
only on an observation that does not see row `i` and leaves a second row free.
-/

open Finset LastTools

namespace Packets
namespace World
variable {r : ℕ} [NeZero r] (X : World r)

/-- length of the lower part of the window -/
def B : ℕ := (r - 1) * X.L

/-- cutoff of the test `D` on row `j` with the start `x` -/
def T (D : Finset (X.ι → Fin r)) (j : Fin r) (x : ℤ) (ω : X.Ω) : ℤ :=
  cnt X.B X.L fun u => X.Y j x (x + u) ω ∈ D

/-- the window -/
abbrev win : Finset ℤ := Ioc (-(X.B : ℤ)) X.L

lemma T_eq (D : Finset (X.ι → Fin r)) (j : Fin r) (x : ℤ) (ω : X.Ω) :
    (X.T D j x ω : ℝ) = ∑ u ∈ X.win, X.bet D u (X.Y j x (x + u) ω) := cnt_eq_sum

lemma B_ge : X.L ≤ X.B := Nat.le_mul_of_pos_left _ (by have := X.hr; omega)

lemma B_N : (r - 1) * X.B ≤ X.N := by
  unfold B N; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))

variable {X} {ϑ : ℝ} {D : Finset (X.ι → Fin r)}

lemma Test.T_sq (h : X.Test ϑ D) (j : Fin r) (x : ℤ) {ω : X.Ω} (hω : X.Good ω) :
    (X.T D j x ω : ℝ) ^ 2 = ∑ u ∈ X.win, (2 * u - 1) * X.bet D u (X.Y j x (x + u) ω) :=
  cnt_sq fun _ _ hu => h.mono _ _ fun p => rd_right X.η_pos X.r2 (hω p) j x (by omega)

/-- norm bound of `bet` -/
lemma Test.norm (h : X.Test ϑ D) (i : Fin r) {x y u : ℤ} (hx : |x| ≤ X.N) (hy : |y| ≤ X.N) (hu : y - x = u) :
    √(X.E fun ω => X.bet D u (X.Y i x y ω) ^ 2) ≤ √cW * w (X.η * u) ^ 2 := by
  subst hu
  rw [Real.sqrt_le_iff]
  have hw := w_pos (X.η * ((y - x : ℤ) : ℝ))
  refine ⟨by positivity, (h.tail i hx hy).trans ?_⟩
  rw [mul_pow, Real.sq_sqrt cW_pos.le, ← pow_mul]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (w_pos _).le (w_le_one _) (by norm_num)) cW_pos.le

/-- a random start -/
structure Rand (X : World r) (S : Finset (Fin r)) (z : ℤ → Fin r → ℤ) (Ed : Finset (Fin r)) (i l : Fin r) (M : ℕ)
    (H : X.Ω → ℤ) (θ : X.Ω → ℝ) (F : ℤ → X.Ω → ℝ) (Q : ℝ) : Prop where
  obs : ∀ s, Obs S (z s) Ed i l
  hM : M + X.B ≤ X.N
  hH : ∀ ω, |H ω| ≤ M
  dep : ∀ s, X.Dep S (z s) Ed (F s)
  eq : ∀ s ω, X.Good ω → F s ω = θ ω * (ind (s ≤ H ω) - ind (s ≤ 0))
  Q0 : 0 ≤ Q
  norm : ∀ s : ℤ, |s| ≤ M → √(X.E fun ω => F s ω ^ 2) ≤ Q * w (X.η * s) ^ 2

/-- constant of the random start -/
noncomputable def cS (r : ℕ) : ℝ := 200 * cC r * √cW

lemma cS_pos : 0 < cS r := by have := cC_pos (r := r); have := cW_pos; unfold cS; positivity

variable {S : Finset (Fin r)} {z : ℤ → Fin r → ℤ} {Ed : Finset (Fin r)} {i l : Fin r} {M : ℕ}
    {H : X.Ω → ℤ} {θ : X.Ω → ℝ} {F : ℤ → X.Ω → ℝ} {Q : ℝ}

lemma abs_win {u : ℤ} (hu : u ∈ X.win) : |u| ≤ X.B := by
  have := X.B_ge; rw [mem_Ioc] at hu; rw [abs_le]; omega

/-- one step of the start -/
lemma Rand.step (R : X.Rand S z Ed i l M H θ F Q) (h : X.Test ϑ D) {s u : ℤ} (hs : |s| ≤ M) {x x' : ℤ} (hx : |x| ≤ M)
    (hx' : |x'| ≤ M) (hu : u ∈ X.win) {W : X.Ω → ℝ} (hW : W = 1 ∨ ∃ m, W = X.V0 m) :
    |X.E fun ω => W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) *
        (X.bet D u (X.Y i x' (x' + u) ω) - X.bet D u (X.Y i x (x + u) ω)))| ≤
      cC r * (X.τ * X.η * (2 * |x - x'| : ℤ)) * ((Q * w (X.η * s) ^ 2) * (√cW * w (X.η * u) ^ 2)) := by
  have hN := R.hM; have hu' := abs_win hu
  have b : ∀ {t : ℤ}, |t| ≤ M → |t| ≤ X.N ∧ |t + u| ≤ X.N := fun {t} ht =>
    ⟨by omega, (abs_add_le t u).trans (by omega)⟩
  have key := X.cmpA (R.obs s) (b hx).1 (b hx).2 (b hx').1 (b hx').2 (by ring) (H := (2 * |x - x'| : ℤ))
    (by rw [show x + u - (x' + u) = x - x' by ring, Nat.cast_natAbs]; push_cast; linarith) (R.dep s) (X.bet D u)
  have e : ∀ W : X.Ω → ℝ, (X.E fun ω => W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) *
      (X.bet D u (X.Y i x' (x' + u) ω) - X.bet D u (X.Y i x (x + u) ω)))) =
      X.E fun ω => W ω * (F s ω * (X.bet D u (X.Y i x' (x' + u) ω) - X.bet D u (X.Y i x (x + u) ω))) :=
    fun W => X.E_congr fun ω hω => by rw [R.eq s ω hω]
  rw [e]
  have fin : cC r * (X.τ * X.η * (2 * |x - x'| : ℤ)) * (√(X.E fun ω => F s ω ^ 2) *
      √(X.E fun ω => X.bet D u (X.Y i x (x + u) ω) ^ 2)) ≤
      cC r * (X.τ * X.η * (2 * |x - x'| : ℤ)) * ((Q * w (X.η * s) ^ 2) * (√cW * w (X.η * u) ^ 2)) := by
    have p1 := X.τ_pos; have p2 := X.η_pos; have p3 := cC_pos (r := r)
    have p4 : (0 : ℝ) ≤ (2 * |x - x'| : ℤ) := by exact_mod_cast (by positivity : 0 ≤ 2 * |x - x'|)
    have := R.norm s hs; have := R.Q0
    have := h.norm i (b hx).1 (b hx).2 (u := u) (by ring)
    gcongr
  rcases hW with rfl | ⟨m, rfl⟩
  · simp only [Pi.one_apply, one_mul]; exact key.1.trans fin
  · exact (key.2 m).trans fin

/-- the general random start: `g` is constant or the identity, `k` a weight on the window -/
lemma Rand.main (R : X.Rand S z Ed i l M H θ F Q) (h : X.Test ϑ D) {W : X.Ω → ℝ} (hW : W = 1 ∨ ∃ m, W = X.V0 m)
    {g k : ℤ → ℝ} {G : ℝ} (hG : 0 ≤ G) (hg0 : ∀ s : ℤ, |g s| * w (X.η * s) ≤ G)
    (hg1 : ∀ s : ℤ, |g s - g (s - 1)| * |(s - 1 : ℤ)| * w (X.η * s) ≤ G)
    {P : ℝ} (hk : ∀ u : ℤ, |k u| * w (X.η * u) ≤ P) :
    X.η * |X.E fun ω => W ω * θ ω * (g (H ω) * ∑ u ∈ X.win, k u * (X.bet D u (X.Y i (H ω) (H ω + u) ω) - X.bet D u (X.Y i 0 (0 + u) ω)))|
      ≤ cS r * Q * (G * P) * X.τ := by
  have p1 := X.τ_pos; have p2 := X.η_pos; have p3 := cC_pos (r := r); have p5 := R.Q0
  have p6 : 0 ≤ P := (mul_nonneg (abs_nonneg _) (w_pos _).le).trans (hk 0)
  set β : ℤ → ℤ → X.Ω → ℝ := fun u x ω => X.bet D u (X.Y i x (x + u) ω) with hβ
  set I : Finset ℤ := Ioc (-(M : ℤ)) M with hI
  -- Abel summation
  have e1 : ∀ ω, W ω * θ ω * (g (H ω) * ∑ u ∈ X.win, k u * (β u (H ω) ω - β u 0 ω)) =
      ∑ u ∈ X.win, ∑ s ∈ I, (k u * g s * (W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) * (β u s ω - β u (s - 1) ω))) +
        k u * (g s - g (s - 1)) * (W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) * (β u (s - 1) ω - β u 0 ω)))) := by
    intro ω
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have hH := abs_le.1 (R.hH ω)
    have := tel (fun s => g s * (β u s ω - β u 0 ω)) (A := -M) (B := M) hH.1 hH.2 (by omega) (by omega)
    simp only [sub_self, mul_zero, sub_zero] at this
    calc _ = k u * (W ω * θ ω) * (g (H ω) * (β u (H ω) ω - β u 0 ω)) := by ring
      _ = _ := by rw [← this, mul_sum]; exact sum_congr rfl fun s _ => by ring
  have e2 : (X.E fun ω => W ω * θ ω * (g (H ω) * ∑ u ∈ X.win, k u * (β u (H ω) ω - β u 0 ω))) =
      ∑ u ∈ X.win, ∑ s ∈ I, (k u * g s * (X.E fun ω => W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) * (β u s ω - β u (s - 1) ω))) +
        k u * (g s - g (s - 1)) * (X.E fun ω => W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) * (β u (s - 1) ω - β u 0 ω)))) := by
    simp only [e1, X.E_sum, X.E_add, X.E_mul]
  change X.η * |X.E fun ω => W ω * θ ω * (g (H ω) * ∑ u ∈ X.win, k u * (β u (H ω) ω - β u 0 ω))| ≤ _
  rw [e2]
  have b : ∀ u ∈ X.win, ∀ s ∈ I, |k u * g s * (X.E fun ω => W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) * (β u s ω - β u (s - 1) ω))) +
        k u * (g s - g (s - 1)) * (X.E fun ω => W ω * (θ ω * (ind (s ≤ H ω) - ind (s ≤ 0)) * (β u (s - 1) ω - β u 0 ω)))| ≤
      4 * cC r * √cW * X.τ * Q * (G * P) * X.η * (w (X.η * u) * w (X.η * s)) := by
    intro u hu s hs
    rw [hI, mem_Ioc] at hs
    have a1 : |s| ≤ M := abs_le.2 ⟨by omega, by omega⟩
    have a2 : |s - 1| ≤ M := abs_le.2 ⟨by omega, by omega⟩
    have a3 : |(0 : ℤ)| ≤ M := by simp
    have h1 := R.step h a1 a2 a1 hu hW
    have h2 := R.step h a1 a3 a2 hu hW
    simp only [sub_sub_cancel_left, abs_neg, abs_one, zero_sub] at h1 h2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (k u * g s), abs_mul (k u) (g s), abs_mul (k u * (g s - g (s - 1))), abs_mul (k u) (g s - g (s - 1))]
    have hwu := w_pos (X.η * u); have hws := w_pos (X.η * s)
    have g1 : |k u| * |g s| * (cC r * (X.τ * X.η * (2 * 1 : ℤ)) * ((Q * w (X.η * s) ^ 2) * (√cW * w (X.η * u) ^ 2))) ≤
        2 * cC r * √cW * X.τ * Q * (G * P) * X.η * (w (X.η * u) * w (X.η * s)) := by
      calc _ = 2 * cC r * √cW * X.τ * Q * ((|g s| * w (X.η * s)) * (|k u| * w (X.η * u))) * X.η * (w (X.η * u) * w (X.η * s)) := by
            push_cast; ring
        _ ≤ _ := by have := hg0 s; have := hk u; gcongr
    have g2 : |k u| * |g s - g (s - 1)| * (cC r * (X.τ * X.η * (2 * |s - 1| : ℤ)) * ((Q * w (X.η * s) ^ 2) * (√cW * w (X.η * u) ^ 2))) ≤
        2 * cC r * √cW * X.τ * Q * (G * P) * X.η * (w (X.η * u) * w (X.η * s)) := by
      calc _ = 2 * cC r * √cW * X.τ * Q * ((|g s - g (s - 1)| * |(s - 1 : ℤ)| * w (X.η * s)) * (|k u| * w (X.η * u))) * X.η * (w (X.η * u) * w (X.η * s)) := by
            push_cast; ring
        _ ≤ _ := by have := hg1 s; have := hk u; gcongr
    have c1 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |k u| * |g s|)).trans g1
    have c2 := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |k u| * |g s - g (s - 1)|)).trans g2
    linarith
  have c1 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => b u hu s hs))
  refine (mul_le_mul_of_nonneg_left c1 p2.le).trans ?_
  have c2 : X.η * ∑ u ∈ X.win, ∑ s ∈ I, 4 * cC r * √cW * X.τ * Q * (G * P) * X.η * (w (X.η * u) * w (X.η * s)) =
      4 * cC r * √cW * X.τ * Q * (G * P) * ((∑ u ∈ X.win, X.η * w (X.η * u)) * ∑ s ∈ I, X.η * w (X.η * s)) := by
    rw [sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [c2]
  have d1 := sum_w p2 X.η_le_one X.win
  have d2 := sum_w p2 X.η_le_one I
  have d3 : 0 ≤ ∑ s ∈ I, X.η * w (X.η * s) := sum_nonneg fun s _ => mul_nonneg p2.le (w_pos _).le
  calc _ ≤ 4 * cC r * √cW * X.τ * Q * (G * P) * (5 * 5) := by gcongr
    _ ≤ _ := by
        unfold cS
        have : 0 ≤ cC r * √cW * Q * (G * P) * X.τ := by positivity
        nlinarith

lemma T_sub (x x' : ℤ) (ω : X.Ω) : (X.T D i x ω : ℝ) - X.T D i x' ω =
    ∑ u ∈ X.win, 1 * (X.bet D u (X.Y i x (x + u) ω) - X.bet D u (X.Y i x' (x' + u) ω)) := by
  rw [T_eq, T_eq, ← sum_sub_distrib]; simp

/-- first moment, also with the score of a row -/
theorem Rand.mean (R : X.Rand S z Ed i l M H θ F Q) (h : X.Test ϑ D) {W : X.Ω → ℝ} (hW : W = 1 ∨ ∃ m, W = X.V0 m) :
    X.η * |X.E fun ω => W ω * θ ω * ((X.T D i (H ω) ω : ℝ) - X.T D i 0 ω)| ≤ cS r * Q * X.τ := by
  have := R.main h hW (g := fun _ => 1) (k := fun _ => 1) (G := 1) (P := 1) zero_le_one (fun s => by simpa using w_le_one _)
    (fun s => by simp) (fun s => by simpa using w_le_one _)
  simp only [one_mul, mul_one, T_sub] at this ⊢; exact this

lemma two_mul_w (s : ℤ) : |2 * (s : ℝ) - 1| * w (X.η * s) ≤ 3 / X.η := by
  have h0 := X.η_pos
  rw [le_div_iff₀ h0]
  have h1 := abs_mul_w (X.η * s); have h2 := w_le_one (X.η * s); have h3 := w_pos (X.η * s)
  have h4 : |2 * (s : ℝ) - 1| ≤ 2 * |(s : ℝ)| + 1 := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul]; norm_num
  rw [abs_mul, abs_of_pos h0] at h1
  calc |2 * (s : ℝ) - 1| * w (X.η * s) * X.η ≤ (2 * |(s : ℝ)| + 1) * w (X.η * s) * X.η := by gcongr
    _ = 2 * (X.η * |(s : ℝ)| * w (X.η * s)) + X.η * w (X.η * s) := by ring
    _ ≤ 2 * 1 + 1 * 1 := by have := X.η_le_one; gcongr
    _ = 3 := by norm_num

/-- second moment -/
theorem Rand.sq (R : X.Rand S z Ed i l M H θ F Q) (h : X.Test ϑ D) :
    X.η ^ 2 * |X.E fun ω => θ ω * ((X.T D i (H ω) ω : ℝ) ^ 2 - (X.T D i 0 ω : ℝ) ^ 2)| ≤ 3 * cS r * Q * X.τ := by
  have h0 := X.η_pos
  have := R.main h (W := 1) (Or.inl rfl) (g := fun _ => 1) (k := fun u => 2 * u - 1) (G := 1) (P := 3 / X.η) zero_le_one
    (fun s => by simpa using w_le_one _) (fun s => by simp) two_mul_w
  simp only [one_mul, Pi.one_apply] at this
  have e : (X.E fun ω => θ ω * ((X.T D i (H ω) ω : ℝ) ^ 2 - (X.T D i 0 ω : ℝ) ^ 2)) = X.E fun ω => θ ω *
      ∑ u ∈ X.win, (2 * u - 1) * (X.bet D u (X.Y i (H ω) (H ω + u) ω) - X.bet D u (X.Y i 0 (0 + u) ω)) :=
    X.E_congr fun ω hω => by
      rw [h.T_sq _ _ hω, h.T_sq _ _ hω, ← sum_sub_distrib]; simp only [mul_sub]
  rw [e]
  calc _ = X.η * (X.η * _) := by rw [pow_two, mul_assoc]
    _ ≤ X.η * _ := mul_le_mul_of_nonneg_left this h0.le
    _ = _ := by field_simp

/-- mixed moment with the start -/
theorem Rand.mix (R : X.Rand S z Ed i l M H θ F Q) (h : X.Test ϑ D) :
    X.η ^ 2 * |X.E fun ω => θ ω * (H ω * ((X.T D i (H ω) ω : ℝ) - X.T D i 0 ω))| ≤ 3 * cS r * Q * X.τ := by
  have h0 := X.η_pos
  have q : ∀ s : ℤ, |(s : ℝ)| * w (X.η * s) ≤ 3 / X.η := fun s => by
    rw [le_div_iff₀ h0]
    have h1 := abs_mul_w (X.η * s)
    rw [abs_mul, abs_of_pos h0] at h1; nlinarith
  have := R.main h (W := 1) (Or.inl rfl) (g := fun s => s) (k := fun _ => 1) (G := 3 / X.η) (P := 1) (by positivity)
    q (fun s => by
      push_cast
      rw [show (s : ℝ) - (s - 1) = 1 by ring, abs_one, one_mul]
      rw [le_div_iff₀ h0]
      have h1 := abs_mul_w (X.η * s); have h2 := w_le_one (X.η * s); have h3 := w_pos (X.η * s)
      rw [abs_mul, abs_of_pos h0] at h1
      have h4 : |(s : ℝ) - 1| ≤ |(s : ℝ)| + 1 := by simpa using abs_sub (s : ℝ) 1
      calc |(s : ℝ) - 1| * w (X.η * s) * X.η ≤ (|(s : ℝ)| + 1) * w (X.η * s) * X.η := by gcongr
        _ = X.η * |(s : ℝ)| * w (X.η * s) + X.η * w (X.η * s) := by ring
        _ ≤ 1 + 1 * 1 := by have := X.η_le_one; gcongr
        _ ≤ 3 := by norm_num)
    (fun s => by simpa using w_le_one _)
  simp only [one_mul, Pi.one_apply] at this
  have e : ∀ ω, (∑ u ∈ X.win, (X.bet D u (X.Y i (H ω) (H ω + u) ω) - X.bet D u (X.Y i 0 (0 + u) ω))) =
      (X.T D i (H ω) ω : ℝ) - X.T D i 0 ω := fun ω => by rw [T_sub]; simp only [one_mul]
  simp only [e] at this
  calc _ = X.η * (X.η * _) := by rw [pow_two, mul_assoc]
    _ ≤ X.η * _ := mul_le_mul_of_nonneg_left this h0.le
    _ = _ := by field_simp

end World
end Packets
