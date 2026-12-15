module

public import BollobasScott.RankFourFull.Comparison

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

variable {f : State ι → ℝ} {z : ℝ}

theorem Stationary.contraction (h : Stationary l B u μ)
    (jp : ∀ i s, 0 < jump l B u i s) (hz : 0 < z) (eq : Solves l B u z f) :
    z * mean μ (fun s => u s * f s) ≤ moment μ u := by
  have row (s) : 2 * f s * gen l B u f s ≤ gen l B u (fun t => f t ^ 2) s := by
    simp only [gen,mul_sum]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (jp i s).le (sq_nonneg (f (flip i s) - f s))]
  have pay : z * mean μ (fun s => u s * f s) ≤
      moment μ u + z/2 * mean μ (gen l B u (fun t => f t ^ 2)) := by
    simp only [mean,moment,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have a : z * (u s * f s) ≤ u s^2 + z/2 * gen l B u (fun t => f t^2) s := by
      linarith only [mul_le_mul_of_nonneg_left (row s) hz.le,
        congrArg (fun v => z*f s*v) (eq s),sq_nonneg (u s-z*f s)]
    linarith only [mul_le_mul_of_nonneg_left a (h.nn s)]
  rwa [h.invariant,mul_zero,add_zero] at pay

theorem gen_spin_mul (l B : ι → ℝ) (u f : State ι → ℝ) (i : ι) (s : State ι) :
    gen l B u (fun t => spin i t * f t) s =
      spin i s * gen l B u f s - 2 * jump l B u i s * spin i s * f (flip i s) := by
  rw [eq_sub_iff_add_eq]
  have e : 2 * jump l B u i s * spin i s * f (flip i s) =
      ∑ j, if j = i then 2 * jump l B u j s * spin i s * f (flip j s) else 0 := by simp
  rw [e]
  simp only [gen,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : j = i
  · subst j; rw [flip_spin,ite_eq_left rfl]; ring
  rw [other (Ne.symm a),ite_eq_right a]
  ring

theorem Stationary.cov_identity (h : Stationary l B u μ) (eq : Solves l B u (l i) f) :
    cov μ u i = -l i*B i*mean μ (fun s => u s * f s) +
      mean μ (fun s => 4 * jump l B u i s * deriv i f s) := by
  rw [← sub_zero (cov μ u i),← h.invariant (fun t => -(spin i t * f t))]
  simp only [cov,mean,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have neg : gen l B u (fun t => -(spin i t*f t)) s =
      -gen l B u (fun t => spin i t*f t) s := by
    simp only [gen,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [neg,gen_spin_mul]
  unfold deriv jump
  linarith only [congrArg (fun v => μ s * spin i s * v) (eq s),
    congrArg (fun v => μ s * l i * B i * u s * f s * v) (spin_sq i s)]

theorem Stationary.resolvent_floor (h : Stationary l B u μ)
    (hl : ∀ i, 0 < l i) (hb : ∀ i, 1 ≤ B i ∧ B i ≤ 2)
    (small : ∀ s, |u s| ≤ 237/500) (mono : ∀ i s, 0 ≤ deriv i u s)
    (eq : Solves l B u (l i) f) :
    -l i*B i*mean μ (fun s => u s * f s) ≤ cov μ u i := by
  rw [h.cov_identity eq]
  refine le_add_of_nonneg_right (sum_nonneg fun s _ => mul_nonneg (h.nn s) ?_)
  have w : 0 < jump l B u i s :=
    positive_jump (l := l) (B := B) (u := u) (i := i) (s := s) (hl i) (hb i) (small s)
  exact mul_nonneg (by positivity) (eq.increasing (hl i) hl hb small mono i s)

theorem Fixed.floor (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s) (i : ι) :
    -moment μ u ≤ cov μ u i := by
  have hl (j : ι) : 0 < rates (score μ u) j := (bounds _).1
  have hb (j : ι) : 1 ≤ biases (score μ u) j ∧ biases (score μ u) j ≤ 2 :=
    (bounds _).2.2
  obtain ⟨g,eq⟩ := exists_solution h.jump_pos h.bound (hl i)
  have a := h.resolvent_floor hl hb h.bound mono (i := i) eq
  have b := h.contraction h.jump_pos (hl i) eq
  apply raw_floor h.pos
  change -biases (score μ u) i * _ ≤ _
  linarith only [a,mul_le_mul_of_nonneg_left b
    (show 0 ≤ biases (score μ u) i by linarith [(hb i).1])]

theorem pair_comm (μ : State ι → ℝ) (i j : ι) : pair μ i j = pair μ j i := by
  unfold pair mean
  exact sum_congr rfl fun _ _ => by ring

theorem Fixed.double (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (ij : i ≠ j) :
    pair μ i j ≤ moment μ u ∧ pair μ i j + cov μ u i + cov μ u j ≤ 16/5 * moment μ u := by
  rcases le_total (cov μ u j) (cov μ u i) with o|o
  · exact (h.moments ij).double h.pos o (h.floor mono j) le_rfl
  rw [pair_comm μ i j,add_right_comm]
  exact (h.moments ij.symm).double h.pos o (h.floor mono i) le_rfl

def tripleBias (μ u : State ι → ℝ) (i j k : ι) :=
  max (bias (score μ u i)) (max (bias (score μ u j)) (bias (score μ u k)))

def linearCost (μ u : State ι → ℝ) (i j k : ι) :=
  pair μ i j + pair μ i k + pair μ j k + (cov μ u i + cov μ u j + cov μ u k)

/-- No sorting hypothesis is exposed to the mixed-polynomial calculation. -/
theorem Fixed.cubic (h : Fixed u μ) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    linearCost μ u i j k + 8/5 * tripleBias μ u i j k * moment μ u ≤ 8/5 * moment μ u := by
  let P := fun a b c => linearCost μ u a b c + 8/5 * tripleBias μ u a b c * moment μ u ≤
    8/5 * moment μ u
  have swap (a b c) : P b a c → P a b c := by
    unfold P linearCost tripleBias
    rw [pair_comm μ b a, max_left_comm (bias (score μ u b))]
    intro z; linarith only [z]
  have last (a b c) : P a c b → P a b c := by
    unfold P linearCost tripleBias
    rw [pair_comm μ c b, max_comm (bias (score μ u c))]
    intro z; linarith only [z]
  have sorted {a b c} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (x : cov μ u b ≤ cov μ u a) (y : cov μ u c ≤ cov μ u b) : P a b c :=
    (h.moments ab).cubic (h.moments ac) (h.moments bc) h.pos x y
  rcases le_total (cov μ u j) (cov μ u i) with a|a
  · rcases le_total (cov μ u k) (cov μ u j) with b|b
    · exact sorted ij ik jk a b
    apply last
    rcases le_total (cov μ u k) (cov μ u i) with c|c
    · exact sorted ik ij jk.symm c b
    exact swap _ _ _ (sorted ik.symm jk.symm ij c a)
  apply swap
  rcases le_total (cov μ u k) (cov μ u i) with b|b
  · exact sorted ij.symm jk ik a b
  apply last
  rcases le_total (cov μ u k) (cov μ u j) with c|c
  · exact sorted jk ij.symm ik.symm c b
  exact swap _ _ _ (sorted jk.symm ik.symm ij.symm c a)

end
end BollobasScott.RankFour.Full
