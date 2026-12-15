module

public import BollobasScott.RankFourFull.Resolvent

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

private def neg (a : ℝ) := max 0 (-a)

private lemma nn (a : ℝ) : 0 ≤ neg a := le_max_left _ _
private lemma ge (a : ℝ) : -a ≤ neg a := le_max_right _ _

/-- A coordinate of the coupled system. The off-diagonal terms are a
positive functional, so truncating to negative parts gives a subsolution. -/
private lemma truncate {x z a c y b : ℝ} (hc : 0 ≤ c)
    (hy : 0 ≤ y) (hb : -b ≤ y) (e : z*x = c + b - a*x) :
    z * neg x ≤ y - a * neg x := by
  rcases le_total 0 x with h|h
  · rw [neg,max_eq_left (by linarith : -x ≤ 0)]
    linarith
  rw [neg,max_eq_right (by linarith : 0 ≤ -x)]
  linarith

private theorem neg_gradient {z : ℝ} {f : State ι → ℝ}
    (jump_pos : ∀ i s, 0 < jump l B u i s)
    (mono : ∀ i s, 0 ≤ deriv i u s) (eq : Solves l B u z f)
    (i : ι) (s : State ι) :
    z * neg (deriv i f s) ≤ gen l B u (fun t => neg (deriv i f t)) s -
      (l i * neg (deriv i f s) - deriv i u s * neg (remainder l B f (flip i s))) := by
  let F (g : State ι → ℝ) (x : ℝ) :=
    (∑ j, jump l B u j s * g (flip j s)) + deriv i u s * x
  have a : 0 ≤ F (fun t => neg (deriv i f t)) (neg (remainder l B f (flip i s))) :=
    add_nonneg (sum_nonneg fun j _ => mul_nonneg (jump_pos j s).le (nn _))
      (mul_nonneg (mono i s) (nn _))
  have b : -F (deriv i f) (remainder l B f (flip i s)) ≤
      F (fun t => neg (deriv i f t)) (neg (remainder l B f (flip i s))) := by
    unfold F
    rw [neg_add,← sum_neg_distrib,← mul_neg]
    apply add_le_add _ (mul_le_mul_of_nonneg_left (ge _) (mono i s))
    refine sum_le_sum fun j _ => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (ge _) (jump_pos j s).le
  have step := eq.diff i s
  simp only [gen,mul_sub,sum_sub_distrib,← sum_mul] at step ⊢
  have m := truncate (z := z) (a := (∑ j, jump l B u j s) + l i) le_rfl a b
    (x := deriv i f s) (by unfold F; linarith only [step])
  unfold F at m
  linarith only [m]

private theorem neg_rem {z : ℝ} {f : State ι → ℝ} (hz : 0 < z)
    (hl : ∀ i, 0 < l i) (hb : ∀ i, 1 ≤ B i ∧ B i ≤ 2)
    (small : ∀ s, |u s| ≤ 237/500) (eq : Solves l B u z f)
    (s : State ι) :
    z * neg (remainder l B f s) ≤ gen l B u (fun t => neg (remainder l B f t)) s +
      ∑ i, l i * B i * (l i * neg (deriv i f s) -
        deriv i u s * neg (remainder l B f (flip i s))) := by
  let F (p : ι → ℝ) (g : State ι → ℝ) :=
    ∑ i, ((jump l B u i s - l i * B i * deriv i u s) * g (flip i s) +
      l i * B i * l i * p i)
  have pos (i : ι) : 0 ≤ jump l B u i s - l i * B i * deriv i u s := by
    unfold jump
    unfold deriv
    -- The coefficient uses the sign at s with the feedback at the flipped state.
    have hh := abs_le.mp (small (flip i s))
    have w : -(237/500) ≤ spin i s * u (flip i s) := by
      unfold spin; split <;> linarith
    have b0 : 0 ≤ B i := by linarith [(hb i).1]
    have m : 0 ≤ 1 + B i * spin i s * u (flip i s) := by
      linarith only [mul_le_mul_of_nonneg_left w b0,(hb i).2]
    linarith only [mul_nonneg (hl i).le m]
  have co (i : ι) : 0 ≤ l i * B i * l i :=
    mul_nonneg (mul_nonneg (hl i).le (by linarith [(hb i).1])) (hl i).le
  have a : 0 ≤ F (fun i => neg (deriv i f s)) (fun t => neg (remainder l B f t)) :=
    sum_nonneg fun i _ => add_nonneg (mul_nonneg (pos i) (nn _)) (mul_nonneg (co i) (nn _))
  have b : -F (fun i => deriv i f s) (remainder l B f) ≤
      F (fun i => neg (deriv i f s)) (fun t => neg (remainder l B f t)) := by
    unfold F
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [neg_add,← mul_neg,← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ge _) (pos i))
      (mul_le_mul_of_nonneg_left (ge _) (co i))
  have splitF (p : ι → ℝ) (g : State ι → ℝ) :
      F p g - (∑ i, jump l B u i s) * g s =
      gen l B u g s + ∑ i, l i * B i * (l i * p i - deriv i u s * g (flip i s)) := by
    simp only [F,gen,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [← splitF (fun i => neg (deriv i f s)) (fun t => neg (remainder l B f t))]
  apply truncate hz.le a b
  linarith only [eq.rem s,splitF (fun i => deriv i f s) (remainder l B f)]

/-- The coupled inequalities cancel at a maximum of the weighted sum of
negative parts. This works even without a chosen invariant measure. -/
theorem Solves.increasing {z : ℝ} {f : State ι → ℝ} (eq : Solves l B u z f)
    (hz : 0 < z) (hl : ∀ i, 0 < l i) (hb : ∀ i, 1 ≤ B i ∧ B i ≤ 2)
    (small : ∀ s, |u s| ≤ 237/500) (mono : ∀ i s, 0 ≤ deriv i u s) :
    ∀ i s, 0 ≤ deriv i f s := by
  let P := fun i s => neg (deriv i f s)
  let H := fun s => neg (remainder l B f s)
  let w := fun i => l i * B i
  let G := fun s => ∑ i, w i * P i s
  let F := fun s => H s + G s
  have wp (i) : 0 < w i := mul_pos (hl i) (by linarith [(hb i).1])
  have jp (i s) : 0 < jump l B u i s :=
    positive_jump (l := l) (B := B) (u := u) (i := i) (s := s) (hl i) (hb i) (small s)
  have step (s) : z * F s ≤ gen l B u F s := by
    have eqG : gen l B u G s = ∑ i, w i * gen l B u (P i) s := gen_sum l B u w P s
    have eqF : gen l B u F s = gen l B u H s + gen l B u G s := by
      simp only [gen,F,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    let A := fun i => l i * P i s - deriv i u s * H (flip i s)
    have b : z * G s ≤ gen l B u G s - ∑ i, w i * A i := by
      rw [eqG]
      unfold G
      rw [mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm,← mul_sub]
      exact mul_le_mul_of_nonneg_left (neg_gradient jp mono eq i s) (wp i).le
    have c : z * H s ≤ gen l B u H s + ∑ i, w i * A i := neg_rem hz hl hb small eq s
    rw [eqF]
    change z*(H s + G s) ≤ _
    linarith only [b,c]
  obtain ⟨t,_,ht⟩ := exists_max_image univ F univ_nonempty
  have upper : gen l B u F t ≤ 0 := sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (jp i t).le (sub_nonpos.mpr (ht _ (mem_univ _)))
  have nonpos : F t ≤ 0 := nonpos_of_mul_nonpos_right ((step t).trans upper) hz
  intro i s
  have m : w i * P i s ≤ G s :=
    single_le_sum (f := fun j => w j * P j s)
      (fun j _ => mul_nonneg (wp j).le (nn _)) (mem_univ i)
  have a : H s + G s ≤ 0 := (ht s (mem_univ s)).trans nonpos
  have n : P i s ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [m,a,show 0 ≤ H s from nn _]) (wp i)
  exact neg_nonpos.mp ((ge _).trans n)

end
end BollobasScott.RankFour.Full
