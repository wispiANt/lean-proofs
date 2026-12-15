module

public import BollobasScott.RankFourFull.Budget
public import BollobasScott.RankFourFull.Covariance

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l B : ι → ℝ} {u μ : State ι → ℝ} {i j k : ι}

def energyWeight (i j : ι) (s : State ι) : ℝ :=
  if spin i s = spin j s then 7/10 else 47/100

def energyCharge (i j : ι) (s : State ι) : ℝ :=
  if spin i s = spin j s then 6 else 16/5

def correction (i j : ι) (s : State ι) : ℝ :=
  let h := energyWeight i j s
  if spin i s = spin j s then 737/500*h*(1-h/(47/100)) else h*(1-h/(7/10))

omit [Fintype ι] [DecidableEq ι] in
theorem energy_pos (i j : ι) (s : State ι) : 0 < energyWeight i j s := by
  unfold energyWeight; split <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
private theorem per_state (i j : ι) (s : State ι) (g t : ℝ) :
    197/53 * ((1+2*energyWeight i j s)*g*t -
      (2*energyWeight i j s + correction i j s)*g^2) ≤ energyCharge i j s * t^2 := by
  apply CubicBudget.pairEnergy
  by_cases h : spin i s = spin j s <;> simp [energyWeight,correction,energyCharge,h]

private theorem two_jumps (ij : i ≠ j) (hl : l i = 1) (hm : l j = 1)
    (bi : B i = 1) (bj : B j = 1) (s : State ι) (cap : |u s| ≤ 237/500) :
    correction i j s ≤ ∑ k, jump l B u k s *
      (energyWeight i j s * (1-energyWeight i j s / energyWeight i j (flip k s))) := by
  rw [← sum_subset (show ({i,j} : Finset ι) ⊆ univ from subset_univ _)
    (fun k _ hk => by
      simp only [mem_insert,mem_singleton,not_or] at hk
      have e : energyWeight i j (flip k s) = energyWeight i j s := by
        simp [energyWeight,other (Ne.symm hk.1),other (Ne.symm hk.2)]
      rw [e,div_self (energy_pos i j s).ne']; ring),
    sum_insert (by simpa using ij : i ∉ ({j} : Finset ι)),sum_singleton]
  simp only [correction,energyWeight,flip_spin,other ij,other ij.symm,jump,hl,hm,bi,bj]
  unfold spin
  by_cases a : s i = 0 <;> by_cases b : s j = 0 <;> norm_num [a,b] <;> linarith [(abs_le.mp cap).1,(abs_le.mp cap).2]

private theorem row_energy (ij : i ≠ j) (hl : l i = 1) (hm : l j = 1)
    (bi : B i = 1) (bj : B j = 1) (s : State ι) (cap : |u s| ≤ 237/500)
    (jp : ∀ k, 0 < jump l B u k s) (g : State ι → ℝ) :
    2*energyWeight i j s*g s * gen l B u g s + correction i j s * g s^2 ≤
      gen l B u (fun t => energyWeight i j t * g t^2) s := by
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (two_jumps ij hl hm bi bj s cap) (sq_nonneg _)))
  simp only [gen,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have e := CubicBudget.jump (a := energyWeight i j s) (x := g s) (y := g (flip k s))
    (energy_pos i j (flip k s))
  linarith only [mul_le_mul_of_nonneg_left e (jp k).le]

theorem Stationary.energy (h : Stationary l B u μ) (ij : i ≠ j)
    (hl : l i = 1) (hm : l j = 1) (bi : B i = 1) (bj : B j = 1)
    (cap : ∀ s, |u s| ≤ 237/500) (jp : ∀ k s, 0 < jump l B u k s)
    {g : State ι → ℝ} (eq : Solves l B u 1 g) :
    197/53 * mean μ (fun s => u s * g s) ≤
      mean μ (fun s => energyCharge i j s * u s^2) := by
  let F := fun s => energyWeight i j s * g s^2
  have row (s) : 197/53 * (u s * g s) ≤ energyCharge i j s * u s^2 + 197/53*gen l B u F s := by
    have a := row_energy ij hl hm bi bj s (cap s) (fun k => jp k s) g
    unfold F
    linarith only [per_state i j s (g s) (u s),a,
      congrArg (fun y => energyWeight i j s * g s * y) (eq s)]
  rw [← add_zero (mean μ (fun s => energyCharge i j s * u s^2)),← mul_zero (197/53 : ℝ),
      ← h.invariant F]
  simp only [mean,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (row s) (h.nn s)]

/-- The (2 hubs, 2 ordinary, 1 fast) correction. All covariances,
jump intensities and averages are taken under the same finite law. -/
theorem Fixed.exceptional (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (ij : i ≠ j) :
    pair μ i j - 72/53*(cov μ u i + cov μ u j) ≤
      mean μ (fun s => energyCharge i j s * u s^2) := by
  have direct (a : -moment μ u ≤ cov μ u i + cov μ u j) :
      pair μ i j - 72/53*(cov μ u i + cov μ u j) ≤
        mean μ (fun s => energyCharge i j s * u s^2) := by
    have low : 16/5 * moment μ u ≤ mean μ (fun s => energyCharge i j s * u s^2) := by
      simp only [mean,moment,mul_sum]
      refine sum_le_sum fun s _ => ?_
      have b : 16/5 ≤ energyCharge i j s := by unfold energyCharge; split <;> norm_num
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b
        (sq_nonneg (u s))) (h.nn s)]
    linarith only [a,(h.double mono ij).1,h.pos,low]
  by_cases a : 0 ≤ cov μ u i
  · exact direct (by linarith only [a,h.floor mono j])
  by_cases b : 0 ≤ cov μ u j
  · exact direct (by linarith only [b,h.floor mono i])
  obtain ⟨li,bi,lj,bj,pr⟩ := (h.moments ij).energy h.pos (lt_of_not_ge a) (lt_of_not_ge b)
  let L := rates (score μ u)
  let B := biases (score μ u)
  change L i = 1 at li
  change L j = 1 at lj
  change B i = 1 at bi
  change B j = 1 at bj
  have lp (k) : 0 < L k := (bounds _).1
  have bp (k) : 1 ≤ B k ∧ B k ≤ 2 := (bounds _).2.2
  obtain ⟨g,hg⟩ := exists_solution h.jump_pos h.bound (show (0:ℝ) < 1 by norm_num)
  have en := h.energy ij li lj bi bj h.bound h.jump_pos hg
  have fl (k) (w : L k = 1) (p : B k = 1) :
      -mean μ (fun s => u s * g s) ≤ cov μ u k := by
    have x : Solves L B u (L k) g := by rw [w]; exact hg
    have y := h.resolvent_floor lp bp h.bound mono (i := k) x
    change -L k * B k * _ ≤ _ at y
    simpa only [w,p,neg_mul,one_mul] using y
  linarith only [en,pr,fl i li bi,fl j lj bj]

end
end BollobasScott.RankFour.Full
