module
public import Critical.TripleSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.TwoRow Critical.Cert CrossMany
namespace Critical.Obstruction
variable {r k n a d : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

private theorem central_scalar {u z f b s : ℝ} (a : u ∈ Set.Icc (0:ℝ) 1)
    (c : z ∈ Set.Icc (0:ℝ) 1) (d : 0 ≤ f) (e : 0 < s) (l : s ≤ 1/8)
    (w : 1/4-s ≤ b) (p : 4*b*(1+f)+(u-z)^2 ≤ (u+z)^2)
    (h : u+z-1 ≤ 1/100*(s+f)) :
    1-4*s ≤ u+z ∧ f ≤ 10*s ∧ (u-1/2)^2 ≤ 10*s := by
  have B : 1/8 ≤ b := by linarith
  have q : 1-4*s+f/2+(u-z)^2 ≤ (u+z)^2 := by linarith only [p,w,mul_le_mul_of_nonneg_right B d]
  have r : 0 ≤ u+z := add_nonneg a.1 c.1
  have t : u+z ≤ 2 := by linarith [a.2,c.2]
  have g : (u+z)^2 ≤ 1+3/100*(s+f) := by
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ u+z+1 by linarith),
      mul_le_mul_of_nonneg_right t (add_nonneg e.le d)]
  have j : f ≤ 10*s := by linarith only [g,q,sq_nonneg (u-z),e]
  have y : 1-4*s ≤ u+z := by
    by_cases i : u+z ≤ 1
    · linarith only [mul_le_of_le_one_right r i,q,sq_nonneg (u-z),d]
    linarith
  have o : |u+z-1| ≤ 4*s := by rw [abs_le]; constructor <;> linarith
  have i := pow_le_pow_left₀ (abs_nonneg _) o 2
  rw [sq_abs] at i
  exact ⟨y,j,by linarith only [i,sq_nonneg (2*z-1),q,g,j,d,e,mul_le_mul_of_nonneg_left l e.le]⟩

theorem near_block (r : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {c : Fin r → ℕ},
    Parameters p → i ≠ j → 1-p i = 1/3 → p j = 1-p i+ε → (∑ m, c m)+1 = n →
    1/4-√ε ≤ score p (block n c) →
    1-4*√ε ≤ cdf n (1/3) (c i)+cdf n (1-1/3-ε) (c j) ∧
    failures p (One.rest i j) (balls n c) ≤ 10*√ε ∧
    (cdf n (1/3) (c i)-1/2)^2 ≤ 10*√ε := by
  have a : (0:ℝ) < 1/3 := by norm_num
  filter_upwards [coarse_eventually r a (by norm_num : (0:ℝ)<1/100),small_eventually a,
    beta_log.eventually (gt_mem_nhds zero_lt_one),
    eps_zero.sqrt.eventually (gt_mem_nhds (by norm_num : √(0:ℝ) < 1/8))] with ε g s z l
  intro n p i j c hp ne x y h b
  rw [block_value] at b
  have E := s.pos
  have u : 1 ≤ scale ε := by linarith [s.low]
  have v : √ε ≤ β ε := sqrt_le_sqrt (le_mul_of_one_le_right E.le u)
  have w : ε*scale ε ≤ √ε := by
    have t := mul_le_mul_of_nonneg_right v (by linarith : 0 ≤ scale ε)
    linarith only [mul_le_mul_of_nonneg_left (t.trans z.le) (sqrt_nonneg ε),
      congrArg (fun a => a*scale ε) (sq_sqrt E.le)]
  have J := g hp ne y (by rw [x]; constructor <;> norm_num) (valid_balls h) (by linarith)
  have m := central_scalar (m_mem hp (balls n c) i) (m_mem hp _ j) (fail_nonneg hp _ _)
    (sqrt_pos.mpr E) l.le b (weight_pair hp ne _) (by linarith only [J,w])
  rw [mass,mass,y,x,show 1-(1/3+ε) = 1-1/3-ε by ring] at m
  exact m

theorem central_band :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      μ (1/3) (cutoff n (n*(1/3)-√n)) ≤ 1/2-γ ∧
      40 ≤ K*μ (1/3) (cutoff n (n*(1/3)-2*√n)) := by
  have x : (1:ℝ)/3 ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have c := (Phi_mem ((-2)/σ (1/3))).1
  change 0 < normalMass (1/3) (-2) at c
  have g : normalMass (1/3) (-1) < 1/2 := by
    rw [normalMass,← Phi_half]
    exact Phi_strict (div_neg_of_neg_of_pos (by norm_num) (sigma_pos x))
  let K := 80/normalMass (1/3) (-2)
  have a : 40 < K*normalMass (1/3) (-2) := by unfold K; rw [div_mul_cancel₀ _ c.ne']; norm_num
  refine ⟨K,(1/2-normalMass (1/3) (-1))/2,by unfold K; positivity,by linarith,?_⟩
  filter_upwards [(fixed_offset x (-1) 0).eventually
    (gt_mem_nhds (by linarith : normalMass (1/3) (-1) < 1/2-(1/2-normalMass (1/3) (-1))/2)),
    ((fixed_offset x (-2) 0).const_mul K).eventually (lt_mem_nhds a)] with n u v
  exact ⟨by simpa [sub_eq_add_neg] using u.le,by simpa [sub_eq_add_neg] using v.le⟩
end Critical.Obstruction
