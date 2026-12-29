module
public import Critical.CoarseSum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n} {α ε η : ℝ}

private theorem scalar_budget {B γ A s v d y : ℝ} (hb : 0 ≤ B) (hg : 0 < γ) (u : γ ≤ 1/20)
    (m : A ≤ B) (l : 0 ≤ s) (h : s ≤ 2) (w : 0 ≤ d)
    (c : 1-A-γ*B ≤ y) (b : 1-γ ≤ y) (z : s-1 ≤ γ*(B+d))
    (p : y*(1+d)+v^2 ≤ s^2) :
    d ≤ 4*B ∧ s-1 ≤ 5*γ*B ∧ d+v^2+(1-s) ≤ A+15*γ*B ∧ d+v^2 ≤ A+20*γ*B := by
  have a : s^2 ≤ 1+(s-1)+2*γ*(B+d) := by
    linarith only [mul_le_mul_of_nonneg_left z l,mul_le_mul_of_nonneg_right h
      (mul_nonneg hg.le (add_nonneg hb w))]
  have e : d+v^2+(1-s) ≤ A+3*γ*(B+d) := by
    linarith only [a,p,c,mul_le_mul_of_nonneg_right b w]
  have j : d ≤ 4*B := by
    linarith only [e,z,m,hb,sq_nonneg v,mul_le_mul_of_nonneg_right u (add_nonneg hb w)]
  have f := mul_le_mul_of_nonneg_left j hg.le
  exact ⟨j,by linarith only [z,f],by linarith only [e,f],by linarith only [z,e,f]⟩

structure Budget (ε η : ℝ) (p : Fin r → ℝ) (i j : Fin r) (D : Fin r → Family n) : Prop where
  pos : 1/8 ≤ Face.weight p D
  failure : failures p (One.rest i j) D ≤ 4*(ε*scale ε)
  sum : mass p D i+mass p D j-1 ≤ η*(ε*scale ε)
  gap : failures p (One.rest i j) D+(mass p D i-mass p D j)^2+
    (1-(mass p D i+mass p D j)) ≤ ε*length (1-p i) ε+η*(ε*scale ε)
  diff : failures p (One.rest i j) D+(mass p D i-mass p D j)^2 ≤
    ε*length (1-p i) ε+η*(ε*scale ε)

theorem near_budget (r : ℕ) (ha : 0 < α) (a : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Avoid D → M p 1-ε ≤ Face.weight p D → Budget ε η p i j D := by
  let γ := min (η/20) (1/20)
  have g : 0 < γ := lt_min (by positivity) (by norm_num)
  have b : γ ≤ 1/20 := min_le_right _ _
  have y : γ ≤ η/20 := min_le_left _ _
  filter_upwards [small_eventually ha,baseline ha a (by positivity : 0 < γ/8),
    coarse_eventually r ha g,scale_top.eventually (eventually_ge_atTop (8/γ)),
    small_scale.eventually (gt_mem_nhds (show 0 < γ/2 by positivity))] with ε s L f t w
  intro n p i j D hp ne e hx d m
  have z := s.pos
  have h := (length_bounds (hp.omit i) hx.2 z (by linarith [s.low])).2.1
  have u : 0 ≤ ε*scale ε := mul_nonneg z.le (by linarith [s.low])
  have l : 1-ε*length (1-p i) ε-γ*(ε*scale ε) ≤ 4*Face.weight p D := by
    linarith only [m,L r p hp i j ne hx e,mul_le_mul_of_nonneg_left ((div_le_iff₀ g).mp t) z.le]
  have q := mul_le_mul_of_nonneg_left h z.le
  have k : 1-γ ≤ 4*Face.weight p D := by
    linarith only [g,w,l,q,mul_le_mul_of_nonneg_right b u]
  have j' : 1/8 ≤ Face.weight p D := by linarith
  have i₁ := m_mem hp D i
  have j₁ := m_mem hp D j
  obtain ⟨c,h₁,h₂,h₃⟩ := scalar_budget u g b q (add_nonneg i₁.1 j₁.1) (by linarith [i₁.2,j₁.2])
    (fail_nonneg hp (One.rest i j) D) l k (f hp ne e hx d j') (weight_pair hp ne D)
  have G := mul_le_mul_of_nonneg_right y u
  have F := mul_nonneg g.le u
  exact ⟨j',c,by linarith only [G,F,h₁],by linarith only [G,F,h₂],by linarith only [G,h₃]⟩
end Critical.TwoRow
