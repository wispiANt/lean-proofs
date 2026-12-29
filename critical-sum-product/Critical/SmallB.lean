module
public import Critical.Absorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n}
    {α ε η δ a b z γ : ℝ}

theorem minor_shift (a b : ℝ) : minor a ≤ minor b+|a-b| := by
  rw [minor,minor,← min_add_add_right]
  exact min_le_min (by linarith [le_abs_self (a-b)]) (by linarith [neg_le_abs (a-b)])

theorem absorb_positive (s : Small α ε) (d : 0 ≤ δ) (x : a ∈ Set.Icc (0:ℝ) 1)
    (y : b ∈ Set.Icc (0:ℝ) 1) (u : z ∈ Set.Icc (0:ℝ) 1) (l : a ≤ b) (h : b ≤ 2*a)
    (v : 0 < η) (g : 0 < γ) (f : γ ≤ η/12) (m : γ ≤ 1/4)
    (w : b+z-1 ≤ γ*(charge ε δ (minor b)+charge ε δ (minor z))) :
    b+z-1 ≤ η*charge ε δ (minor a) := by
  have c : 0 ≤ β ε*H (scale ε) (minor a) :=
    mul_nonneg s.bp.le (H_nonneg (minor_mem x).1)
  rcases le_total (b+z-1) 0 with t|t
  · exact t.trans (mul_nonneg v.le (add_nonneg c d))
  have b' : minor b ≤ 2*minor a := by
    rw [minor,minor,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min h (by linarith [x.2])
  have z' : minor z ≤ minor b+(b+z-1) := by
    have e := minor_shift z (1-b)
    rw [minor,minor,sub_sub_cancel,abs_of_nonneg (by linarith : 0 ≤ z-(1-b)),min_comm (1-b)] at e
    unfold minor
    linarith only [e]
  have i := H_scale (minor_mem y) (minor_mem x) b' (by norm_num) (scale ε)
  have j := H_transfer (minor_mem u) (minor_mem y) z' t (scale ε)
  have q : charge ε δ (minor b)+charge ε δ (minor z) ≤
      6*charge ε δ (minor a)+2*(b+z-1) := by
    unfold charge
    linarith only [d,mul_le_mul_of_nonneg_left i s.bp.le,mul_le_mul_of_nonneg_left j s.bp.le,
      mul_le_mul_of_nonneg_right s.clip t]
  linarith only [w,mul_le_mul_of_nonneg_left q g.le,mul_le_mul_of_nonneg_right m t,
    mul_le_mul_of_nonneg_right f (show 0 ≤ charge ε δ (minor a) from add_nonneg c d)]

theorem rest_share (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε) :
    share p (One.rest i j) = ε := by
  unfold share
  linarith [(One.rest_sum ne (fun a => 1-p a)).trans hp.critical]

theorem small_B (ha : 0 < α) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n},
      Parameters p → 3 ≤ r → i ≠ j → p j = 1-p i+ε →
      1-p i ∈ Set.Icc α (1/2:ℝ) → Avoid D → (∀ m, Downward (D m)) →
      failures p (One.rest i j) D ≤ √ε →
      ∀ a : Fin n, 2*threshold ε*ε ≤ allowance p (One.rest i j) D a →
      μ (1-p i) (unlock a (D i))+μ (1-p j) (unlock a (D j))-1 ≤
        η*charge ε (failures p (One.rest i j) D) (minor (μ (1-p i) (D i))) := by
  let γ := min (η/12) (1/4)
  let C := 2/α^2
  have g : 0 < γ := lt_min (by positivity) (by norm_num)
  have c : 0 < C := by unfold C; positivity
  have e : Tendsto (fun ε => C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul C)
  filter_upwards [absorb ha c g,small_eventually ha,root_threshold,
    e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))] with ε f s o y
  intro r n p i j D hp hr ne eq hx h d z a w
  let S := One.rest i j
  have b : share p S = ε := rest_share hp ne eq
  have u := fail_nonneg hp S D
  obtain ⟨m,hm,l,v'⟩ := allowed_choice hp d a (One.rest_ne hr i j)
    (show 2*threshold ε*share p S ≤ _ by rw [b]; exact w)
  let E := conditioned D a m
  let P := success p S E
  have p' := success_mem hp S E
  have l' : threshold ε ≤ P := by
    unfold P E S; linarith only [l,o,z]
  have p₀ : 0 < P := lt_of_lt_of_le (one_div_pos.mpr (sqrt_pos.mpr (by linarith [s.low]))) l'
  have w' : ε*(1-P) ≤ 2*failures p S D := by
    rw [b] at v'
    exact v'.trans (mul_le_mul_of_nonneg_right (by linarith [s.half]) u)
  have A : E i = unlock a (D i) := ite_eq_right (mem_erase.mp (mem_erase.mp hm).2).1.symm
  have B : E j = unlock a (D j) := ite_eq_right (mem_erase.mp hm).1.symm
  rw [← A,← B]
  have h₁ : μ (1-p i) (D i) ≤ μ (1-p i) (E i) := by
    rw [A]; exact mass_mono (hp.omit i) (unlock_sub (d i) _)
  have h₂ : μ (1-p i) (E i) ≤ 2*μ (1-p i) (D i) := by
    rw [A]
    linarith only [bit_mix (d i) a (1-p i),
      mul_nonneg (hp.omit i).1.le (mass_mem (hp.omit i) (lock a (D i))).1,
      mul_le_mul_of_nonneg_right hx.2 (mass_mem (hp.omit i) (unlock a (D i))).1]
  apply absorb_positive s u (mass_mem (hp.omit i) _) (mass_mem (hp.omit i) _)
    (mass_mem (hp.omit j) _) h₁ h₂ v g (min_le_left _ _) (min_le_right _ _)
  have t := two_sum hp ne ha (by linarith [hx.1,hx.2]) (by linarith [hx.1,s.pos])
    (b.le.trans s.half) (mul_pos c s.pos) y.le (by rw [b]; unfold C; field_simp; exact le_rfl)
    (condition_avoid h a m)
  have F (k) := f P p' l' _ u w' _ (minor_mem (mass_mem (hp.omit k) (E k)))
  apply le_of_mul_le_mul_left _ p₀
  dsimp only at t
  change _ * P ≤ √(P*(1-P))*(spread _ (minor (μ _ (E i)))+spread _ (minor (μ _ (E j)))) at t
  linarith only [t,F i,F j]
end Critical.TwoRow
