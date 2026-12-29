module
public import Critical.SteinStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Berry
variable {r k n t₀ : ℕ} {q s x y t z : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem lower (h : q ∈ Set.Ioo (0:ℝ) 1) (hs : 0 < s) (v : s^2 = (n+1:ℕ)*q*(1-q)) (z : ℝ) :
    Φ z-E q (n+1) (fun j => hit z (W q s (n+1) j)) ≤ (1/2)/s := by
  let w := W q s (n+1)
  let g := fun j => drift z (w j)
  let f := fun j => hit z (w j)
  let u := fun j => sol z (w j)
  have a (j) : s*(u (j+1)-u j) ≤ g (j+1)+f j-Φ z := weighted_step hs q z _ j
  have e := mono (n := n) h a
  rw [mul,sub,sub,add,constant] at e
  have r : E q (n+1) g = s*(E q n (fun j => u (j+1))-E q n u) := parts hs v u
  rw [← r,succ] at e
  let F := fun j => (1-q)*g j-q*f j
  have b (j) : |F j-((1-q)*Φ z-1/2)| ≤ 1/2 := by
    have d : Φ z-1 ≤ g j ∧ g j ≤ Φ z := drift_range _ _
    have c : 0 ≤ f j ∧ f j ≤ 1 := by unfold f hit; split <;> norm_num
    unfold F
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left d.1 (sub_nonneg.mpr h.2.le),
      mul_le_mul_of_nonneg_left d.2 (sub_nonneg.mpr h.2.le),
      mul_le_mul_of_nonneg_left c.1 h.1.le,mul_le_mul_of_nonneg_left c.2 h.1.le]
  have l := (le_div_iff₀ hs).mpr ((mul_comm _ s).le.trans (covariance h hs v F _ b))
  unfold F at l
  rw [sub,mul,mul,sub,mul,mul] at l
  change Φ z-E q (n+1) f ≤ _
  rw [succ]
  linarith only [e,l]

def strict (n : ℕ) (y : ℝ) := univ.filter fun A : PointSet n => (A.card:ℝ) < y

theorem strict_lower (h : q ∈ Set.Ioo (0:ℝ) 1) (m : 0 < n) (y : ℝ) :
    Φ ((y-n*q)/(σ q*√n))-μ q (strict n y) ≤ (1/2)/(σ q*√n) := by
  cases n with
  | zero => omega
  | succ n =>
    let s := σ q*√(n+1:ℕ)
    have hs : 0 < s := mul_pos (sigma_pos h) (by positivity)
    have v : s^2 = (n+1:ℕ)*q*(1-q) := by
      unfold s; rw [mul_pow,sigma_sq h,sq_sqrt (Nat.cast_nonneg _)]; ring
    have a (j : ℕ) : W q s (n+1) j < (y-(n+1:ℕ)*q)/s ↔ (j:ℝ) < y := by
      rw [W,div_lt_div_iff_of_pos_right hs,sub_lt_sub_iff_right]
    have b := lower h hs v ((y-(n+1:ℕ)*q)/s)
    simpa only [E,hit,a,mul_ite,mul_one,mul_zero,← sum_filter,strict,μ,wt] using b

theorem binomial (h : q ∈ Set.Ioo (0:ℝ) 1) (m : 0 < n) (y : ℝ) :
    |Φ ((y-n*q)/(σ q*√n))-μ q (cutoff n y)| ≤ (1/2)/(σ q*√n) := by
  have l := strict_lower h m y
  have d : strict n y ⊆ cutoff n y := fun A hx =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.le⟩
  have v := strict_lower (show 1-q ∈ Set.Ioo (0:ℝ) 1 by constructor <;> linarith [h.1,h.2])
    m (n-y)
  have e : strict n (n-y) = dual (cutoff n y)ᶜ := by
    ext A
    simp [strict,cutoff,card_compl,Nat.cast_sub (card_finset_fin_le A)]
    constructor <;> intro u <;> linarith
  rw [e,mass_dual,sigma_compl,show ((n:ℝ)-y-n*(1-q))/(σ q*√n) =
    -((y-n*q)/(σ q*√n)) by ring] at v
  have g : μ q (cutoff n y)+μ q (cutoff n y)ᶜ = 1 := by
    rw [μ,μ,sum_add_sum_compl]; exact mass_univ _ _
  rw [abs_le]
  constructor
  · linarith only [v,g,Phi_symm ((y-n*q)/(σ q*√n))]
  exact (sub_le_sub_left (mass_mono h d) _).trans l
end Critical.Berry
