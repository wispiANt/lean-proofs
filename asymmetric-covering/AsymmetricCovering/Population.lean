module
public import AsymmetricCovering.Rounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace AsymmetricCovering.Board
open Finset
noncomputable section
variable {E V : Type} [DecidableEq E] [DecidableEq V] {G : Board E V}
variable {k : ℕ} {B : ℝ}

variable {N H c : ℝ}

omit [DecidableEq E] [DecidableEq V] in
theorem mean_affine {P : Finset E} (hp : 0 < (P.card : ℝ)) (i : ℕ)
    (f g : List E → ℝ) (a b d : ℝ) :
    mean P i (fun es => a * f es + b * g es + d) =
      a * mean P i f + b * mean P i g + d := by
  have hl := mean_linear (P := P) i (fun es => a*f es+b*g es) (fun _ => d) 1 1
  rw [mean_linear i f g a b,mean_constant hp] at hl
  simpa only [one_mul] using hl

theorem Scale.local_population (h : G.Scale k B N H) (d : ℝ) {s : ℝ} (hs : 0 < s) :
    (∑ e ∈ G.pool, ((G.nextBoard e).live.card : ℝ)) / G.pool.card ≤
      (1-d/N)*G.live.card + s/(N*B^2)*G.energy (d*B) + H/s := by
  have hb := h.posB
  have hn := h.posN
  have h1 (v : V) : d*B ≤ G.deg v + s/B*(G.deg v - d*B)^2 + B/s := by
    field_simp
    nlinarith only [sq_nonneg (s*(G.deg v-d*B)+B),sq_nonneg (s*(G.deg v-d*B)),sq_nonneg B]
  have hl := sum_le_sum (s := G.live) fun v _ => h1 v
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,← energy] at hl
  rw [h.toGood.population,div_le_iff₀ h.posP,h.poolSize]
  have hh := mul_le_mul_of_nonneg_right h.count (show 0 ≤ B/s by positivity)
  simp only [div_eq_mul_inv] at hl hh ⊢
  have he : (s * (N * B ^ 2)⁻¹ * G.energy (d*B)) * (N*B) =
      s * B⁻¹ * G.energy (d*B) := by field_simp
  have he' : d * N⁻¹ * G.live.card * (N*B) = (G.live.card:ℝ)*(d*B) := by field_simp
  linarith only [hl,hh,he,he']

theorem Scale.pop_step (h : G.Scale k B N H) (j : ℕ) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    G.population (j+1) ≤ (1-trajectory k N c j/N)*G.population j +
      s/(N*B^2)*G.Z k N c B j + H/s := by
  unfold population Z
  rw [mean, ← mean_affine h.posP]
  apply mean_le
  intro es
  have hl := (h.advance es).local_population (trajectory k N c j) hs
  rw [(h.toGood.after_good es).2.1] at hl
  exact hl

theorem Scale.pop_anti (h : G.Scale k B N H) : Antitone G.population := by
  apply antitone_nat_of_succ_le
  intro i
  unfold population
  rw [mean]
  apply mean_le
  intro es
  rw [div_le_iff₀ h.posP,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e _ => Nat.cast_le.mpr (card_le_card ?_)
  exact sdiff_subset

def reserve (K H N B : ℝ) := N * H * B * cost K H

theorem Scale.energy_bound (h : G.Scale k B N H) (hc : 0 < c) (hc' : c ≤ 1)
    (j : ℕ) :
    G.Z k N c B j + reserve k H N B ≤
      (1+(2*k+1)/N)^j * (G.energy (c*B) + reserve k H N B) := by
  have hn := h.posN
  have hb := h.posB
  have hh := h.posH
  induction j with
  | zero => simp [Z,mean,after,trajectory]
  | succ j ih =>
    have hz : 0 ≤ G.Z k N c B j := by
      rw [← mean_constant h.posP j 0]
      exact mean_le j _ _ (fun es => sum_nonneg fun _ _ => sq_nonneg _)
    have hr : 0 ≤ reserve k H N B := by unfold reserve cost; positivity
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity))
    apply le_trans (add_le_add_left (h.Zstep hc hc' j) _)
    have hr' : reserve k H N B / N = H*B*cost k H := by unfold reserve; field_simp
    have hu := div_nonneg hz hn.le
    have hv := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hr) hn.le
    simp only [div_eq_mul_inv] at hr' hu hv ⊢
    linarith only [hr',hu,hv]

theorem Scale.energy_uniform (h : G.Scale k B N H) (hc : 0 < c) (hc' : c ≤ 1)
    {j : ℕ} {s : ℝ} (hj : (j:ℝ) ≤ s*N) :
    G.Z k N c B j ≤ Real.exp ((2*k+1)*s) * (G.energy (c*B) + reserve k H N B) := by
  have hn := h.posN
  have hb := h.posB
  have hh := h.posH
  have hr : 0 ≤ reserve k H N B := by unfold reserve cost; positivity
  apply le_trans (le_add_of_nonneg_right hr)
  apply (h.energy_bound hc hc' j).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hr)
  apply le_trans (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+(2*k+1)/N)
    (show 1+(2*k+1)/N ≤ Real.exp ((2*k+1)/N) by rw [add_comm]; exact Real.add_one_le_exp _) j)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  calc
    _ ≤ s*N*((2*k+1)/N) := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = _ := by field_simp

end
end AsymmetricCovering.Board
