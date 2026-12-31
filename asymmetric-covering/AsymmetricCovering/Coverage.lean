module
public import AsymmetricCovering.Population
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

theorem Scale.accumulate (h : G.Scale k B N H) (hc : 0 < c) (hc' : c ≤ 1)
    {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : (j : ℝ) ≤ s*N) :
    G.population j + exposure k N c j * G.population j ≤
      H*N + j * (s/(N*B^2) * (Real.exp ((2*k+1)*s) *
        (G.energy (c*B) + reserve k H N B)) + H/s) := by
  have hn := h.posN
  have hb := h.posB
  induction j with
  | zero => simpa [population,after,mean,exposure] using h.count
  | succ j ih =>
    have hj' : (j:ℝ) ≤ s*N := by push_cast at hj; linarith
    have ha : 0 ≤ exposure k N c j :=
      sum_nonneg fun i _ => div_nonneg (trajectory_bounds (Nat.cast_nonneg k) hn h.large hc hc' i).1.le hn.le
    have hm := mul_le_mul_of_nonneg_left (h.pop_anti (Nat.le_succ j)) ha
    have hz := mul_le_mul_of_nonneg_left (h.energy_uniform hc hc' hj')
      (by positivity : 0 ≤ s/(N*B^2))
    have hp := h.pop_step j c hs
    have hd := (trajectory_bounds (Nat.cast_nonneg k) hn h.large hc hc' j).1
    have hd' := mul_le_mul_of_nonneg_left (h.pop_anti (Nat.le_succ j))
      (by positivity : 0 ≤ trajectory k N c j / N)
    rw [exposure,sum_range_succ,← exposure,Nat.cast_succ]
    linarith only [ih hj',hm,hz,hp,hd']

theorem Scale.population_nonneg (h : G.Scale k B N H) (j : ℕ) : 0 ≤ G.population j := by
  rw [← mean_constant h.posP j 0]
  exact mean_le j _ _ (fun _ => Nat.cast_nonneg _)

def multiplier (K s : ℝ) := s^2 * Real.exp ((2*K+1)*s)

theorem Scale.final_bound {n : ℕ} (h : G.Scale k B n H) (hc : 0 < c) (hc' : c ≤ 1)
    {s : ℕ} (hs : 0 < (s:ℝ)) :
    exposure k n c (s*n) * G.population (s*n) ≤
      2*H*n + multiplier k s / B^2 * (G.energy (c*B) + reserve k H n B) := by
  have hn := h.posN
  have hb := h.posB
  apply le_trans (le_add_of_nonneg_left (h.population_nonneg (s*n)))
  apply (h.accumulate hc hc' hs (by push_cast; exact le_rfl : ((s*n:ℕ):ℝ) ≤ (s:ℝ)*n)).trans
  apply le_of_eq
  unfold multiplier
  push_cast
  field_simp
  ring

/-- Ye, Lemma 1, with uniformity k+1, padded size n*B and mean initial
energy at most C*n*B. The constants are independent of the vertex type,
the edge type and the joint distribution of the initial data. -/
theorem small_population (k : ℕ) (hk : 0 < k) (H c C ξ : ℝ)
    (hh : 0 < H) (hc : 0 < c) (hc' : c ≤ 1) (hξ : 0 < ξ) :
    ∃ s : ℕ, 0 < s ∧ ∃ threshold : ℝ,
    ∀ (E V Ω : Type) [DecidableEq E] [DecidableEq V] [Fintype Ω]
      (p : Ω → ℝ) (boards : Ω → Board E V) (n : ℕ) (B : ℝ),
      (∀ z, 0 ≤ p z) → (∑ z, p z) = 1 →
      0 < (n : ℝ) → 2*(k:ℝ) ≤ n → 0 < B → threshold ≤ B →
      (∀ z, (boards z).Scale k B n H) →
      (∑ z, p z * (boards z).energy (c*B)) ≤ C*n*B →
      (∑ z, p z * (boards z).population (s*n)) ≤ ξ*n := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨s,hs,hex⟩ := exposure_rounds hk' hc hc' ((2*H+1)/ξ)
  let M := multiplier k s
  refine ⟨s,hs,M * (C + H * cost k H), ?_⟩
  intro E V Ω _ _ _ p boards n B hp hsum hn hkn hb hth hg hz
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hm : 0 ≤ M := by unfold M multiplier; positivity
  let L := (2*H+1)/ξ
  have hl : 0 < L := by unfold L; positivity
  apply le_of_mul_le_mul_left _ hl
  rw [mul_sum]
  let T := 2*H*n + M/B^2 * reserve k H n B
  calc
    _ ≤ ∑ z, (p z * T + (M/B^2) * (p z * (boards z).energy (c*B))) := by
      apply sum_le_sum
      intro z _
      rw [← mul_assoc,mul_comm L, mul_assoc]
      have he := mul_le_mul_of_nonneg_right (hex n hn hkn)
        ((hg z).population_nonneg (s*n))
      apply (mul_le_mul_of_nonneg_left (he.trans ((hg z).final_bound hc hc' hs')) (hp z)).trans
      unfold T M
      exact le_of_eq (by ring)
    _ ≤ T + M/B^2 * (C*n*B) := by
      rw [sum_add_distrib,← sum_mul,hsum,one_mul,← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hz (by positivity)) _
    _ ≤ _ := by
      calc
        _ = 2*H*n + M*(C + H * cost k H) / B * n := by
          unfold T reserve
          field_simp
          ring
        _ ≤ 2*H*n + 1*n := by
          have hw := (div_le_one hb).mpr hth
          exact add_le_add_right (mul_le_mul_of_nonneg_right hw hn.le) _
        _ = _ := by unfold L; field_simp
end
end AsymmetricCovering.Board
