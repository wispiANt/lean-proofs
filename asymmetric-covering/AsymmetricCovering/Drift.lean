module
public import AsymmetricCovering.Matching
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


def energy (G : Board E V) (D : ℝ) := ∑ v ∈ G.live, (G.deg v - D)^2

theorem Good.removed_count (h : G.Good k B) (w : V) :
    (∑ e ∈ G.pool, if w ∈ G.removed e then (1 : ℝ) else 0) = G.deg w := by
  rw [sum_boole, deg]
  congr 2
  ext e
  rw [mem_filter]
  by_cases he : e ∈ G.active
  · simp [removed,he,star,h.sub he]
  · simp [removed,he,star]

theorem Good.loss_sum (h : G.Good k B) (v : V) :
    ∑ e ∈ G.pool, G.loss e v = ∑ w ∈ G.near v, G.deg w := by
  simp_rw [← h.removed_count]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_boole,loss]
  simp [filter_mem_eq_inter]

theorem Good.population (h : G.Good k B) :
    (∑ e ∈ G.pool, ((G.nextBoard e).live.card : ℝ)) =
      G.pool.card * (G.live.card : ℝ) - ∑ v ∈ G.live, G.deg v := by
  simp_rw [← h.removed_count]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_boole]
  have hs : G.removed e ⊆ G.live := by
    unfold removed
    split
    · exact h.inside e ‹_›
    · exact empty_subset _
  rw [filter_mem_eq_inter, inter_eq_right.mpr hs, nextBoard]
  dsimp
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]

omit [DecidableEq E] in
theorem Good.swap (h : G.Good k B) (f : V → ℝ) :
    (∑ v ∈ G.live, ∑ w ∈ G.near v, f w) =
      ∑ w ∈ G.live, (G.near w).card * f w := by
  have eq (v : V) : G.near v = G.live.filter (fun w => v ∈ G.near w) := by
    ext w
    rw [mem_filter]
    exact ⟨fun hw => ⟨h.near_inside v hw,near_symm hw⟩,fun hw => near_symm hw.2⟩
  have a (v : V) : (∑ w ∈ G.near v, f w) =
      ∑ w ∈ G.live, if v ∈ G.near w then f w else 0 := by
    rw [eq v,sum_filter]
  simp_rw [a]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (h.near_inside w),
    sum_const, nsmul_eq_mul]

theorem Good.loss_square (h : G.Good k B) (v : V) :
    (∑ e ∈ G.pool, (G.loss e v)^2) ≤ (k+1 : ℝ) * (k * B * B) := by
  have hk (e : E) : G.loss e v ≤ (k:ℝ) + 1 := by
    have h1 : (G.removed e).card ≤ k+1 := by
      unfold removed
      split
      · exact (h.uniform e ‹_›).le
      · simp
    unfold loss
    exact_mod_cast (card_le_card inter_subset_right).trans h1
  calc
    _ ≤ ∑ e ∈ G.pool, (k+1 : ℝ) * G.loss e v := by
      refine sum_le_sum fun e _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hk e) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, h.loss_sum]
      have hb : 0 ≤ B := (Nat.cast_nonneg _).trans (h.bound v)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (sum_le_sum (s := G.near v) (fun w _ => h.bound w))
      rw [sum_const,nsmul_eq_mul,h.near_card]
      gcongr
      exact h.bound v

theorem Good.drift (h : G.Good k B) (D u : ℝ) (hd : 0 ≤ D)
    (step : (G.pool.card : ℝ) * u = k * D^2) (v : V) :
    (∑ e ∈ G.pool, (G.deg v - D + (u - G.loss e v))^2) ≤
      (G.pool.card : ℝ) * (G.deg v - D)^2 + k * B * (G.deg v - D)^2 +
      (∑ w ∈ G.near v, (G.deg w - D)^2) +
      2 * (G.pool.card * u^2 + (k+1 : ℝ) * (k * B * B)) := by
  let x := G.deg v - D
  have lin : (∑ e ∈ G.pool, (u - G.loss e v)) =
      -(k:ℝ) * D * x - ∑ w ∈ G.near v, (G.deg w - D) := by
    rw [sum_sub_distrib,h.loss_sum,sum_const,nsmul_eq_mul,step,sum_sub_distrib,
      sum_const,nsmul_eq_mul,h.near_card]
    unfold x
    ring
  have cross : -2*x * (∑ w ∈ G.near v, (G.deg w - D)) ≤
      k*B*x^2 + ∑ w ∈ G.near v, (G.deg w - D)^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ w ∈ G.near v, (x^2 + (G.deg w - D)^2) := by
        exact sum_le_sum fun w _ => by nlinarith [sq_nonneg (x + (G.deg w - D))]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,h.near_card]
        exact add_le_add_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h.bound v) (Nat.cast_nonneg _)) (sq_nonneg x)) _
  calc
    _ ≤ ∑ e ∈ G.pool, (x^2 + 2*x*(u-G.loss e v) + 2*(u^2+(G.loss e v)^2)) := by
      refine sum_le_sum fun e _ => ?_
      unfold x
      nlinarith [sq_nonneg (u + G.loss e v)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,lin,← mul_sum,sum_add_distrib,
        sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      change _ ≤ _ * x^2 + _ * x^2 + _ + _
      have hz : 0 ≤ (k:ℝ)*D*x^2 := by positivity
      linarith only [hz,cross,h.loss_square v]

theorem Good.energy_step (h : G.Good k B) (D u : ℝ) (hd : 0 ≤ D)
    (step : (G.pool.card : ℝ) * u = k * D^2) :
    (∑ e ∈ G.pool, (G.nextBoard e).energy (D-u)) ≤
      (G.pool.card + 2 * (k:ℝ)*B) * G.energy D +
      G.live.card * (2 * (G.pool.card * u^2 + (k+1 : ℝ) * (k * B * B))) := by
  calc
    _ ≤ ∑ e ∈ G.pool, ∑ v ∈ G.live, (G.deg v - D + (u - G.loss e v))^2 := by
      refine sum_le_sum fun e _ => ?_
      unfold energy
      refine le_trans (le_of_eq (sum_congr rfl ?_))
        (sum_le_sum_of_subset_of_nonneg (show (G.nextBoard e).live ⊆ G.live from sdiff_subset)
          (fun v _ _ => sq_nonneg _))
      intro v hv
      rw [h.drop e v (mem_sdiff.mp hv).2]
      ring
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum fun v _ => h.drift D u hd step v).trans ?_
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
        h.swap (fun w => (G.deg w-D)^2),sum_const,nsmul_eq_mul]
      have hq : (∑ w ∈ G.live, ((G.near w).card : ℝ) * (G.deg w - D)^2) ≤
          k * B * G.energy D := by
        unfold energy
        rw [mul_sum]
        refine sum_le_sum fun w _ => ?_
        rw [h.near_card]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (h.bound w) (Nat.cast_nonneg _)) (sq_nonneg _)
      unfold energy at *
      linarith only [hq]
end
end AsymmetricCovering.Board
