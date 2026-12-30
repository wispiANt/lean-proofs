module
public import SignBounds.Overlap
public import SignBounds.Weighted
public import SignBounds.ParityResolved
public import SignBounds.Tie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns.Budget
open Finset
variable {n : ℕ}

theorem control (B : Mat n) (hn : mass (pos B) = Fintype.card (Cube n))
    {p m d : ℝ} (hp : 1/8 ≤ p) (hu : p ≤ 2/15)
    (he : p = (wins B).card / (Fintype.card (Cube n) : ℝ))
    (hm : m = Tail.avg (pos B)) (hd : m^2 = (1-d)*p) (hm0 : 0 < m) :
    Tail.Conditions (pos B) (wins B) p m d := by
  unfold Tail.Conditions
  intro a H j hc _ hl ht s F Y
  have ha : ∀ i, 0 ≤ a i := e_nn _
  have hs : s + 4*a j ≤ 2 := by
    have h := sum_le_sum (s := H) (fun i h => hl i h)
    rw [sum_const, hc, nsmul_eq_mul] at h
    norm_num at h
    have hh : ∑ i, a i ≤ 2 := energy2 B hn
    rw [← sum_add_sum_compl H] at hh
    unfold s
    linarith
  refine ⟨hs,?_,?_,weighted_lower B H j a ha hc hl ht p m he hm hm0⟩
  · intro x _
    constructor
    · apply sum_nonneg
      intro i _
      exact mul_nonneg (le_min (ha _) (ha _)) (by split <;> norm_num)
    · unfold Y
      rw [← sum_add_sum_compl H,add_comm]
      apply add_le_add
      · apply sum_le_sum
        intro i _
        split
        · simp
        · simpa using ha i
      · unfold Tail.K Tail.adj
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by split <;> norm_num)
  · refine le_trans ?_ (overlap_bound B hn hp hu he hm hd)
    unfold Y
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← mul_sum,sum_boole]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)

theorem normalized (red : Tail.Reduction n) (B : Mat n) (hn : 5 ≤ n)
    (ht : ∀ x, centered B x ≠ 0) (hb : mass (pos B) = Fintype.card (Cube n)) :
    2/15 < prob (fun x => centered B x > 0) := by
  by_contra! hu
  let N := (Fintype.card (Cube n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  let p := prob (fun x => centered B x > 0)
  let m := Tail.avg (pos B)
  let d := 1-m^2/p
  have hnz : ∃ x, centered B x ≠ 0 := ⟨fun _ => true, ht _⟩
  have hp : 1/8 ≤ p := open_lower (Certificate.linear_box n) B hnz
  have he : p = (wins B).card / N := win_prob B
  have hp0 : 0 < p := by linarith
  have hnw := wins_nonempty B hnz
  have hA : (0:ℝ) < (wins B).card := by exact_mod_cast card_pos.mpr hnw
  have hpos (x : Cube n) : 0 ≤ pos B x := le_max_right _ _
  have hm : 0 < m := by
    apply div_pos _ hN
    obtain ⟨x,hx⟩ := hnw
    exact sum_pos' (fun i _ => hpos i) ⟨x, mem_univ _, (win_mem.mp hx).trans_le (le_max_left _ _)⟩
  have hd : m^2 = (1-d)*p := by unfold d; field_simp; ring
  have hd0 : 0 ≤ d := by
    have h := (cauchy_support (pos B) (wins B) hnw (lose_zero B)).1
    rw [hb] at h
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    rw [he]
    change ((∑ x, pos B x)/N)^2 ≤ _
    field_simp
    rw [mul_comm N]; exact h
  have hd1 : d ≤ 3/20 := by
    have h := overlap_bound B hb hp hu he rfl hd
    have hh := (sum_nonneg (s := univ) fun i _ =>
      mul_nonneg (e_nn (pos B) i) (Nat.cast_nonneg (α := ℝ) (overlap (wins B) i).card)).trans h
    linarith [nonneg_of_mul_nonneg_right hh hA]
  apply red (pos B) (wins B) p m d hn hpos (pos_anti B) _ he rfl _ hp hu hd0 hd1 hd
    (parities_of_tie_free B ht) (control B hb hp hu he rfl hd hm)
  · ext x
    simp [wins,pos]
  · exact (div_eq_iff hN.ne').mpr (by rw [one_mul]; exact hb)
end QuadraticSigns.Budget
