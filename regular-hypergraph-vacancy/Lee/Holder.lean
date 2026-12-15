module

public import Lee.Exposure
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp

public section

namespace Lee
open Finset Real

variable {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)} {d : ℕ}

omit [DecidableEq α] in
private lemma normalize {S : Finset (Finset α)} (hs : S ⊆ H) (hd : 0 < d)
    (hc : S.card = d) {a b : Finset α → ℝ}
    (ha : ∀ e ∈ H, 0 < a e) (hb : ∀ e ∈ H, 0 < b e)
    (he : ∀ e ∈ H, e ∉ S → a e = b e) :
    exp ((∑ e ∈ H, log (a e)) / d) / exp ((∑ e ∈ H, log (b e)) / d) ≤
    (∑ e ∈ S, a e / b e) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : ∀ e ∈ S, 0 < a e / b e := fun e h => div_pos (ha e (hs h)) (hb e (hs h))
  have hpos := div_pos (sum_pos hp (card_pos.mp (hc.symm ▸ hd))) hd'
  rw [← exp_sub, ← sub_div, ← sum_sub_distrib, ← sum_subset hs (fun e h hn => by
    rw [he e h hn, sub_self]), ← Real.le_log_iff_exp_le hpos, div_le_iff₀ hd', mul_comm]
  have h := log_average hpos hp (by rw [hc, mul_div_cancel₀ _ hd'.ne'])
  rw [hc] at h
  exact le_trans (le_of_eq (sum_congr rfl fun e he =>
    (log_div (ha e (hs he)).ne' (hb e (hs he)).ne').symm)) h

/-- Finite hypergraph Hölder inequality for positive binary local weights. -/
theorem binary_holder (hd : 0 < d) (reg : ∀ v ∈ V, (H.filter fun e => v ∈ e).card = d)
    (w : Finset α → Finset α → ℝ) (hw : ∀ e ∈ H, ∀ U, 0 < w e U) :
    ∑ W ∈ V.powerset, exp ((∑ e ∈ H, log (w e (W ∩ e))) / d) ≤
      exp ((∑ e ∈ H, log (∑ U ∈ (V ∩ e).powerset, w e U)) / d) := by
  induction V using Finset.induction_on generalizing w with
  | empty => simp
  | @insert v V hv ih =>
    let S := H.filter fun e => v ∈ e
    have hs : S ⊆ H := filter_subset _ _
    have hc : S.card = d := reg v (mem_insert_self _ _)
    let b := fun e U => if v ∈ e then w e U + w e (insert v U) else w e U
    have hb : ∀ e ∈ H, ∀ U, 0 < b e U := by
      intro e he U
      unfold b
      split
      · exact add_pos (hw e he _) (hw e he _)
      · exact hw e he _
    rw [sum_powerset_insert hv, ← sum_add_distrib]
    refine le_trans ?_ ((ih (fun u hu => reg u (mem_insert_of_mem hu)) b hb).trans ?_)
    · apply sum_le_sum
      intro W _
      have he : ∀ e ∈ H, e ∉ S → v ∉ e :=
        fun e h hn hve => hn (mem_filter.mpr ⟨h, hve⟩)
      let c := fun e => b e (W ∩ e)
      have h₁ := normalize hs hd hc (a := fun e => w e (W ∩ e)) (b := c)
        (fun e h => hw e h _) (fun e h => hb e h _)
        (fun e h hn => by simp [c, b, he e h hn])
      have h₂ := normalize hs hd hc (a := fun e => w e (insert v W ∩ e)) (b := c)
        (fun e h => hw e h _) (fun e h => hb e h _)
        (fun e h hn => by simp [c, b, he e h hn, insert_inter_of_notMem (he e h hn)])
      have h := add_le_add h₁ h₂
      rw [← add_div, ← add_div, ← sum_add_distrib] at h
      apply (div_le_one (exp_pos _)).mp
      refine h.trans ?_
      have eq : ∀ e ∈ S, w e (W ∩ e) / c e + w e (insert v W ∩ e) / c e = 1 := by
        intro e h
        rw [← add_div, insert_inter_of_mem (mem_filter.mp h).2]
        have hpos := hb e (hs h) (W ∩ e)
        simp only [c, b, (mem_filter.mp h).2, ite_true] at *
        exact div_self hpos.ne'
      rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, mul_one, hc,
        div_self (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]
    · apply le_of_eq
      congr 2
      apply sum_congr rfl
      intro e _
      by_cases h : v ∈ e
      · rw [insert_inter_of_mem h, sum_powerset_insert (show v ∉ V ∩ e from fun he =>
          hv (mem_inter.mp he).1)]
        simp [b, h, sum_add_distrib]
      · simp [b, h, insert_inter_of_notMem h]

end Lee
