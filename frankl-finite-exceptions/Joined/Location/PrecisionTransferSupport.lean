module

public import Joined.Location.PrecisionSmallBall
public import Joined.Location.PrecisionTransferLimit

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- A sign can disagree after transporting the score only where the
old sign already disagrees, the old score is small, or the score moves
more than the small-score cutoff. -/
theorem precision_transfer_support {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → ℝ) (f : α → Bool) (x y : α → ℝ) (t : ℝ) (ht : 0 < t)
    (hp : ∀ a ∈ S, 0 ≤ p a) :
    let U := S.filter (fun a => (f a = true ↔ 0 ≤ x a) = False ∨ (0 ≤ x a ↔ 0 ≤ y a) = False)
    (∀ a ∈ S, a ∉ U →
      (if f a then 0 ≤ x a else x a ≤ 0) ∧ (if f a then 0 ≤ y a else y a ≤ 0)) ∧
    (∑ a ∈ S ∩ U,p a) ≤
      (∑ a ∈ S,p a*|(if f a then (1:ℝ) else 0)-(if 0 ≤ x a then 1 else 0)|)+
      (∑ a ∈ S,p a*(if |x a| ≤ t then 1 else 0))+
      (∑ a ∈ S,p a*(x a-y a)^2)/t^2 := by
  classical
  intro U
  have hGood (a : α) (ha : a ∈ S) (hu : a ∉ U) :
      (f a = true ↔ 0 ≤ x a) ∧ (0 ≤ x a ↔ 0 ≤ y a) := by
    constructor
    · by_contra h
      exact hu (mem_filter.mpr ⟨ha,Or.inl (eq_false h)⟩)
    · by_contra h
      exact hu (mem_filter.mpr ⟨ha,Or.inr (eq_false h)⟩)
  constructor
  · intro a ha hu
    obtain ⟨hx,hy⟩ := hGood a ha hu
    cases hf : f a
    · have h : ¬0 ≤ x a := fun h => by simpa only [hf,Bool.false_eq_true] using hx.mpr h
      have h' : ¬0 ≤ y a := fun h' => h (hy.mpr h')
      simp only [hf,Bool.false_eq_true,ite_false]
      exact ⟨(lt_of_not_ge h).le,(lt_of_not_ge h').le⟩
    · have h := hx.mp hf
      simpa only [hf,ite_true] using And.intro h (hy.mp h)
  · have hSU : S ∩ U = S.filter (fun a => a ∈ U) := by ext a; simp only [mem_inter,mem_filter]
    rw [hSU,sum_filter,sum_div,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have he : 0 ≤ p a*(x a-y a)^2/t^2 := div_nonneg (mul_nonneg (hp a ha) (sq_nonneg _)) (sq_nonneg _)
    have hb : 0 ≤ p a*(if |x a| ≤ t then 1 else 0) := mul_nonneg (hp a ha) (by split <;> norm_num)
    have hl : 0 ≤ p a*|(if f a then (1:ℝ) else 0)-(if 0 ≤ x a then 1 else 0)| :=
      mul_nonneg (hp a ha) (abs_nonneg _)
    by_cases hu : a ∈ U
    · simp only [hu,ite_true]
      by_cases hSign : f a = true ↔ 0 ≤ x a
      · by_cases hsmall : |x a| ≤ t
        · simp only [hsmall,ite_true,mul_one]
          linarith only [hl,he]
        · have hDiff : t ≤ |x a-y a| := by
            by_contra! h
            have hsame : 0 ≤ x a ↔ 0 ≤ y a := by
              have hx := abs_lt.mp h
              by_cases h₀ : 0 ≤ x a
              · rw [abs_of_nonneg h₀] at hsmall
                exact ⟨fun _ => by linarith only [hx.2,lt_of_not_ge hsmall],fun _ => h₀⟩
              · rw [abs_of_neg (lt_of_not_ge h₀)] at hsmall
                exact ⟨fun h => (h₀ h).elim,fun hy => by
                  linarith only [lt_of_not_ge hsmall,hx.1,hy]⟩
            rcases (mem_filter.mp hu).2 with h | h
            · exact of_eq_false h hSign
            · exact of_eq_false h hsame
          have hs : t^2 ≤ (x a-y a)^2 := by
            rw [← sq_abs (x a-y a)]
            exact pow_le_pow_left₀ ht.le hDiff _
          have h := mul_le_mul_of_nonneg_left hs (hp a ha)
          have h' := (le_div_iff₀ (sq_pos_of_pos ht)).2 h
          linarith only [hl,hb,h']
      · have h : |(if f a then (1:ℝ) else 0)-(if 0 ≤ x a then 1 else 0)| = 1 := by
          cases hf : f a <;> by_cases hx : 0 ≤ x a <;> simp [hf,hx] at hSign ⊢
        rw [h,mul_one]
        linarith only [hb,he]
    · simp only [hu,ite_false]
      linarith only [hl,hb,he]

end Window.Location
