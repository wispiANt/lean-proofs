module
public import SignBounds.Strict
public import SignBounds.EqualitySupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

theorem open_lower (box : LinearBox n) (B : Mat n) (hn : ∃ x, centered B x ≠ 0) :
    1/8 ≤ prob (fun x => centered B x > 0) := by
  rw [win_prob, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
  have h : Fintype.card (Cube n) ≤ 8*(wins B).card := by
    by_contra! h
    exact h.ne (strict_small box B hn h.le).1
  exact_mod_cast h

theorem open_eq (box : LinearBox n) (B : Mat n) (hn : ∃ x, centered B x ≠ 0) :
    prob (fun x => centered B x > 0) = 1/8 ↔ extremal (centered B) := by
  refine ⟨fun hp => ?_, extremal_prob⟩
  have hs : 8*(wins B).card ≤ Fintype.card (Cube n) := by
    have hh := hp.le
    rw [win_prob, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm] at hh
    exact_mod_cast hh
  obtain ⟨_,hc,he,hp',hm⟩ := strict_small box B hn hs
  have hex : ∃ d, 0 < mass (diff d (pos B)) := by
    by_contra! h
    have h0 := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  obtain ⟨d,hd⟩ := hex
  obtain ⟨a,had,ha⟩ := low_linear (pos B) d
  obtain ⟨hdot,hl⟩ := (project_wins box B hs d a ha).2 (hp' d)
  have hpos : 0 < ∑ i, a i^2 := by
    have hh : 0 < mass (lowPart (diff d (pos B))) := by rw [hp' d]; positivity
    have sqr (x) : lowPart (diff d (pos B)) x ^ 2 = lin a x ^ 2 := by
      rw [ha, mul_pow]
      cases x d <;> norm_num [sign]
    simp_rw [mass, sqr, lin_sq] at hh
    exact pos_of_mul_pos_right hh (by positivity)
  have hu : 4*(edges (wins B) d).card ≤ Fintype.card (Cube n) := by
    have := edges_card (wins B) d
    omega
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk,hlin,hiff⟩ :=
    linear_eq box _ hu a hpos hl
  have hdi : d ≠ i := by rintro rfl; contradiction
  have hdj : d ≠ j := by rintro rfl; rw [had] at hj; exact hi (by nlinarith)
  have hdk : d ≠ k := by rintro rfl; rw [had] at hk; exact hi (by nlinarith)
  have hpat (x : Cube n) (hx : centered B x > 0) :
      0 < sign (x d) * (a i * sign (x i)) ∧
        a i * sign (x i) = a j * sign (x j) ∧ a i * sign (x i) = a k * sign (x k) := by
    have hwin := win_mem.mpr hx
    have hx' : x ∈ edges (wins B) d := mem_edges.mpr (.inl hwin)
    obtain ⟨e1,e2⟩ := (hiff x).mp hx'
    refine ⟨?_,e1,e2⟩
    have e := hdot x hx'
    rw [ha,hlin,← e1,← e2, diff] at e
    have hne : sign (x d) * (a i * sign (x i)) ≠ 0 := by
      have h (b : Bool) : sign b ≠ 0 := by cases b <;> norm_num [sign]
      exact mul_ne_zero (h _) (mul_ne_zero hi (h _))
    by_cases h : flip d x ∈ wins B
    · rw [hc x hwin _ h] at e
      exact False.elim (hne (by linarith))
    · rw [lose_zero _ _ h] at e
      have hpx : 0 < pos B x := hx.trans_le (le_max_left _ _)
      linarith
  obtain ⟨ι,σ,hsupp⟩ := agree_of_linear B d i j k a hdi hdj hdk hij hik hjk hi hj hk hp hpat
  exact extremal_of_agree B ι σ hsupp he
end QuadraticSigns
