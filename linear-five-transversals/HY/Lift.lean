module

public import HY.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}

def Bounded (V : Finset α) (E : Finset (Finset α)) (d : ℕ) :=
  ∀ x ∈ V, (E.filter fun e => x ∈ e).card ≤ d

theorem incidence_bound (h : Five V E) {d} (b : Bounded V E d) :
    5 * E.card ≤ d * V.card := by
  calc
    _ = ∑ e ∈ E, e.card := by
      rw [sum_congr rfl (g := fun _ => 5) (fun e he => (h e he).2)]
      simp [Nat.mul_comm]
    _ = ∑ e ∈ E, ∑ x ∈ V, if x ∈ e then 1 else 0 :=
      sum_congr rfl (fun e he => card_eq_sum_ite (h e he).1)
    _ = ∑ x ∈ V, (E.filter fun e => x ∈ e).card := by rw [sum_comm]; simp
    _ ≤ ∑ _x ∈ V, d := sum_le_sum b
    _ = _ := by simp [Nat.mul_comm]

theorem peel (a b c d : ℕ) (ha : 0 < b) (pay : a ≤ b + c * (d+1))
    (low : ∀ (W : Finset α) (F : Finset (Finset α)), Five W F → Linear F →
      1 ≤ F.card → Bounded W F d → a * tau W F < b * W.card + c * F.card)
    (h : Five V E) (l : Linear E) (hm : 1 ≤ E.card) :
    a * tau V E < b * V.card + c * E.card := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    by_cases bound : Bounded V E d
    · exact low V E h l hm bound
    unfold Bounded at bound
    push Not at bound
    obtain ⟨x,hx,hd⟩ := bound
    let F := E.filter fun e => x ∉ e
    have sub : F ⊆ E := filter_subset _ _
    have hf : Five (V.erase x) F := by
      intro e he
      obtain ⟨mem,out⟩ := mem_filter.mp he
      refine ⟨fun v hv => mem_erase.mpr ⟨?_, (h e mem).1 hv⟩, (h e mem).2⟩
      exact fun eq => out (eq ▸ hv)
    have lf : Linear F := fun e he f hf' => l e (sub he) f (sub hf')
    have cv := card_erase_add_one hx
    have ce : (E.filter fun e => x ∈ e).card + F.card = E.card :=
      card_filter_add_card_filter_not _
    have step : a * tau (V.erase x) F < b * (V.erase x).card + c * F.card := by
      by_cases pos : 1 ≤ F.card
      · exact ih _ (erase_ssubset hx) hf lf pos
      have emp := card_eq_zero.mp (show F.card = 0 by omega)
      obtain ⟨e,he⟩ := card_pos.mp hm
      have sz := card_le_card (h e he).1
      rw [(h e he).2] at sz
      rw [emp, tau_empty, mul_zero, card_empty, mul_zero, add_zero]
      exact Nat.mul_pos ha (by omega)
    obtain ⟨T,ht,hc,hs⟩ := optimum hf
    have hit : Hits E (insert x T) := by
      intro e he
      by_cases xe : x ∈ e
      · exact ⟨x,mem_insert_self _ _,xe⟩
      obtain ⟨v,hv,ve⟩ := hc e (mem_filter.mpr ⟨he,xe⟩)
      exact ⟨v,mem_insert_of_mem hv,ve⟩
    have cost := tau_le (insert_subset hx (Subset.trans ht (erase_subset _ _))) hit
    have inc := card_insert_le x T
    have ca := Nat.mul_le_mul_left a (show tau V E ≤ tau (V.erase x) F + 1 by omega)
    have cb := congrArg (b * ·) cv
    have cc := congrArg (c * ·) ce
    have cd := Nat.mul_le_mul_left c (show d + 1 ≤ _ from hd)
    simp only [Nat.mul_add, Nat.mul_one] at ca cb cc
    omega

def LowGoal (α : Type*) [DecidableEq α] :=
  ∀ (V : Finset α) (E : Finset (Finset α)), Five V E → Linear E → 1 ≤ E.card →
    Bounded V E 3 → Critical V E → 3520 * tau V E < 580 * V.card + 735 * E.card

theorem main_of_low (base : LowGoal α) (h : Five V E) (l : Linear E) (hm : 1 ≤ E.card) :
    3520 * tau V E < 580 * V.card + 735 * E.card := by
  refine peel 3520 580 735 3 (by decide) (by decide) ?_ h l hm
  intro W F hw lf pos bd
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases crit : Critical W F
    · exact base W F hw lf pos bd crit
    unfold Critical at crit
    push Not at crit
    obtain ⟨e,he,ht⟩ := crit
    have sub := erase_subset e F
    have sz := card_erase_add_one he
    by_cases p : 1 ≤ (F.erase e).card
    · have smaller := ih _ (erase_ssubset he) (fun f hf => hw f (sub hf))
        (fun f hf g hg => lf f (sub hf) g (sub hg)) p
        (fun x hx => (card_le_card (filter_subset_filter _ sub)).trans (bd x hx))
      omega
    have emp := card_eq_zero.mp (show (F.erase e).card = 0 by omega)
    rw [emp, tau_empty] at ht
    omega

theorem strict_of_low (base : LowGoal α) (h : Five V E) (l : Linear E) (hm : 1 ≤ E.card) :
    44 * tau V E < 9 * V.card + 7 * E.card := by
  refine peel 44 9 7 4 (by decide) (by decide) ?_ h l hm
  intro W F hw lf pos bd
  have := incidence_bound hw bd
  have := main_of_low base hw lf pos
  omega

theorem weak_of_low (base : LowGoal α) (h : Five V E) (l : Linear E) :
    44 * tau V E ≤ 9 * V.card + 7 * E.card := by
  by_cases p : 1 ≤ E.card
  · exact (strict_of_low base h l p).le
  rw [card_eq_zero.mp (show E.card = 0 by omega), tau_empty, mul_zero]
  exact Nat.zero_le _

end HenningYeo
