module

public import CrossBiased.Attainment

@[expose] public section

open Finset
namespace CrossBiased
noncomputable section

def tail (m : ℕ) (p : ℝ) (h : ℕ) :=
  ∑ i ∈ range (m+1), if h ≤ i then bin m p i else 0

theorem tail_H (m : ℕ) (p : ℝ) (h : ℕ) (hh : h ≤ m) :
    tail m p h = H m p (m-h : ℕ) := by
  apply sum_congr rfl
  intro i _
  unfold bin
  split <;> split <;> first | rfl | omega

theorem two_mass (m h c : ℕ) (p : ℝ) (hh : h ≤ m) :
    mu p (countRow (core m) (fun k j => h < k ∨ (h = k ∧ c ≤ j))) =
      tail m p (h+1) + bin m p h * tail 2 p c := by
  rw [count_mu,card_compl,Fintype.card_fin,core_card,Nat.add_sub_cancel_left]
  have ha (k j : ℕ) (hk : k ≤ m) (hj : j ≤ 2) :
      atom (m+2) p (k+j) = atom m p k * atom 2 p j := by
    unfold atom
    rw [show m+2-(k+j) = m-k+(2-j) by omega,pow_add,pow_add]
    ring
  have hb : ∑ j ∈ range (2+1), bin 2 p j = 1 := by
    norm_num [sum_range_succ,bin,atom,Nat.choose]
    ring
  have hc : bin m p h * tail 2 p c =
      ∑ k ∈ range (m+1), if h = k then bin m p k * tail 2 p c else 0 := by
    simp [sum_ite_eq,hh]
  rw [hc,tail,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rcases lt_trichotomy h k with h₁|h₁|h₁
  · rw [if_pos (show h+1 ≤ k from h₁),if_neg h₁.ne,add_zero]
    simp only [h₁,true_or,if_true]
    trans (m.choose k : ℝ) * (atom m p k * ∑ j ∈ range (2+1), bin 2 p j)
    · rw [mul_sum _ _ (atom m p k)]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [ha k j hk' (Nat.le_of_lt_succ (mem_range.mp hj)),bin]
      ring
    · rw [hb,mul_one,bin]
  · subst k
    rw [if_neg (by omega),if_pos rfl,zero_add,tail,bin,mul_assoc,mul_sum _ _ (atom m p h)]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [ha h j hh (Nat.le_of_lt_succ (mem_range.mp hj)),bin]
    by_cases e : c ≤ j <;> simp [e]; ring
  · simp [h₁.not_gt,h₁.ne',show ¬h+1 ≤ k by omega]

theorem witness_score (m t : ℕ) (ht : t-1 ≤ m) (p q : ℝ) :
    let h := (m+(t-1))/2
    score p q (witness m t) =
      (tail m p (h+1) + bin m p h * (1-(1-p)^2)) *
      (tail m q (h+1) + bin m q h * q^2) := by
  intro h
  have a : tail 2 p 1 = 1-(1-p)^2 := by
    norm_num [tail,sum_range_succ,bin,atom,Nat.choose]
    ring
  have b : tail 2 q 2 = q^2 := by
    norm_num [tail,sum_range_succ,bin,atom,Nat.choose]
  have hh : h ≤ m := by unfold h; omega
  exact congrArg₂ (· * ·) ((two_mass m h 1 p hh).trans (by rw [a]))
    ((two_mass m h 2 q hh).trans (by rw [b]))

theorem bias_domain {m t : ℕ} (ht : 2 ≤ t) (hm : t ≤ m) :
    Domain (m+2) t (bias t m 1) (bias t m (-1)) := by
  have h : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h' : (t : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  unfold Domain bias
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩ <;> field_simp <;> linarith
end
end CrossBiased
