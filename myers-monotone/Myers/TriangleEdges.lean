module

public import Myers.TriangleGain

@[expose] public section

open Finset
namespace Myers.Three.Tri
variable {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
variable (Y : Finset (Fin n))

theorem pairs_mono {C : Finset (Fin n)} (hs : C ⊆ Y) :
    pairs r C ≤ pairs r Y := by
  rw [pair_count,pair_count]
  refine le_trans (sum_le_sum fun x _ => ?_) (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))
  exact_mod_cast card_le_card (filter_subset_filter (fun y => r y x) hs)

abbrev miss (r : Fin n → Fin n → Prop) (x y : Fin n) := x ≠ y ∧ ¬ r x y ∧ ¬ r y x

theorem pair_total (ha : ∀ x y, r x y → ¬r y x) :
    2*pairs r Y + pairs (miss r) Y = (#Y:ℤ)*(#Y-1) := by
  have e : pairs (fl r) Y = pairs r Y := by unfold pairs edges fl; rw [sum_comm]
  have neq : pairs (fun x y : Fin n => x ≠ y) Y = (#Y:ℤ)*(#Y-1) := by
    rw [pair_count]
    have he (x : Fin n) (hx : x ∈ Y) :
        (deg (fun x y => x ≠ y) Y x : ℤ) = #Y-1 := by
      unfold deg
      rw [show Y.filter (fun y => y ≠ x) = Y.erase x by ext; simp [and_comm],
        card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨x,hx⟩)]
      simp
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rw [two_mul, ← e, ← neq]
  conv_lhs => lhs; rhs; rw [e]
  unfold pairs edges
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold fl miss
  have := ha x y
  grind

theorem pairs_lower (q : ℕ)
    (hw : ∀ W : Finset (Fin n), (∀ x ∈ W, ∀ y ∈ W, ¬ r x y) → #W ≤ q) :
    (#Y : ℤ) - q ≤ pairs r Y := by
  let M := {y ∈ Y | deg r Y y = 0}
  have hm : #M ≤ q := by
    refine hw M fun x hx y hy hxy => ?_
    exact (card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,hxy⟩⟩ : 0 < deg r Y y).ne
      (mem_filter.mp hy).2.symm
  have le : #Y ≤ #M + ∑ y ∈ Y, deg r Y y := by
    unfold M
    rw [card_filter, ← sum_add_distrib,card_eq_sum_ones]
    refine sum_le_sum fun x _ => ?_
    split <;> omega
  rw [pair_count, ← Nat.cast_sum]
  omega

def full (a d : Fin n → ℤ) := {x ∈ Y | 1 < a x ∧ 1 < d x}

theorem vertex (a d : Fin n → ℤ) (h k : ℤ) (hh : 1 ≤ h) (hk : h ≤ k)
    (ha : ∀ x, a x = 1 ∨ a x = h) (hd : ∀ x, d x = 1 ∨ d x = k) :
    ∑ x ∈ Y, a x*d x ≤ k*(h-1)*(#(full Y a d) : ℤ) + k*#Y := by
  unfold full
  rw [card_filter,Nat.cast_sum,mul_sum,mul_comm k (#Y:ℤ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := ha x
  have := hd x
  split
  · push_cast
    have e : a x = h := by omega
    have f : d x = k := by omega
    rw [e,f]; linarith
  · push_cast
    rcases show a x = 1 ∨ d x = 1 by omega with e|e <;> rw [e] <;> simp <;> omega

theorem penalty (a d : Fin n → ℤ) (h k : ℤ) (hh : 1 ≤ h) (hk : h ≤ k)
    (ha : ∀ x, a x = 1 ∨ a x = h) (hd : ∀ x, d x = 1 ∨ d x = k) :
    edges r Y (fun x y => 1 - (a x-1)*(d y-1)) ≤
      pairs r Y - (h-1)*(k-1)*pairs r (full Y a d) := by
  rw [← pair_restrict r Y (full Y a d) (filter_subset _ _)]
  unfold pairs edges
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun y hy => ?_
  by_cases e : r x y
  · simp only [e,ite_true]
    have := ha x
    have := hd y
    split
    · next hxy =>
        have ax := (mem_filter.mp hxy.1).2.1
        have dy := (mem_filter.mp hxy.2).2.2
        rw [show a x=h by omega, show d y=k by omega,mul_one]
    · rw [mul_zero,sub_zero]
      exact sub_le_self _ (mul_nonneg (by omega) (by omega))
  · simp [e]

end Myers.Three.Tri
