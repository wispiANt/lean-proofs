module

public import CrossUniform.Tight
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset
namespace CrossUniform.Orders

variable {n m : ℕ} {L : ℕ → Fin n}

theorem density_zero (m : ℕ) (L : ℕ → Fin n) (T : Finset (Fin n) → Prop) :
    density m L T 0 = hit T ∅ := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih => simp [density,ih]

theorem space_size (m : ℕ) : (space m).card = m.factorial := by
  induction m with
  | zero => exact card_singleton ()
  | succ m ih =>
    change (space m ×ˢ range (m+1) : Finset (Code m × ℕ)).card = _
    rw [card_product,card_range,ih,Nat.factorial_succ,Nat.mul_comm]

theorem space_pos (m : ℕ) : (0:ℚ) < (space m).card := by
  rw [space_size]
  exact_mod_cast Nat.factorial_pos m

theorem uniform_test (hl : Distinct m L) (T : Finset (Fin n) → Prop) (a : ℕ) (ha : a ≤ m) :
    ∑ o ∈ space m, test m L T a o = (space m).card * density m L T a := by
  induction m generalizing L T a with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp [space,density,test,pref_zero]
  | succ m ih =>
    by_cases he : a = 0
    · subst a
      simp [test,pref_zero,density_zero]
    by_cases hfull : a = m+1
    · subst a
      rw [density_full]
      have hh : ∀ o ∈ space (m+1), test (m+1) L T (m+1) o = hit T ((range (m+1)).image L) :=
        fun o ho => by rw [test,pref_full _ _ o ho]
      rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
    let D : Finset (Fin n) → Prop := fun _ => False
    have hd : Down D := by intro X Y h; exact id
    have hf : Favors (m+1) L D := by intro i j h h' X hi hj;exact id
    have eq := sum_slots hl hd hf ha (fun _ => 1) T 0
    have e1 (x y : ℕ) : early a x y (fun _ => 1) = a := by simp [early]
    have e2 (x y : ℕ) : total (m+1) (fun _ => 1) x y = (m:ℚ)+1 := by simp [total,child]
    simp only [slack,weight,e1,e2,mul_zero,zero_sub,one_mul,sum_neg_distrib,neg_inj,
      sum_add_distrib,← Finset.mul_sum] at eq
    rw [eq,ih hl.rest' _ _ (by omega),ih hl.rest' _ _ (by omega),density,space_size,
      space_size,Nat.factorial_succ]
    push_cast
    have hp : (m:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hh := div_mul_cancel₀ (a:ℚ) hp
    linarith only [congrArg (fun z => z*(m.factorial:ℚ)*density m (rest L) (incl L T) (a-1)) hh,
      congrArg (fun z => z*(m.factorial:ℚ)*density m (rest L) T a) hh]

end CrossUniform.Orders
