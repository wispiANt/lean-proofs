module

public import Shen.Long.Reserves.Column
public import Shen.Skew
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {k n : ℕ} {A : Board (2*k) n} {G : Groups A} {v : Fin n}

def Column.decrease (C : Column G v) :=
  if A G.x v = 1 then C.straight else C.crossed

def Column.increase (C : Column G v) :=
  if A G.x v = 1 then C.crossed else C.straight

theorem Column.directions (C : Column G v) : C.decrease ≠ C.increase := by
  unfold decrease increase
  split; exacts [C.distinct,C.distinct.symm]

def matching (C : ∀ v, Column G v) (t : Fin (factors k)) : Matching A :=
  ⟨fun v => (C v).run t, fun v => (C v).inv t, fun v => (C v).flip t⟩

theorem aggregate (h : Balanced A) (hk : 2 ≤ k) (C : ∀ v, Column G v)
    (i j : Fin (2*k)) : ∑ t, (matching C t).skew i j = 0 := by
  have point (v : Fin n) :
      (∑ t, (matching C t).weight i j v) * ((k : ℤ) * 2) =
      (factors k : ℤ) * (A i v - A j v) := by
    change (∑ t, (if (C v).run t i = j then A i v else 0)) * ((k : ℤ) * 2) = _
    by_cases he : A i v = A j v
    · have hn (t) : (C v).run t i ≠ j := by
        intro ht
        have hf := (C v).flip t i
        rw [ht,← he] at hf
        exact (h.signs i v).ne_neg hf
      simp [he,hn]
    have hm : (∑ t, (if (C v).run t i = j then 1 else 0 : ℤ)) * k = factors k := by
      exact_mod_cast (C v).marginal i j he
    have he' : A j v = -A i v := by
      rcases h.signs i v with a|a <;> rcases h.signs j v with b|b <;> omega
    rw [he',← hm]
    have eq (t) : (if (C v).run t i = j then A i v else 0) =
        (if (C v).run t i = j then 1 else 0 : ℤ) * A i v := by split <;> simp
    simp_rw [eq,← sum_mul]
    ring
  have hz := congrArg (fun f : Fin n → ℤ => ∑ v, f v) (funext point)
  rw [← sum_mul,← mul_sum,sum_sub_distrib,h.rows,h.rows,sub_self,mul_zero] at hz
  unfold Matching.skew
  rw [sum_comm]
  exact (mul_eq_zero.mp hz).resolve_right (by omega)

noncomputable def uniform (k : ℕ) := 1 / (factors k : ℝ)

theorem group_mass (hk : 2 ≤ k) {p} (hp : p ∈ crossings A G.x G.y G.ref)
    (pick : Fin n → Fin (factors k)) :
    ∑ v ∈ G.group p, ∑ t, (if t = pick v then uniform k else 0) = (reserve k : ℝ) := by
  have hq : factors k ≠ 0 := by unfold factors; split <;> omega
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const,nsmul_eq_mul,(G.valid p hp).2,
    Nat.cast_mul,uniform]
  rw [mul_comm (factors k : ℝ),mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq),mul_one]

end BrualdiShen.Long.Reserves
