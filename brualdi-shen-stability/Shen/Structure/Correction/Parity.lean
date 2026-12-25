module

public import Shen.Structure.Correction.Frame
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset
open scoped Classical
variable {r s d : ℕ} {cell : Fin r → Word s d} {G : Corner r → Prop}
  {S : Fin r → Fin r → Prop}

namespace Frame
variable (R : Frame cell S) (H : Filler cell G S)
include H

/-- Halving a multiple of closed triangles. -/
theorem halve (hs : 0 < s) (n : Word s d → ℕ) (B : ℕ) (hn : ∀ U, n U / 2 ≤ B) :
    Span G (∑ U, n U • R.tri U - ∑ U, (n U % 2) • R.tri U) fun _ => 1236 * B := by
  have e : ∑ U, n U • R.tri U - ∑ U, (n U % 2) • R.tri U =
      ∑ U, (n U / 2) • (R.tri U + R.tri U) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    have hh : n U • R.tri U = (n U / 2 * 2 + n U % 2) • R.tri U := by
      rw [Nat.div_add_mod' (n U) 2]
    rw [hh,add_smul,add_sub_cancel_right,mul_smul,two_nsmul]
  rw [e]
  refine (Span.sum univ _ _ fun U _ => Span.nsmul (R.tri_two H hs U) (n U / 2)).mono fun v => ?_
  have h (U : Word s d) : n U / 2 * (if v ∈ two cell U U then 1236 else 0) =
      if cell v = U then n U / 2 * 1236 else 0 := by
    simp [mem_two]
  simp only [h,sum_ite_eq,mem_univ,↓reduceIte]
  have := hn (cell v)
  omega

theorem collapse (hs : 0 < s) (base : Word s d) (j : ℕ) : ∀ (e : Word s d → ℕ), j ≤ s →
    (∀ U, e U ≤ 1) → (∀ U, e U ≠ 0 → ∀ u : Fin s, u.val < s - j → U u = base u) →
    Even (∑ U, e U) → Span G (∑ U, e U • R.tri U) fun _ => j * (1236 * (2*d+1)) := by
  induction j with
  | zero =>
    intro e _ h1 h2 h3
    have z (U : Word s d) (hU : U ≠ base) : e U = 0 := by
      by_contra h
      exact hU (funext fun u => h2 U h u (by omega))
    have t : ∑ U, e U = e base := sum_eq_single base (fun U _ h => z U h) (by simp)
    have b : e base = 0 := by
      rw [t] at h3
      obtain ⟨m,hm⟩ := h3
      have := h1 base
      omega
    have all (U : Word s d) : e U = 0 := by
      by_cases h : U = base
      · rw [h,b]
      · exact z U h
    simp only [all,zero_smul,sum_const_zero]
    exact Span.zero _
  | succ j ih =>
    intro e hj h1 h2 h3
    let t : Fin s := ⟨s-(j+1),by omega⟩
    let φ : Word s d → Word s d := fun U => Function.update U t (base t)
    let m : Word s d → ℕ := fun V => ∑ U ∈ univ.filter (fun U => φ U = V), e U
    have fiber (V : Word s d) : (univ.filter fun U => φ U = V).card ≤ d := by
      refine (card_le_card_of_injOn (t := (univ : Finset (Fin d))) (fun U => U t)
        (fun _ _ => mem_coe.mpr (mem_univ _)) ?_).trans (by simp)
      intro U hU U' hU' h
      have hU : φ U = V := (mem_filter.mp hU).2
      have hU' : φ U' = V := (mem_filter.mp hU').2
      funext u
      by_cases hu : u = t
      · subst hu; exact h
      · have a := congrFun (hU.trans hU'.symm) u
        simpa only [φ,Function.update_of_ne hu] using a
    have mle (V : Word s d) : m V ≤ d :=
      (sum_le_sum fun U _ => h1 U).trans ((by simp : _ = _).le.trans (fiber V))
    have msum : ∑ V, m V = ∑ U, e U := sum_fiberwise _ _ _
    have mtri : ∑ V, m V • R.tri V = ∑ U, e U • R.tri (φ U) := by
      rw [← sum_fiberwise univ φ fun U => e U • R.tri (φ U)]
      refine sum_congr rfl fun V _ => ?_
      rw [sum_smul]
      exact sum_congr rfl fun U hU => by rw [(mem_filter.mp hU).2]
    have p1 : Span G (∑ U, e U • (R.tri U - R.tri (φ U))) fun _ => 1236 * (d+1) := by
      refine (Span.sum univ _ _ fun U _ => Span.nsmul (R.tri_sub H (near_update U t (base t)))
        (e U)).mono fun v => ?_
      calc
        _ ≤ ∑ U, 1236 * ((if U = cell v then 1 else 0) + if φ U = cell v then 1 else 0) := by
          refine sum_le_sum fun U _ => ?_
          simp only [mem_two]
          have := h1 U
          have c1 : (if U = cell v then 1 else 0 : ℕ) = if cell v = U then 1 else 0 :=
            if_congr eq_comm rfl rfl
          have c2 : (if φ U = cell v then 1 else 0 : ℕ) =
              if cell v = Function.update U t (base t) then 1 else 0 := if_congr eq_comm rfl rfl
          rw [c1,c2]
          have : e U = 0 ∨ e U = 1 := by omega
          rcases this with h|h <;> by_cases x : cell v = U <;>
            by_cases y : cell v = Function.update U t (base t) <;> simp only [h,x,y] <;> simp
        _ = 1236 * (1 + (univ.filter fun U => φ U = cell v).card) := by
          rw [← mul_sum,sum_add_distrib,card_filter]
          simp
        _ ≤ _ := Nat.mul_le_mul_left _ (by have := fiber (cell v); omega)
    have p2 := R.halve H hs m d fun V => (Nat.div_le_self _ _).trans (mle V)
    have p3 := ih (fun V => m V % 2) (by omega) (fun V => by omega) (by
      intro V hV u hu
      have : m V ≠ 0 := by rintro h; simp [h] at hV
      obtain ⟨U,hU,hne⟩ := exists_ne_zero_of_sum_ne_zero this
      have hU : φ U = V := (mem_filter.mp hU).2
      rw [← hU]
      by_cases e : u = t
      · subst e; simp [φ]
      · simp only [φ,Function.update_of_ne e]
        refine h2 U hne u ?_
        have : u.val ≠ s-(j+1) := fun h => e (Fin.ext h)
        omega) (by
      rw [← msum] at h3
      rw [Nat.even_iff,sum_nat_mod] at h3
      rwa [Nat.even_iff])
    have h := ((p1.add p2).add p3).mono (m' := fun _ => (j+1) * (1236 * (2*d+1))) fun v => by
      have : (j+1) * (1236 * (2*d+1)) = j * (1236*(2*d+1)) + 1236*(2*d+1) := Nat.succ_mul _ _
      omega
    convert h using 1
    simp only [smul_sub,sum_sub_distrib,mtri]
    abel

/-- An even number of triangles, spread over all cells, is a sum of
admissible squares with a load which does not grow with the number of cells. -/
theorem parity (hs : 0 < s) (hd : 0 < d) (n : Word s d → ℕ) (B : ℕ) (hn : ∀ U, n U ≤ B)
    (he : Even (∑ U, n U)) :
    Span G (∑ U, n U • R.tri U) fun _ => 1236 * B + s * (1236 * (2*d+1)) := by
  have p1 := R.halve H hs n B fun U => (Nat.div_le_self _ _).trans (hn U)
  have p2 := R.collapse H hs (fun _ => ⟨0,hd⟩) s (fun U => n U % 2) le_rfl (fun U => by omega)
    (fun U _ u hu => by omega) (by
      rw [Nat.even_iff,sum_nat_mod] at he
      rwa [Nat.even_iff])
  have h := (p1.add p2).mono (m' := fun _ => 1236 * B + s * (1236 * (2*d+1))) fun v => le_rfl
  rwa [sub_add_cancel] at h

end Frame
end BrualdiShen.Crossing
