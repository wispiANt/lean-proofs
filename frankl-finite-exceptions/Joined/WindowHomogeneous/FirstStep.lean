module

public import Joined.WindowHomogeneous.RowTail

@[expose] public section

/-! The derivative of `s ↦ E_sφ(V)` to first order, for `φ` with Lipschitz derivative only:
`d/ds E_sφ(V) = -E_sφ'(V)+O(τ)`. Used for `φ(u) = (u₊)²/2`. -/

namespace WindowHomogeneous

open Finset WindowMerge
open scoped BigOperators

structure First (φ ψ χ₁ χ₂ : ℝ → ℝ) (B τ : ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ χ₁ u
  grow : ∀ u u', |u'-u| ≤ 4*τ → χ₁ u' ≤ χ₂ u
  b₀ : ∀ u, |ψ u| ≤ B*χ₁ u
  l₀ : ∀ u u', |u'-u| ≤ 4*τ → |ψ u'-ψ u| ≤ B*|u'-u| *χ₁ u
  t₀ : ∀ u x, |x| ≤ τ → |φ (x+u)-φ u-x*ψ u| ≤ B*x^2*χ₁ u

section fresh
variable {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]
variable [Nonempty (Q ≃ L)] [Nonempty L]
variable {T : Finset Q} {α β : ℕ → Q} {K n : ℕ} {v : L → ℝ} {c τ d B : ℝ}
variable {φ ψ χ₁ χ₂ : ℝ → ℝ}

theorem fresh_first (h : Slots T α β K) (hn : n < K) (hT : T.card+2*K ≤ 3*T.card)
    (hT₂ : 2*T.card ≤ Fintype.card L)
    (hv : ∀ x, |v x| ≤ τ) (hc : 16*(|c| *τ) ≤ 1) (hd : 0 < d)
    (hN : 1 < Fintype.card L) (hv₀ : ∑ x, v x = 0)
    (hv₂ : d*∑ x, (v x)^2 = (Fintype.card L : ℝ)-1) (hB : 0 ≤ B)
    (hL : First φ ψ χ₁ χ₂ B τ) :
    |d*arrMean (fun p : Q ≃ L => pairWeight v α β c n p*pairGap v α β n p*
          φ (rowScore v T p))-
        arrMean (fun p : Q ≃ L => pairWeight v α β c n p*ψ (rowScore v T p))| ≤
      B*τ*(144*|c|+63)*
        arrMean (fun p : Q ≃ L => pairWeight v α β c n p*
          χ₂ (rowScore v (T.erase (α n)) p)) := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hv (Classical.arbitrary L))
  have he := h.ne hn hn
  have hm := h.marked hn
  set N : ℝ := (Fintype.card L : ℝ) with hNdef
  have hN₁ : 1 < N := by rw [hNdef]; exact_mod_cast hN
  let w := fun p : Q ≃ L => pairWeight v α β c n p
  let U := fun p : Q ≃ L => rowScore v (T.erase (α n)) p
  let x := fun p : Q ≃ L => v (p (α n))
  let y := fun p : Q ≃ L => v (p (β n))
  have hw (p : Q ≃ L) : 0 < w p := pairWeight_pos hv
    (by nlinarith [mul_nonneg (abs_nonneg c) hτ]) p
  have hV (p : Q ≃ L) : rowScore v T p = x p+U p :=
    (add_sum_erase T (fun t => v (p t)) (h.memα n hn)).symm
  set X := arrMean (fun p => w p*χ₂ (U p)) with hX
  have hX₀ : 0 ≤ X := arrMean_nonneg fun p => mul_nonneg (hw p).le
    ((hL.nonneg _).trans (hL.grow (U p) (U p) (by simp; linarith)))
  set θ : ℝ := 9*(16*(|c| *τ)*B+6*τ*B) with hθ
  have hc₀ := abs_nonneg c
  have hθ₀ : 0 ≤ θ := by positivity
  have hcore : 6*((T.erase (α n)).card+2*(n:ℝ))/N*(16*(|c| *τ)*B+6*τ*B) ≤ θ := by
    have h₁ : ((T.erase (α n)).card : ℝ)+2*n ≤ 3*T.card := by
      have := card_erase_le (s := T) (a := α n)
      exact_mod_cast (by omega : (T.erase (α n)).card+2*n ≤ 3*T.card)
    have h₂ : 2*(T.card:ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hT₂
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]; linarith
  have m₂ := gap_square (Q := Q) he hd hN hv₀ hv₂
  have sq₁ (e : Q) : arrMean (fun p : Q ≃ L => (v (p e))^2) ≤ 1/d := by
    rw [arrMean_label (fun x => (v x)^2) e]
    change _/N ≤ _
    rw [div_le_div_iff₀ (by linarith) hd]
    linarith
  have a₁ : arrMean (fun p => |x p|) ≤ τ :=
    (arrMean_mono fun p => hv _).trans_eq (arrMean_const τ)
  have E₁ : |arrMean (fun p => w p*(pairGap v α β n p/2*(φ (x p+U p)-φ (y p+U p))))-
      arrMean (fun p => (x p-y p)^2/2*(w p*ψ (U p)))| ≤ B*τ*(6*(1/d)*X) := by
    rw [← arrMean_sub]
    refine abs_arrMean_le.trans ?_
    have h₁ := decouple_upper he hm hv hc (fun a b => (v a)^2+(v b)^2)
      (fun a b => by positivity) χ₁ χ₂ hL.nonneg hL.grow
    have h₂ : arrMean (fun p => ((v (p (α n)))^2+(v (p (β n)))^2)) ≤ 2*(1/d) := by
      rw [arrMean_add]; linarith [sq₁ (α n),sq₁ (β n)]
    refine (arrMean_mono (G := fun p => B*τ*
      (((v (p (α n)))^2+(v (p (β n)))^2)*(w p*χ₁ (U p)))) fun p => ?_).trans ?_
    · have h₃ := hL.t₀ (U p) (x p) (hv _)
      have h₄ := hL.t₀ (U p) (y p) (hv _)
      have h₅ : w p*(pairGap v α β n p/2*(φ (x p+U p)-φ (y p+U p)))-
          (x p-y p)^2/2*(w p*ψ (U p)) = w p*((x p-y p)/2*
            ((φ (x p+U p)-φ (U p)-x p*ψ (U p))-(φ (y p+U p)-φ (U p)-y p*ψ (U p)))) := by
        change w p*((x p-y p)/2*_)-_ = _; ring
      have h₆ : |(x p-y p)/2| ≤ τ := by
        rw [abs_div,abs_two]
        linarith [abs_sub (x p) (y p),hv (p (α n)),hv (p (β n))]
      rw [h₅,abs_mul,abs_of_pos (hw p),abs_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h₆ ((abs_sub _ _).trans
        (add_le_add h₃ h₄)) (abs_nonneg _) hτ) (hw p).le).trans (le_of_eq ?_)
      change _ = B*τ*(((x p)^2+(y p)^2)*(w p*χ₁ (U p)))
      ring
    · rw [arrMean_mul]
      refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by positivity)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hX₀).trans
        (le_of_eq (by ring))
  have E₂ : |arrMean (fun p => (x p-y p)^2/2*(w p*ψ (U p)))-
      1/d*arrMean (fun p => w p*ψ (U p))| ≤ θ*(1/d)*X := by
    have h₁ := decouple he hm hv hc (fun a b => (v a-v b)^2/2) ψ χ₁ χ₂ hB hB hL.nonneg
      hL.b₀ hL.l₀ hL.grow
    rw [m₂] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul hcore (le_of_eq ?_)
      (arrMean_nonneg fun _ => abs_nonneg _) hθ₀) hX₀)
    rw [← m₂]; congr 1; funext p; exact abs_of_nonneg (by positivity)
  have E₅ : |arrMean (fun p => w p*ψ (x p+U p))-arrMean (fun p => w p*ψ (U p))| ≤
      B*(3*τ*X) := by
    have h₃ := decouple_upper he hm hv hc (fun a _ => |v a|) (fun _ _ => abs_nonneg _) χ₁ χ₂
      hL.nonneg hL.grow
    rw [← arrMean_sub]
    refine abs_arrMean_le.trans ((arrMean_mono (G := fun p => B*
      (|v (p (α n))| *(w p*χ₁ (U p)))) fun p => ?_).trans ?_)
    · rw [← mul_sub,abs_mul,abs_of_pos (hw p)]
      have h₄ : |x p+U p-U p| ≤ 4*τ := by
        rw [add_sub_cancel_right]; linarith [hv (p (α n))]
      have h₅ := hL.l₀ (U p) (x p+U p) h₄
      rw [add_sub_cancel_right] at h₅
      refine (mul_le_mul_of_nonneg_left h₅ (hw p).le).trans (le_of_eq ?_)
      change w p*(B*|v (p (α n))| *χ₁ (U p)) = _; ring
    · rw [arrMean_mul]
      exact mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left a₁ (by norm_num)) hX₀)) hB
  rw [fresh_antisymm h hn φ]
  simp only [hV]
  set a := arrMean (fun p => w p*(pairGap v α β n p/2*(φ (x p+U p)-φ (y p+U p))))
  set A₀ := arrMean (fun p => (x p-y p)^2/2*(w p*ψ (U p)))
  set m₀ := arrMean (fun p => w p*ψ (U p))
  set M₀ := arrMean (fun p => w p*ψ (x p+U p))
  change |d*a-M₀| ≤ B*τ*(144*|c|+63)*X
  have h₀ : d*(1/d) = 1 := by field_simp
  have b₁ : |d*(a-A₀)| ≤ 6*B*τ*X := by
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left E₁ hd.le).trans (le_of_eq ?_)
    linear_combination (6*B*τ*X)*h₀
  have b₂ : |d*(A₀-1/d*m₀)| ≤ θ*X := by
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left E₂ hd.le).trans (le_of_eq ?_)
    linear_combination (θ*X)*h₀
  have hid : d*a-M₀ = d*(a-A₀)+d*(A₀-1/d*m₀)-(M₀-m₀) := by
    have h₁ : d*(1/d*m₀) = m₀ := by rw [← mul_assoc,h₀,one_mul]
    linear_combination h₁
  have hR : B*τ*(144*|c|+63)*X = 6*B*τ*X+θ*X+B*(3*τ*X) := by rw [hθ]; ring
  rw [hid,hR]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b₁ b₂)) E₅)

end fresh
end WindowHomogeneous
