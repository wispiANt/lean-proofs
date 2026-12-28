module

public import Joined.WindowHomogeneous.PairMoments

@[expose] public section

/-! One fresh pair moves the mean of `φ(V)` by `E[φ'(V)]+(κ₃/2)E[φ''(V)]`, up to
`O(τ/r+τ²)` times a localized mass. This is the infinitesimal form of 16.1. -/

namespace WindowHomogeneous

open Finset
open scoped BigOperators

/-- `φ` has the first two derivatives `ψ₀`, `ψ₁` with Lipschitz `ψ₁`; everything is
bounded by the localization `χ₁`, whose enlargement by `4τ` is `χ₂`. -/
structure Local (φ ψ₀ ψ₁ χ₁ χ₂ : ℝ → ℝ) (B τ : ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ χ₁ u
  grow : ∀ u u', |u'-u| ≤ 4*τ → χ₁ u' ≤ χ₂ u
  b₀ : ∀ u, |ψ₀ u| ≤ B*χ₁ u
  b₁ : ∀ u, |ψ₁ u| ≤ B*χ₁ u
  l₀ : ∀ u u', |u'-u| ≤ 4*τ → |ψ₀ u'-ψ₀ u| ≤ B*|u'-u| *χ₁ u
  l₁ : ∀ u u', |u'-u| ≤ 4*τ → |ψ₁ u'-ψ₁ u| ≤ B*|u'-u| *χ₁ u
  t₀ : ∀ u x, |x| ≤ τ → |φ (x+u)-φ u-x*ψ₀ u-x^2/2*ψ₁ u| ≤ B*(τ*x^2)*χ₁ u
  t₁ : ∀ u x, |x| ≤ τ → |ψ₀ (x+u)-ψ₀ u-x*ψ₁ u| ≤ B*(τ*|x|)*χ₁ u

variable {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]
variable [Nonempty (Q ≃ L)] [Nonempty L]
variable {T : Finset Q} {α β : ℕ → Q} {K n : ℕ} {v : L → ℝ} {c τ d B : ℝ}
variable {φ ψ₀ ψ₁ χ₁ χ₂ : ℝ → ℝ}

theorem fresh_taylor (hL : Local φ ψ₀ ψ₁ χ₁ χ₂ B τ) (hB : 0 ≤ B) {x y : ℝ} (hx : |x| ≤ τ)
    (hy : |y| ≤ τ) (u : ℝ) :
    |(x-y)/2*(φ (x+u)-φ (y+u))-((x-y)^2/2*ψ₀ u+(x-y)^2*(x+y)/4*ψ₁ u)| ≤
      B*τ^2*(x^2+y^2)*χ₁ u := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hx
  have h₁ := hL.t₀ u x hx
  have h₂ := hL.t₀ u y hy
  have hχ := hL.nonneg u
  have he : (x-y)/2*(φ (x+u)-φ (y+u))-((x-y)^2/2*ψ₀ u+(x-y)^2*(x+y)/4*ψ₁ u) =
      (x-y)/2*((φ (x+u)-φ u-x*ψ₀ u-x^2/2*ψ₁ u)-(φ (y+u)-φ u-y*ψ₀ u-y^2/2*ψ₁ u)) := by ring
  have h₃ : |(φ (x+u)-φ u-x*ψ₀ u-x^2/2*ψ₁ u)-(φ (y+u)-φ u-y*ψ₀ u-y^2/2*ψ₁ u)| ≤
      B*(τ*(x^2+y^2))*χ₁ u := by
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    exact le_of_eq (by ring)
  have h₄ : |(x-y)/2| ≤ τ := by
    rw [abs_div,abs_two]
    linarith [abs_sub x y]
  rw [he,abs_mul]
  calc _ ≤ τ*(B*(τ*(x^2+y^2))*χ₁ u) := mul_le_mul h₄ h₃ (abs_nonneg _) hτ
    _ = _ := by ring

/-- The errors of `fresh_step`, collected. -/
theorem step_algebra {d B τ X θ N t c S a A₀ A₁ m₀ m₁ M₀ M₁ : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hX : 0 ≤ X) (hθ : 0 ≤ θ)
    (hθ' : 3*θ = B*(54*t/N*(16*|c|+6)*τ)) (hκ : |d*S/(2*(N-1))| ≤ τ)
    (E₁ : |a-(A₀+A₁)| ≤ B*τ^2*(6*(1/d)*X)) (E₂ : |A₀-1/d*m₀| ≤ θ*(1/d)*X)
    (E₃ : |A₁-S/(2*(N-1))*m₁| ≤ θ*(τ*(1/d))*X) (E₄ : |M₀-m₀| ≤ θ*τ*X+B*(3*(τ*τ)*X))
    (E₅ : |M₁-m₁| ≤ B*(3*τ*X)) :
    |d*a-(M₀+d*S/(2*(N-1))*M₁)| ≤ B*(54*t/N*(16*|c|+6)*τ+14*(τ^2+1/d))*X := by
  set κ := d*S/(2*(N-1)) with hκ'
  have h₀ : d*(1/d) = 1 := by field_simp
  have hid : d*a-(M₀+κ*M₁) = d*(a-(A₀+A₁))+d*(A₀-1/d*m₀)+d*(A₁-S/(2*(N-1))*m₁)-
      (M₀-m₀)-κ*(M₁-m₁) := by
    have h₁ : d*(1/d*m₀) = m₀ := by rw [← mul_assoc,h₀,one_mul]
    have h₂ : d*(S/(2*(N-1))*m₁) = κ*m₁ := by rw [hκ']; ring
    linear_combination h₁+h₂
  have b₁ : |d*(a-(A₀+A₁))| ≤ 6*B*τ^2*X := by
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left E₁ hd.le).trans (le_of_eq ?_)
    linear_combination (6*B*τ^2*X)*h₀
  have b₂ : |d*(A₀-1/d*m₀)| ≤ θ*X := by
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left E₂ hd.le).trans (le_of_eq ?_)
    linear_combination (θ*X)*h₀
  have b₃ : |d*(A₁-S/(2*(N-1))*m₁)| ≤ θ*τ*X := by
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left E₃ hd.le).trans (le_of_eq ?_)
    linear_combination (θ*τ*X)*h₀
  have b₅ : |κ*(M₁-m₁)| ≤ τ*(B*(3*τ*X)) := by
    rw [abs_mul]; exact mul_le_mul hκ E₅ (abs_nonneg _) hτ
  have b₆ : θ*τ*X ≤ θ*X := by
    have := mul_le_mul_of_nonneg_left hτ₁ (mul_nonneg hθ hX)
    nlinarith
  have hR : B*(54*t/N*(16*|c|+6)*τ+14*(τ^2+1/d))*X =
      3*θ*X+14*B*τ^2*X+14*B*(1/d)*X := by rw [hθ']; ring
  have p₁ : 0 ≤ B*τ^2*X := by positivity
  have p₂ : 0 ≤ B*(1/d)*X := by positivity
  rw [hid,hR]
  have c₁ := abs_le.mp b₁
  have c₂ := abs_le.mp b₂
  have c₃ := abs_le.mp b₃
  have c₄ := abs_le.mp E₄
  have c₅ := abs_le.mp b₅
  rw [abs_le]
  constructor <;> nlinarith

theorem fresh_step (h : Slots T α β K) (hn : n < K) (hT : T.card+2*K ≤ 3*T.card)
    (hv : ∀ x, |v x| ≤ τ) (hc : 16*(|c| *τ) ≤ 1) (hτ₁ : τ ≤ 1) (hd : 0 < d)
    (hN : 1 < Fintype.card L) (hv₀ : ∑ x, v x = 0)
    (hv₂ : d*∑ x, (v x)^2 = (Fintype.card L : ℝ)-1) (hB : 0 ≤ B)
    (hL : Local φ ψ₀ ψ₁ χ₁ χ₂ B τ) :
    |d*arrMean (fun p : Q ≃ L => pairWeight v α β c n p*pairGap v α β n p*
          φ (rowScore v T p))-
        (arrMean (fun p : Q ≃ L => pairWeight v α β c n p*ψ₀ (rowScore v T p))+
          d*(∑ x, (v x)^3)/(2*((Fintype.card L : ℝ)-1))*
            arrMean (fun p : Q ≃ L => pairWeight v α β c n p*ψ₁ (rowScore v T p)))| ≤
      B*(54*T.card/Fintype.card L*(16*|c|+6)*τ+14*(τ^2+1/d))*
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
  set θ : ℝ := 18*T.card/N*(16*(|c| *τ)*B+6*τ*B) with hθ
  have hθ₀ : 0 ≤ θ := by
    have := abs_nonneg c
    have : 0 < N := by linarith
    positivity
  have hcore : 6*((T.erase (α n)).card+2*(n:ℝ))/N*(16*(|c| *τ)*B+6*τ*B) ≤ θ := by
    have h₁ : ((T.erase (α n)).card : ℝ)+2*n ≤ 3*T.card := by
      have := card_erase_le (s := T) (a := α n)
      exact_mod_cast (by omega : (T.erase (α n)).card+2*n ≤ 3*T.card)
    have : 0 < N := by linarith
    have := abs_nonneg c
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by linarith))
      (by positivity)
  have dec₀ (q : L → L → ℝ) := decouple he hm hv hc q ψ₀ χ₁ χ₂ hB hB hL.nonneg hL.b₀ hL.l₀ hL.grow
  have dec₁ (q : L → L → ℝ) := decouple he hm hv hc q ψ₁ χ₁ χ₂ hB hB hL.nonneg hL.b₁ hL.l₁ hL.grow
  have up (q : L → L → ℝ) (hq : ∀ x y, 0 ≤ q x y) :=
    decouple_upper he hm hv hc q hq χ₁ χ₂ hL.nonneg hL.grow
  have shrink {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      6*((T.erase (α n)).card+2*(n:ℝ))/N*(16*(|c| *τ)*B+6*τ*B)*a*X ≤ θ*b*X :=
    mul_le_mul_of_nonneg_right (mul_le_mul hcore hab ha hθ₀) hX₀
  -- moments of the labels
  have m₂ := gap_square (Q := Q) he hd hN hv₀ hv₂
  have m₃ := gap_cubic (Q := Q) he hN hv₀
  have sq₁ (e : Q) : arrMean (fun p : Q ≃ L => (v (p e))^2) ≤ 1/d := by
    rw [arrMean_label (fun x => (v x)^2) e]
    change _/N ≤ _
    rw [div_le_div_iff₀ (by linarith) hd]
    linarith
  have m₁ : arrMean x = 0 := by
    change arrMean (fun p : Q ≃ L => v (p (α n))) = 0
    rw [arrMean_label v,hv₀,zero_div]
  have a₁ : arrMean (fun p => |x p|) ≤ τ :=
    (arrMean_mono fun p => hv _).trans_eq (arrMean_const τ)
  have a₃ : arrMean (fun p => |(x p-y p)^2*(x p+y p)/4|) ≤ τ*(1/d) := by
    rw [← m₂,← arrMean_mul]
    refine arrMean_mono fun p => ?_
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have : |x p+y p| ≤ 2*τ := (abs_add_le _ _).trans (by linarith [hv (p (α n)),hv (p (β n))])
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (x p-y p))
    change _ ≤ τ*((x p-y p)^2/2)
    linarith
  -- the four errors
  have E₁ : |arrMean (fun p => w p*(pairGap v α β n p/2*(φ (x p+U p)-φ (y p+U p))))-
      (arrMean (fun p => (x p-y p)^2/2*(w p*ψ₀ (U p)))+
        arrMean (fun p => (x p-y p)^2*(x p+y p)/4*(w p*ψ₁ (U p))))| ≤
      B*τ^2*(6*(1/d)*X) := by
    rw [← arrMean_add,← arrMean_sub]
    refine abs_arrMean_le.trans ?_
    have h₁ := up (fun a b => (v a)^2+(v b)^2) fun a b => by positivity
    have h₂ : arrMean (fun p => ((v (p (α n)))^2+(v (p (β n)))^2)) ≤ 2*(1/d) := by
      rw [arrMean_add]; linarith [sq₁ (α n),sq₁ (β n)]
    refine (arrMean_mono (G := fun p => B*τ^2*
      (((v (p (α n)))^2+(v (p (β n)))^2)*(w p*χ₁ (U p)))) fun p => ?_).trans ?_
    · have h₃ := fresh_taylor hL hB (hv (p (α n))) (hv (p (β n))) (U p)
      have h₄ : w p*(pairGap v α β n p/2*(φ (x p+U p)-φ (y p+U p)))-
          ((x p-y p)^2/2*(w p*ψ₀ (U p))+(x p-y p)^2*(x p+y p)/4*(w p*ψ₁ (U p))) =
          w p*((x p-y p)/2*(φ (x p+U p)-φ (y p+U p))-
            ((x p-y p)^2/2*ψ₀ (U p)+(x p-y p)^2*(x p+y p)/4*ψ₁ (U p))) := by
        change w p*((x p-y p)/2*_)-_ = _; ring
      rw [h₄,abs_mul,abs_of_pos (hw p)]
      refine (mul_le_mul_of_nonneg_left h₃ (hw p).le).trans (le_of_eq ?_)
      change w p*(B*τ^2*((v (p (α n)))^2+(v (p (β n)))^2)*χ₁ (U p)) = _
      ring
    · rw [arrMean_mul]
      refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by positivity)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hX₀).trans
        (le_of_eq (by ring))
  have E₂ : |arrMean (fun p => (x p-y p)^2/2*(w p*ψ₀ (U p)))-
      1/d*arrMean (fun p => w p*ψ₀ (U p))| ≤ θ*(1/d)*X := by
    have h₁ := dec₀ fun a b => (v a-v b)^2/2
    rw [m₂] at h₁
    refine h₁.trans (shrink (arrMean_nonneg fun _ => abs_nonneg _) (le_of_eq ?_))
    rw [← m₂]; congr 1; funext p; exact abs_of_nonneg (by positivity)
  have E₃ : |arrMean (fun p => (x p-y p)^2*(x p+y p)/4*(w p*ψ₁ (U p)))-
      (∑ x, (v x)^3)/(2*(N-1))*arrMean (fun p => w p*ψ₁ (U p))| ≤ θ*(τ*(1/d))*X := by
    have h₁ := dec₁ fun a b => (v a-v b)^2*(v a+v b)/4
    rw [m₃] at h₁
    exact h₁.trans (shrink (arrMean_nonneg fun _ => abs_nonneg _) a₃)
  have E₄ : |arrMean (fun p => w p*ψ₀ (x p+U p))-arrMean (fun p => w p*ψ₀ (U p))| ≤
      θ*τ*X+B*(3*(τ*τ)*X) := by
    have h₁ := dec₁ fun a _ => v a
    have h₁' : arrMean (fun p : Q ≃ L => v (p (α n))) = 0 := m₁
    rw [h₁',zero_mul,sub_zero] at h₁
    have h₂ := h₁.trans (shrink (arrMean_nonneg fun _ => abs_nonneg _) a₁)
    have h₃ := up (fun a _ => τ*|v a|) fun _ _ => mul_nonneg hτ (abs_nonneg _)
    have h₄ : |arrMean (fun p => w p*(ψ₀ (x p+U p)-ψ₀ (U p)-x p*ψ₁ (U p)))| ≤
        B*(3*(τ*τ)*X) := by
      refine abs_arrMean_le.trans ((arrMean_mono (G := fun p => B*
        ((τ*|v (p (α n))|)*(w p*χ₁ (U p)))) fun p => ?_).trans ?_)
      · rw [abs_mul,abs_of_pos (hw p)]
        refine (mul_le_mul_of_nonneg_left (hL.t₁ (U p) (x p) (hv _)) (hw p).le).trans
          (le_of_eq ?_)
        change w p*(B*(τ*|v (p (α n))|)*χ₁ (U p)) = _; ring
      · rw [arrMean_mul]
        refine mul_le_mul_of_nonneg_left (h₃.trans ?_) hB
        rw [arrMean_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left a₁ hτ) (by norm_num)) hX₀
    have h₅ : arrMean (fun p => w p*ψ₀ (x p+U p))-arrMean (fun p => w p*ψ₀ (U p)) =
        arrMean (fun p : Q ≃ L => v (p (α n))*(pairWeight v α β c n p*
          ψ₁ (rowScore v (T.erase (α n)) p)))+
        arrMean (fun p => w p*(ψ₀ (x p+U p)-ψ₀ (U p)-x p*ψ₁ (U p))) := by
      rw [← arrMean_sub,← arrMean_add]
      congr 1; funext p
      change _ = x p*(w p*ψ₁ (U p))+_
      ring
    rw [h₅]
    exact (abs_add_le _ _).trans (add_le_add h₂ h₄)
  have E₅ : |arrMean (fun p => w p*ψ₁ (x p+U p))-arrMean (fun p => w p*ψ₁ (U p))| ≤
      B*(3*τ*X) := by
    have h₃ := up (fun a _ => |v a|) fun _ _ => abs_nonneg _
    rw [← arrMean_sub]
    refine abs_arrMean_le.trans ((arrMean_mono (G := fun p => B*
      (|v (p (α n))| *(w p*χ₁ (U p)))) fun p => ?_).trans ?_)
    · rw [← mul_sub,abs_mul,abs_of_pos (hw p)]
      have h₄ : |x p+U p-U p| ≤ 4*τ := by
        rw [add_sub_cancel_right]; linarith [hv (p (α n))]
      have h₅ := hL.l₁ (U p) (x p+U p) h₄
      rw [add_sub_cancel_right] at h₅
      refine (mul_le_mul_of_nonneg_left h₅ (hw p).le).trans (le_of_eq ?_)
      change w p*(B*|v (p (α n))| *χ₁ (U p)) = _; ring
    · rw [arrMean_mul]
      exact mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left a₁ (by norm_num)) hX₀)) hB
  -- size of the cubic coefficient
  have hκ : |d*(∑ x, (v x)^3)/(2*(N-1))| ≤ τ := by
    have h₁ : |∑ x, (v x)^3| ≤ τ*∑ x, (v x)^2 := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_pow]
      calc |v a|^3 = |v a| *|v a|^2 := by ring
        _ = |v a| *(v a)^2 := by rw [sq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hv a) (sq_nonneg _)
    rw [abs_div,abs_mul,abs_of_pos hd,abs_of_pos (by linarith : 0 < 2*(N-1)),
      div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h₁ hd.le
    nlinarith
  rw [fresh_antisymm h hn φ]
  simp only [hV]
  exact step_algebra hd hB hτ hτ₁ hX₀ hθ₀ (by rw [hθ]; ring) hκ E₁ E₂ E₃ E₄ E₅

end WindowHomogeneous
