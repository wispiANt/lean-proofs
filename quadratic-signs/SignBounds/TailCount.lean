module
public import SignBounds.TailHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n k : ℕ}

theorem nz_eq {A : Finset (Cube n)} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hA : A = univ.filter (fun x => 0 < f x)) (x : Cube n) :
    nz (f x) = if x ∈ A then 1 else 0 := by
  by_cases h : f x = 0
  · simp [hA,nz,h]
  · simp [hA,nz,h, lt_of_le_of_ne (hf x) (Ne.symm h)]

theorem occ_model {A : Finset (Cube n)} {f : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x, f (anti x) = f x) (hA : A = univ.filter (fun x => 0 < f x))
    (e : Fin (k+1) ↪ Fin n) (u : Cube k) :
    occup (model e f u) = Fintype.card (Cube k) *
      ((∑ x ∈ A, mark (cell e) u x) / (Fintype.card (Cube n):ℝ)) := by
  change avg (fun x => nz (f (put e (rep u) x))) = _
  rw [cell_avg e (fun x => nz (f x)) (by intro x; rw [he])]
  simp only [avg, nz_eq hf hA, mul_ite, mul_one, mul_zero]
  simp

theorem par_count {A : Finset (Cube n)} (hp : Parities A) (e : Fin 4 ↪ Fin n)
    (b : Bool) :
    3/64 ≤ (∑ x ∈ A, if color (head e x) = b then (1:ℝ) else 0) /
      (Fintype.card (Cube n) : ℝ) := by
  have h := hp e b
  have hi (x y : Bool) : sign x = sign y ↔ x = y := by
    cases x <;> cases y <;> norm_num [sign]
  have hsign (x : Cube n) : sign (x (e 0))*sign (x (e 1))*sign (x (e 2))*sign (x (e 3)) =
      sign (color (head e x)) := color_sign (head e x)
  simp only [avg,hsign,hi] at h
  rw [← show univ.filter (fun x => x ∈ A) = A by simp, sum_filter]
  have hswap (x : Cube n) :
      (if x ∈ A then if color (head e x) = b then (1:ℝ) else 0 else 0) =
      if color (head e x) = b then if x ∈ A then (1:ℝ) else 0 else 0 := by
    split_ifs <;> rfl
  simp_rw [hswap]
  exact h

theorem count_four {A : Finset (Cube n)} {f : Cube n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f (anti x) = f x)
    (hA : A = univ.filter (fun x => 0 < f x)) (hp : Parities A)
    (e : Fin 4 ↪ Fin n) (u : Cube 3) :
    occup (model e f u) ≤ 8*((A.card:ℝ)/Fintype.card (Cube n))-3/8 := by
  have hc := par_count hp e (!three u)
  have h := sum_le_sum (s := A) (f := fun x => mark (cell e) u x +
      if color (head e x) = !three u then (1:ℝ) else 0) (g := fun _ => (1:ℝ)) (by
    intro x _
    by_cases hx : cell e x = u
    · have hh : color (head e x) = three u := (color_code _).symm.trans (congrArg three hx)
      simp [hh,mark,hx]
    · simp only [mark,hx,ite_false,zero_add]
      split <;> norm_num)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  have ht := div_le_div_of_nonneg_right h (show 0 ≤ (Fintype.card (Cube n):ℝ) by positivity)
  rw [add_div] at ht
  rw [occ_model hf he hA]
  rw [show (Fintype.card (Cube 3):ℝ) = 8 by norm_num [Cube]]
  linarith only [hc,ht]

theorem count_five {A : Finset (Cube n)} {f : Cube n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f (anti x) = f x)
    (hA : A = univ.filter (fun x => 0 < f x)) (hp : Parities A)
    (e : Fin 5 ↪ Fin n) (u v : Cube 4) (huv : u ≠ v) :
    occup (model e f u)+occup (model e f v) ≤
      16*((A.card:ℝ)/Fintype.card (Cube n))-3/4 := by
  obtain ⟨i,hi⟩ := common u v
  let e' := i.succAboveEmb.trans e
  let col := fun w => color (omitAt i (rep w))
  have hm (x : Cube n) : color (head e' x) = col (cell e x) := by
    change color (omitAt i (head e x)) = _
    have h := (code_eq (head e x) (cell e x)).mp rfl
    rcases h with h|h
    · exact congrArg (fun y => color (omitAt i y)) h
    · exact (congrArg (fun y => color (omitAt i y)) h).trans (color_anti _)
  have hc := par_count hp e' (!col u)
  have h := sum_le_sum (s := A) (f := fun x => (mark (cell e) u x + mark (cell e) v x) +
      if color (head e' x) = !col u then (1:ℝ) else 0) (g := fun _ => (1:ℝ)) (by
    intro x _
    rw [hm]
    by_cases hx : cell e x = u
    · simp [mark,hx,huv]
    by_cases hy : cell e x = v
    · have hc' : col u = col v := hi
      simp [mark,hy,Ne.symm huv,hc']
    · simp only [mark,hx,hy,ite_false,zero_add]
      split <;> norm_num)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  have ht := div_le_div_of_nonneg_right h (show 0 ≤ (Fintype.card (Cube n):ℝ) by positivity)
  rw [add_div,add_div] at ht
  rw [occ_model hf he hA,occ_model hf he hA]
  rw [show (Fintype.card (Cube 4):ℝ) = 16 by norm_num [Cube]]
  linarith only [hc,ht]

end QuadraticSigns.Tail
