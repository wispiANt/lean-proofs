module

public import Shen.Structure.Separation.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Separation
open Finset Staircase
open scoped Classical
variable {m n : ℕ} {A : Board m n} {γ : ℝ}

private def mark (a b u v : ℤ) : ℝ := if a = u ∧ b = v then 1 else 0

private theorem other_patterns {u v : ℤ} (hu : IsSign u) (hv : IsSign v) (a b : ℤ) :
    mark a b (-u) v + mark a b u (-v) + mark a b (-u) (-v) ≤
      if u = a ∧ v = b then (0:ℝ) else 1 := by
  have h₁ : u ≠ -u := by unfold IsSign at hu; omega
  have h₂ : v ≠ -v := by unfold IsSign at hv; omega
  unfold mark
  split_ifs <;> first | solve | norm_num | (exfalso; grind)

private theorem neg_sign {u : ℤ} (hu : IsSign u) : IsSign (-u) := by
  unfold IsSign at *; omega

theorem robust_disagree (hs : ∀ i x, IsSign (A i x)) (i : Fin m) {x y z : Fin n}
    (h : robust A γ x y z) :
    3 * γ ≤ avg (fun j => disagree A i j x y z) := by
  let u := A i x * A i y
  let v := A i x * A i z
  have hu : IsSign u := mulSign (hs i x) (hs i y)
  have hv : IsSign v := mulSign (hs i x) (hs i z)
  let f := fun a b j => mark (A j x * A j y) (A j x * A j z) a b
  have bound (a b : ℤ) (ha : IsSign a) (hb : IsSign b) : γ ≤ avg (f a b) := by
    dsimp [f,mark]
    rw [avg_filter]
    have hm : (0:ℝ) < Fintype.card (Fin m) := by
      have : Nonempty (Fin m) := ⟨i⟩
      exact_mod_cast (Fintype.card_pos (α := Fin m))
    exact (le_div_iff₀ hm).mpr (h a b ha hb)
  have step (j) : f (-u) v j + f u (-v) j + f (-u) (-v) j ≤ disagree A i j x y z :=
    other_patterns hu hv _ _
  have he := avg_le step
  rw [avg_add,avg_add] at he
  linarith only [he,bound (-u) v (neg_sign hu) hv,bound u (-v) hu (neg_sign hv),
    bound (-u) (-v) (neg_sign hu) (neg_sign hv)]

def dense (A : Board m n) (γ : ℝ) : Prop :=
  γ * (n : ℝ)^3 ≤ (robustTriples A γ).card

theorem dense_avg (hd : dense A γ) (hn : 0 < n) :
    γ ≤ avg (fun x => avg fun y => avg fun z => if robust A γ x y z then 1 else 0) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have e : ((robustTriples A γ).card : ℝ) =
      ∑ x, ∑ y, ∑ z, if robust A γ x y z then (1:ℝ) else 0 := by
    simp only [robustTriples,card_filter,Fintype.sum_prod_type,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  unfold dense at hd
  rw [e] at hd
  simp only [avg,Fintype.card_fin,div_eq_mul_inv,← sum_mul]
  simp only [← div_eq_mul_inv,le_div_iff₀ hp]
  linarith only [hd]

theorem mean_projective (hs : ∀ i x, IsSign (A i x)) (hn : 0 < n)
    (hg : 0 ≤ γ) (hd : dense A γ) (i : Fin m) :
    γ^2 ≤ avg (fun j => min (rho A i j) (1 - rho A i j)) := by
  let g := fun x y z => if robust A γ x y z then (1:ℝ) else 0
  let f := disagree A i
  have step (x y z : Fin n) : 3 * γ * g x y z ≤ avg (fun j => f j x y z) := by
    by_cases h : robust A γ x y z
    · simpa [g,h] using robust_disagree hs i h
    have : Nonempty (Fin m) := ⟨i⟩
    simp only [g,h,↓reduceIte,mul_zero]
    rw [← avg_const (I := Fin m) 0]
    apply avg_le
    intro j
    dsimp [f,disagree]
    split <;> norm_num
  have lo := avg_le fun x => avg_le fun y => avg_le (step x y)
  simp only [avg_mul] at lo
  have hi := avg_le (avg_disagree hs hn i)
  rw [avg_mul] at hi
  have swap : avg (fun x => avg fun y => avg fun z => avg fun j => f j x y z) =
      avg (fun j => avg fun x => avg fun y => avg fun z => f j x y z) := by
    simp only [avg_comm (fun z j => f j _ _ z)]
    simp only [avg_comm (fun y j => avg fun z => f j _ y z)]
    rw [avg_comm]
  rw [swap] at lo
  have base : γ ≤ avg (fun x => avg fun y => avg fun z => g x y z) := dense_avg hd hn
  dsimp [f] at lo
  linarith only [lo,hi,mul_le_mul_of_nonneg_left base hg]

end BrualdiShen.Separation
