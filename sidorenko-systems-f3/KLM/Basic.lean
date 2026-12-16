module

public import KLM.Definitions

@[expose] public section

/-! Scalar kernels specify systems independently of a choice of row basis.
An ambient tuple is a solution iff every coordinate lies in the scalar kernel. -/
noncomputable section
namespace KLM
open Finset
open scoped Classical

theorem triple (x : F) : x + x + x = 0 := by revert x; decide

variable {I J : Type} {n : ℕ}

def avg [Fintype I] (f : I → ℚ) : ℚ := (∑ i, f i) / Fintype.card I

variable [Fintype I] [Fintype J]

theorem avg_congr {f g : I → ℚ} (h : ∀ i, f i = g i) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : I → ℚ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_nn {f : I → ℚ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

@[simp] theorem avg_const [Nonempty I] (c : ℚ) : avg (fun _ : I => c) = c := by
  simp [avg, mul_div_cancel_left₀, Fintype.card_ne_zero]

theorem avg_add (f g : I → ℚ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : I → ℚ) :
    avg (fun i => f i - g i) = avg f - avg g := by simp [avg, sum_sub_distrib, sub_div]

theorem avg_left (c : ℚ) (f : I → ℚ) :
    avg (fun i => c * f i) = c * avg f := by unfold avg; rw [← mul_sum, mul_div_assoc]

theorem avg_right (f : I → ℚ) (c : ℚ) :
    avg (fun i => f i * c) = avg f * c := by simp [avg, sum_mul, div_mul_eq_mul_div]

theorem avg_comm (f : I → J → ℚ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ← sum_div, div_div]
  rw [sum_comm, mul_comm]

theorem avg_prod (f : I × J → ℚ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div]
  rw [mul_comm]

theorem avg_equiv (e : I ≃ J) (f : J → ℚ) : avg (fun i => f (e i)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp, Fintype.card_congr e]

theorem avg_pi [DecidableEq I] (f : I → J → ℚ) :
    avg (fun x : I → J => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg, prod_div_distrib, Fintype.prod_sum, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

theorem avg_sq [Nonempty I] (f : I → ℚ) :
    avg f ^ 2 ≤ avg (fun i => f i ^ 2) := by
  have h := avg_nn (f := fun i => f i ^ 2 - 2 * avg f * f i + avg f ^ 2)
    (fun i => by nlinarith [sq_nonneg (f i - avg f)])
  rw [avg_add, avg_sub, avg_left, avg_const] at h
  linarith

def ind {V : Type} (A : Finset V) (v : V) : ℚ := if v ∈ A then 1 else 0

theorem ind_nn {V : Type} (A : Finset V) (v : V) : 0 ≤ ind A v := by
  unfold ind; split <;> simp

theorem avg_ind {V : Type} [Fintype V] (A : Finset V) :
    avg (ind A) = (#A : ℚ) / Fintype.card V := by simp [avg, ind]

/-- A parametrized subset of the kernel already suffices for the lower bound. -/
theorem count_lower (P : (I → F) → Prop) (A : Finset (Space n))
    (p : J → I → Space n) (inj : Function.Injective p)
    (sol : ∀ u j, P (fun i => p u i j)) :
    (∑ u, ∏ i, ind A (p u i)) ≤ (#(Solutions P A) : ℚ) := by
  classical
  let S := univ.filter (fun u => ∀ i, p u i ∈ A)
  have h : #S ≤ #(Solutions P A) := by
    let f : ↥S → ↥(Solutions P A) := fun u =>
      ⟨fun i => ⟨p u.val i, (mem_filter.mp u.property).2 i⟩,
        mem_filter.mpr ⟨mem_univ _, sol u.val⟩⟩
    have hf : Function.Injective f := by
      intro u v huv
      apply Subtype.ext
      apply inj
      funext i
      exact congrArg (fun w : ↥(Solutions P A) => (w.val i).val) huv
    simpa using Fintype.card_le_of_injective f hf
  calc
    _ = ∑ u, (if ∀ i, p u i ∈ A then (1 : ℚ) else 0) := by
      apply sum_congr rfl
      intro u _
      split
      next hu => simp [ind, hu]
      next hu =>
        push Not at hu
        obtain ⟨i, hi⟩ := hu
        exact prod_eq_zero (mem_univ i) (by simp [ind, hi])
    _ = (#S : ℚ) := by simp [S]
    _ ≤ _ := by exact_mod_cast h

theorem sufficient (P : (I → F) → Prop) (A : Finset (Space n)) (m : ℕ)
    (p : J → I → Space n) (inj : Function.Injective p)
    (sol : ∀ u j, P (fun i => p u i j))
    (size : Fintype.card J * Fintype.card (Space n) ^ m = Fintype.card (Space n) ^ Fintype.card I)
    (bound : avg (ind A) ^ Fintype.card I ≤ avg (fun u => ∏ i, ind A (p u i))) :
    #(Solutions P A) * Fintype.card (Space n) ^ m ≥ #A ^ Fintype.card I := by
  have hn : (0 : ℚ) < Fintype.card (Space n) := Nat.cast_pos.mpr Fintype.card_pos
  have hj : (0 : ℚ) < Fintype.card J := by
    have : Fintype.card J ≠ 0 := fun h => by
      rw [h, zero_mul] at size
      exact (pow_ne_zero _ Fintype.card_ne_zero) size.symm
    positivity
  rw [avg_ind, div_pow, avg, ← Nat.cast_pow (Fintype.card (Space n)), ← size, Nat.cast_mul, Nat.cast_pow, mul_comm (Fintype.card J : ℚ),
      ← div_div, div_le_div_iff_of_pos_right hj, div_le_iff₀ (by positivity)] at bound
  exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right (count_lower P A p inj sol)
    (by positivity : (0 : ℚ) ≤ (Fintype.card (Space n) : ℚ)^m))

end KLM
