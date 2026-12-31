module
public import AsymmetricCovering.UnmarkedBoth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite iid offer streams. Entry zero is the latest offer. -/
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset
noncomputable section
variable {E : Type} [Fintype E]

abbrev History (E : Type) (n : ℕ) := Fin n → E

def uniform {n : ℕ} (_ : History E n) : ℝ := ((Fintype.card E:ℝ)⁻¹)^n

theorem mean (n : ℕ) (f : List E → ℝ) :
    ∑ h : History E n, uniform h * f (List.ofFn h) = Board.mean univ n f := by
  induction n generalizing f with
  | zero =>
    rw [Fintype.sum_unique]
    simp [uniform,Board.mean]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => E)),
      Fintype.sum_prod_type,sum_comm,Board.mean,← ih]
    refine sum_congr rfl fun h _ => ?_
    rw [div_eq_mul_inv,sum_mul,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp [Fin.consEquiv_apply,List.ofFn_succ,uniform,pow_succ]
    ring

theorem uniform_sum [Nonempty E] (n : ℕ) :
    ∑ h : History E n, uniform h = 1 := by
  have h := mean n (fun _ : List E => 1)
  rw [Board.mean_constant (by simp [Fintype.card_pos])] at h
  simpa using h

theorem uniform_nonneg {n : ℕ} (h : History E n) : 0 ≤ uniform h := by
  unfold uniform
  positivity

variable {X G Ω : Type} [Fintype X] [Fintype G] [Fintype Ω] {n m : ℕ}

abbrev Internal (X E G : Type) (n m : ℕ) := X × History E n × History G m
abbrev Joint (X E G Ω : Type) (n m : ℕ) := Internal X E G n m × Ω

def internal (p : X → ℝ) (s : Internal X E G n m) :=
  p s.1 * uniform s.2.1 * uniform s.2.2

def joint (p : X → ℝ) (q : Ω → ℝ) (s : Joint X E G Ω n m) :=
  internal p s.1 * q s.2

omit [Fintype X] [Fintype Ω] in
theorem joint_nonneg {p : X → ℝ} {q : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (s : Joint X E G Ω n m) :
    0 ≤ joint p q s :=
  mul_nonneg (mul_nonneg (mul_nonneg (hp _) (uniform_nonneg _)) (uniform_nonneg _)) (hq _)

variable (E G) (n m) (p : X → ℝ) (q : Ω → ℝ)

theorem joint_expect (f : X → Ω → List E → List G → ℝ) :
    ∑ s : Joint X E G Ω n m, joint p q s *
      f s.1.1 s.2 (List.ofFn s.1.2.1) (List.ofFn s.1.2.2) =
    ∑ x, p x * ∑ y, q y * Board.mean univ n
      (fun es => Board.mean univ m (f x y es)) := by
  simp only [Fintype.sum_prod_type,joint,internal,← mean,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  symm
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => by ring

theorem first_expect [Nonempty G] (f : X → Ω → List E → ℝ) :
    ∑ s : Joint X E G Ω n m, joint p q s * f s.1.1 s.2 (List.ofFn s.1.2.1) =
      ∑ x, p x * ∑ y, q y * Board.mean univ n (f x y) := by
  have h := joint_expect E G n m p q (fun x y a _ => f x y a)
  simp_rw [Board.mean_constant (P := (univ : Finset G)) (by simp [Fintype.card_pos])] at h
  exact h

theorem second_expect [Nonempty E] (f : X → Ω → List G → ℝ) :
    ∑ s : Joint X E G Ω n m, joint p q s * f s.1.1 s.2 (List.ofFn s.1.2.2) =
      ∑ x, p x * ∑ y, q y * Board.mean univ m (f x y) := by
  have h := joint_expect E G n m p q (fun x y _ b => f x y b)
  simp_rw [Board.mean_constant (P := (univ : Finset E)) (by simp [Fintype.card_pos])] at h
  exact h

theorem base_expect [Nonempty E] [Nonempty G] (hq : ∑ y, q y = 1) (f : X → ℝ) :
    ∑ s : Joint X E G Ω n m, joint p q s * f s.1.1 = ∑ x, p x * f x := by
  have h := first_expect E G n m p q (fun x _ _ => f x)
  simp_rw [Board.mean_constant (P := (univ : Finset E)) (by simp [Fintype.card_pos]),
    ← sum_mul,hq,one_mul] at h
  exact h

theorem joint_sum [Nonempty E] [Nonempty G] (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) :
    ∑ s : Joint X E G Ω n m, joint p q s = 1 := by
  simpa [hp] using base_expect E G n m p q hq (fun _ => 1)

end
end AsymmetricCovering.Stream
