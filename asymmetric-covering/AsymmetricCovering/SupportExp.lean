module
public import AsymmetricCovering.SupportMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite bounded-differences estimate by successive one-coordinate averaging. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Real
noncomputable section
variable {A I : Type} [Fintype A] [Nonempty A]

theorem avg_dist (f : A → ℝ) (hd : ∀ a b, f a ≤ f b + 1) (x : A) :
    |avg f - f x| ≤ 1 := by
  have h1 := avg_le (fun a => hd x a)
  have h2 := avg_le (fun a => hd a x)
  rw [avg_const,avg_add,avg_const] at h1
  rw [avg_const] at h2
  rw [abs_le]
  constructor <;> linarith

theorem small_mgf (f : A → ℝ) (hd : ∀ a b, f a ≤ f b + 1) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    avg (fun a => exp (-u * f a)) ≤ exp (u^2) * exp (-u * avg f) := by
  let d := fun a => u * (avg f - f a)
  have h (a : A) : exp (d a) ≤ (1 + u^2) + d a := by
    have hda : |d a| ≤ u := by
      unfold d
      rw [abs_mul,abs_of_nonneg hu]
      exact mul_le_of_le_one_right hu (avg_dist f hd a)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hda 2
    rw [sq_abs] at hs
    linarith [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hda.trans hu'))]
  have hb := avg_le h
  rw [avg_add,avg_const,show avg d = 0 by
    unfold d
    rw [avg_mul,avg_sub,avg_const,sub_self,mul_zero],add_zero] at hb
  have he (a : A) : exp (-u * f a) = exp (-u * avg f) * exp (d a) := by
    rw [← exp_add]
    unfold d
    congr 1
    ring
  simp_rw [he]
  rw [avg_mul,mul_comm (exp (u^2))]
  exact mul_le_mul_of_nonneg_left (hb.trans (by linarith [add_one_le_exp (u^2)])) (exp_pos _).le

variable [DecidableEq I] [Fintype I]

def changes (f : (I → A) → ℝ) := ∀ (i : I) x y, (∀ j, j ≠ i → x j = y j) → f x ≤ f y + 1

omit [Fintype I] in
theorem smooth_changes (i : I) (f : (I → A) → ℝ) (hf : changes f) :
    changes (step i f) := by
  intro j x y he
  unfold step
  rw [← avg_const (A := A) 1,← avg_add]
  apply avg_le
  intro a
  apply hf j
  intro k hk
  by_cases h : k = i
  · subst k
    simp
  · simp [h,he k hk]

theorem mgf (s : Finset I) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (f : (I → A) → ℝ) (hf : changes f)
    (hs : ∀ x y : I → A, (∀ i ∈ s, x i = y i) → f x = f y) :
    avg (fun x => exp (-u * f x)) ≤ exp (s.card * u^2 - u * avg f) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let a := Classical.arbitrary A
    have he : f = fun _ => f (fun _ => a) :=
      funext fun x => hs x _ (by simp)
    rw [he,avg_const,avg_const]
    simp [neg_mul]
  | @insert i s hi ih =>
    have hs' (x y : I → A) (h : ∀ j ∈ s, x j = y j) : step i f x = step i f y := by
      unfold step
      apply congrArg avg
      apply funext
      intro a
      apply hs
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp
      · have hn : j ≠ i := fun hji => hi (hji ▸ hj)
        simp [hn,h j hj]
    have h1 := ih _ (smooth_changes i f hf) hs'
    rw [avg_step] at h1
    have h2 (x : I → A) : step i (fun y => exp (-u * f y)) x ≤
        exp (u^2) * exp (-u * step i f x) := by
      apply small_mgf (fun a => f (Function.update x i a)) _ u hu hu'
      intro a b
      exact hf i _ _ (fun j hj => by simp [hj])
    have h3 := avg_le h2
    rw [avg_step,avg_mul] at h3
    apply h3.trans
    apply (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans
    rw [← exp_add,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (congrArg exp (by ring))

theorem simultaneous {Y : Type} [Fintype Y] (f : Y → (I → A) → ℝ)
    (hf : ∀ y, changes (f y)) (q u b : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (hm : ∀ y, q + b ≤ avg (f y))
    (hs : Fintype.card Y * exp (Fintype.card I * u^2 - u * b) < 1) :
    ∃ x, ∀ y, q < f y x := by
  let T := fun y x => exp (u*q - u * f y x)
  have h (y : Y) : avg (T y) ≤ exp (Fintype.card I * u^2 - u * b) := by
    have h1 := mgf univ u hu.le hu' (f y) (hf y)
      (fun x z he => congrArg (f y) (funext fun i => he i (mem_univ i)))
    have he (x : I → A) : T y x = exp (u*q) * exp (-u * f y x) := by
      rw [← exp_add,neg_mul,← sub_eq_add_neg]
    unfold T at he ⊢
    simp_rw [he]
    rw [avg_mul]
    apply (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,card_univ]
    linarith [mul_le_mul_of_nonneg_left (hm y) hu.le]
  have hsum : avg (fun x => ∑ y, T y x) < 1 := by
    rw [avg_sum]
    apply lt_of_le_of_lt (sum_le_sum fun y _ => h y)
    rwa [sum_const,nsmul_eq_mul,card_univ]
  obtain ⟨x,hx⟩ := avg_pick _ hsum
  refine ⟨x,fun y => ?_⟩
  have hy := (single_le_sum (f := fun y => T y x)
    (fun _ _ => (exp_pos _).le) (mem_univ y)).trans_lt hx
  unfold T at hy
  rw [exp_lt_one_iff,sub_neg] at hy
  exact lt_of_mul_lt_mul_left hy hu.le

end
end AsymmetricCovering.Liu
