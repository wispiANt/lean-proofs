module

public import FixedProof.Scores.MaxB
public import FixedProof.Scores.MaxC

@[expose] public section

/-! The stopped-process estimate expressed in terms of the two raw
conditional moments in Lemma 40. Either cutoff can occur first. -/

open Finset
open scoped BigOperators Classical

namespace Exchange
open Last.Sc

variable {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [Fintype Ω] [Nonempty Ω]
variable {A : ℕ → Subgroup G} {M : ℕ → Ω → ℝ}

/-- Conditional raw second moment of a step. -/
noncomputable def rawSecond (A : ℕ → Subgroup G) (M : ℕ → Ω → ℝ) (i : ℕ) (w : Ω) :=
  ce (A i) (fun v => (M (i + 1) v - M i v) ^ 2) w

theorem variance_le_raw (hM : ∀ i, Meas (A i) (M i)) (i : ℕ) (w : Ω) :
    vr A M i w ≤ rawSecond A M i w := by
  let Z := fun v => xi A M i v
  let a := dr A M i
  have ha : Meas (A i) a := by
    intro s hs v
    dsimp [a, dr]
    rw [ce_smul hs, hM i s hs]
  have a2 : Meas (A i) (fun v => a v ^ 2) := fun s hs v => congrArg (fun x : ℝ => x ^ 2) (ha s hs v)
  have ha2 : Meas (A i) (fun v => 2 * a v) :=
    fun s hs v => congrArg (fun x : ℝ => 2 * x) (ha s hs v)
  have expand : (fun v => (M (i + 1) v - M i v) ^ 2) =
      fun v => (Z v ^ 2 + (2 * a v) * Z v) + a v ^ 2 := by
    funext v
    dsimp [Z, a, xi, dr]
    ring
  unfold rawSecond
  rw [expand, ce_add, ce_add, ce_mul_meas ha2, show ce (A i) Z = fun _ => 0 from ce_xi hM i, ce_of_meas a2]
  dsimp [vr, Z]
  nlinarith [sq_nonneg (a w)]

private theorem max_mono_to {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (n : ℕ) :
    rmax f n ≤ rmax g n := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [rmax_succ, rmax_succ]
    exact max_le_max ih (h _)

/-- The probability that the field moves more than θ times one plus the
distance between the cutoffs. The conditional moment maxima bound this
probability directly, with no dependence on the number of ranks. -/
theorem cutoff_window (hA : ∀ i, A (i + 1) ≤ A i) (hM : ∀ i, Meas (A i) (M i))
    {s t : Ω → ℕ} (hs : Stop A s) (ht : Stop A t) {n : ℕ}
    (hsn : ∀ w, s w ≤ n) (htn : ∀ w, t w ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    EE (fun w => if θ * (1 + (max (s w) (t w) - min (s w) (t w) : ℕ)) <
        |M (t w) w - M (s w) w| then (1 : ℝ) else 0) ≤
      16 / θ ^ 2 * (EE (fun w => rmax (fun i => |dr A M i w|) n ^ 2) +
        2 * √(EE (fun w => rmax (fun i => rawSecond A M i w) n ^ 2))) := by
  let σ := fun w => min (s w) (t w)
  let ρ := fun w => max (s w) (t w)
  have stopσ : Stop A σ := fun i a ha w => by
    simp only [σ, min_le_iff, hs i a ha w, ht i a ha w]
  have stopρ : Stop A ρ := fun i a ha w => by
    simp only [ρ, max_le_iff, hs i a ha w, ht i a ha w]
  have h := window hA hM stopσ stopρ (n := n)
    (fun w => (min_le_left _ _).trans (le_max_left _ _))
    (fun w => max_le (hsn w) (htn w)) hθ
  have order (w : Ω) : |M (ρ w) w - M (σ w) w| = |M (t w) w - M (s w) w| := by
    rcases le_total (s w) (t w) with hz | hz
    · simp [ρ, σ, max_eq_right hz, min_eq_left hz]
    · simp [ρ, σ, max_eq_left hz, min_eq_right hz, abs_sub_comm]
  simp only [order] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (EE_mono fun w => max_mono_to (fun i => variance_le_raw hM i w) n).trans ?_
  let V := fun w => rmax (fun i => rawSecond A M i w) n
  have c := EΩ_cs V (fun _ : Ω => 1)
  change EE (fun w => V w * 1) ≤ √(EE fun w => V w ^ 2) * √(EE fun _ : Ω => (1 : ℝ) ^ 2) at c
  simpa only [mul_one, one_pow, EE_const, Real.sqrt_one] using c

end Exchange
