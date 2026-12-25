module

public import Pilot.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen.Long.Halving
open Finset
variable {T I X : Type} [Fintype T] [Fintype I] [Fintype X] {d : ℕ}

/-- Round masses down and fill the remaining copies at one atom. -/
theorem approximate (K : ℕ) (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hs : ∑ t, p t = 1) :
    ∃ pick : Fin K → T, ∀ (g : T → ℝ) (M : ℝ), (∀ t, |g t| ≤ M) →
      |(∑ x, g (pick x)) - K * ∑ t, p t * g t| ≤ 2 * Fintype.card T * M := by
  classical
  have hn : Nonempty T := by
    by_contra! h
    simp at hs
  let t₀ := Classical.choice hn
  let c := fun t => ⌊(K : ℝ) * p t⌋₊
  let b := fun t => (K : ℝ) * p t - c t
  have pos (t) : 0 ≤ b t := sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by simp) (hp t)))
  have total : ∑ t, b t = (K : ℝ) - ↑(∑ t, c t) := by
    simp [b,sum_sub_distrib,← mul_sum,hs]
  have hK : ∑ t, c t ≤ K := by
    have h := sum_nonneg (s := univ) (fun t _ => pos t)
    rw [total, sub_nonneg] at h
    exact_mod_cast h
  have bound : ∑ t, b t ≤ (Fintype.card T : ℝ) := by
    calc
      _ ≤ ∑ _t : T, (1:ℝ) := sum_le_sum fun t _ =>
        sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
      _ = _ := by simp
  let R := K - ∑ t, c t
  have hr : (R : ℝ) = ∑ t, b t := by rw [total,Nat.cast_sub hK]
  let r : Fin K ≃ ((Σ t, Fin (c t)) ⊕ Fin R) := Fintype.equivOfCardEq (by
    simp [Fintype.card_sigma,R,Nat.add_sub_of_le hK])
  refine ⟨fun x => Sum.elim Sigma.fst (fun _ => t₀) (r x), ?_⟩
  intro g M hg
  have he : (∑ x, g (Sum.elim Sigma.fst (fun _ => t₀) (r x))) =
      (∑ t, (c t : ℝ) * g t) + R * g t₀ := by
    rw [Equiv.sum_comp r (fun y => g (Sum.elim Sigma.fst (fun _ => t₀) y))]
    simp [Fintype.sum_sum_type,Fintype.sum_sigma]
  have hm := (abs_nonneg _).trans (hg t₀)
  have aux : |∑ t, b t * g t| ≤ Fintype.card T * M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound hm)
    rw [sum_mul]
    exact sum_le_sum fun t _ => by
      rw [abs_mul,abs_of_nonneg (pos t)]
      exact mul_le_mul_of_nonneg_left (hg t) (pos t)
  rw [he,show (∑ t, (c t : ℝ) * g t) + R * g t₀ - K * ∑ t, p t * g t =
      R * g t₀ - ∑ t, b t * g t by simp only [b,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg R),hr,two_mul,add_mul]
  exact add_le_add (mul_le_mul bound (hg t₀) (abs_nonneg _) (Nat.cast_nonneg _)) aux

/-- One denominator works simultaneously for all columns. -/
theorem sample (K : ℕ) (p : I → T → ℝ) (hp : ∀ i t, 0 ≤ p i t)
    (hs : ∀ i, ∑ t, p i t = 1) (w : I → X → X → Fin d → ℝ)
    (hw : ∀ i x y, ∑ j, |w i x y j| ≤ 1) (F : I → T → Equiv.Perm X) :
    ∃ H : Fin K → I → Equiv.Perm X, ∀ j,
      |(∑ a, score w (H a) j) - K * (∑ i, ∑ t, p i t * ∑ x, w i x (F i t x) j)| ≤
      (Fintype.card I : ℝ) * (2 * Fintype.card T * Fintype.card X) := by
  choose c hc using fun i => approximate K (p i) (hp i) (hs i)
  refine ⟨fun a i => F i (c i a), fun j => ?_⟩
  unfold score
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  apply hc i (fun t => ∑ x, w i x (F i t x) j)
  intro t
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : X, (1 : ℝ) := sum_le_sum fun x _ =>
      (single_le_sum (f := fun b => |w i x (F i t x) b|) (fun _ _ => abs_nonneg _)
        (mem_univ j)).trans (hw i x _)
    _ = _ := by simp

/-- Finite simultaneous rounding, with strict slack for integer coordinates. -/
theorem round_simplex (p : I → T → ℝ) (hp : ∀ i t, 0 ≤ p i t)
    (hs : ∀ i, ∑ t, p i t = 1) (w : I → X → X → Fin d → ℝ)
    (hw : ∀ i x y, ∑ j, |w i x y j| ≤ 1) (F : I → T → Equiv.Perm X) :
    ∃ H : I → Equiv.Perm X, ∑ j, |(∑ i, ∑ x, w i x (H i x) j) -
      ∑ i, ∑ t, p i t * ∑ x, w i x (F i t x) j| < 4*(d:ℝ)+1 := by
  let a := d * (Fintype.card I * (2 * Fintype.card T * Fintype.card X))
  let M := (Fintype.card I : ℝ) * (2 * Fintype.card T * Fintype.card X)
  have hM : d * M < (2:ℝ)^a := by
    unfold M
    exact_mod_cast (Nat.lt_two_pow_self (n := a))
  obtain ⟨Q,hQ⟩ := sample (2^a) p hp hs w hw F
  obtain ⟨G,hG⟩ := dyadic w hw a Q
  let z := fun j => ∑ i, ∑ t, p i t * ∑ x, w i x (F i t x) j
  let A := fun j => (2:ℝ)^a * score w G j - ∑ t, score w (Q t) j
  let B := fun j => (∑ t, score w (Q t) j) - (2:ℝ)^a * z j
  have hb : ∑ j, |B j| ≤ d * M := by
    calc
      _ ≤ ∑ _j : Fin d, M := sum_le_sum fun j _ => by
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using hQ j
      _ = _ := by simp
  refine ⟨G,?_⟩
  have hpos : 0 < (2:ℝ)^a := by positivity
  apply lt_of_mul_lt_mul_left _ hpos.le
  change (2:ℝ)^a * ∑ j, |score w G j - z j| < _
  have eq (j) : (2:ℝ)^a * |score w G j - z j| = |A j + B j| := by
    rw [← abs_of_pos hpos, ← abs_mul]
    unfold A B
    congr 1
    ring
  rw [mul_sum]
  simp only [eq]
  refine lt_of_le_of_lt (sum_le_sum fun j _ => abs_add_le (A j) (B j)) ?_
  rw [sum_add_distrib]
  refine lt_of_le_of_lt (add_le_add hG hb) ?_
  linarith [Nat.cast_nonneg (α := ℝ) d]

end BrualdiShen.Long.Halving
