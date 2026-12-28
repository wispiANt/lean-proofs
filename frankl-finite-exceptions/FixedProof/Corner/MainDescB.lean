module

public import FixedProof.Corner.MainDescA

@[expose] public section

set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-- the parts of `Ok` that are deterministic along `k` more steps -/
structure Pre (P : Dat r) (κ : ℝ) (k : ℕ) (x : Nd r) : Prop where
  m1 : k + 1 ≤ x.m
  wm : |(x.m : ℝ) - P.w| + k ≤ P.et * P.w
  D0 : (P.d : ℝ) ≤ x.D
  D1 : x.D + 2 * κ * P.h * k ≤ P.d + P.et * P.t
  tm : Tm P.t x.m x.S

namespace Env
variable {δ C κ : ℝ} {P : Dat r} (E : Env δ C P)
include E

theorem pre_child (hκ : 0 ≤ κ) {k : ℕ} {x : Nd r} (hp : Pre P κ (k + 1) x) (hx : P.Ok x) (i : Fin r) :
    Pre P κ k (P.child κ x i) := by
  have hm : ((x.m - 1 : ℕ) : ℝ) = x.m - 1 := by rw [Nat.cast_sub (by have := hp.m1; omega)]; simp
  obtain ⟨p0, -⟩ := E.pp_mem hx
  have p2 := E.pp2 hx
  have h0 := E.N.h0
  have k0 : (0:ℝ) ≤ κ * P.h * P.pp x := by positivity
  have k2 : κ * P.h * P.pp x ≤ 2 * κ * P.h := by
    have := mul_le_mul_of_nonneg_left p2 (mul_nonneg hκ h0.le); linarith
  refine ⟨by change k + 1 ≤ x.m - 1; have := hp.m1; omega, ?_, ?_, ?_, child_tm P κ hx i⟩
  · change |((x.m - 1 : ℕ) : ℝ) - P.w| + k ≤ _
    rw [hm]
    have := hp.wm
    have : |(x.m : ℝ) - 1 - P.w| ≤ |(x.m : ℝ) - P.w| + 1 := by
      rw [show (x.m : ℝ) - 1 - P.w = (x.m - P.w) + (-1) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg, abs_one])
    push_cast at *; linarith
  · change (P.d : ℝ) ≤ x.D + κ * P.h * P.pp x
    linarith [hp.D0]
  · change x.D + κ * P.h * P.pp x + 2 * κ * P.h * k ≤ _
    have := hp.D1; push_cast at this; linarith

theorem not_ok (hκ : 0 ≤ κ) {k : ℕ} {x : Nd r} (hp : Pre P κ k x) (hx : ¬ P.Ok x) {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (θ * (P.et * P.t)) ≤ P.pot θ x := by
  have hk : ∀ l : Fin r, Real.exp (θ * P.dv x l) + Real.exp (-(θ * P.dv x l)) + Real.exp (θ * P.cap x l) ≤ P.pot θ x :=
    fun l => single_le_sum (f := fun l => Real.exp (θ * P.dv x l) + Real.exp (-(θ * P.dv x l)) + Real.exp (θ * P.cap x l))
      (fun l _ => by positivity) (mem_univ l)
  by_contra hlt
  push_neg at hlt
  apply hx
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h0 := E.N.h0
  refine ⟨by have := hp.m1; omega, by linarith [hp.wm], hp.D0, ?_, hp.tm, fun l I hI => ?_, fun l => ?_⟩
  · have := hp.D1; have : 0 ≤ 2 * κ * P.h * k := by positivity
    linarith
  · by_contra hs
    push_neg at hs
    have c1 : (I.card : ℝ) ≤ (((x.S l).sup Finset.card : ℕ) : ℝ) := by exact_mod_cast Finset.le_sup (f := Finset.card) hI
    have c2 : P.et * P.t ≤ P.cap x l := le_max_of_le_left (by linarith)
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left c2 hθ)
    have := hk l
    linarith [Real.exp_pos (θ * P.dv x l), Real.exp_pos (-(θ * P.dv x l))]
  · by_contra hs
    push_neg at hs
    have := hk l
    have p1 := Real.exp_pos (θ * P.dv x l); have p2 := Real.exp_pos (-(θ * P.dv x l)); have p3 := Real.exp_pos (θ * P.cap x l)
    rcases lt_abs.mp hs with h | h
    · have : Real.exp (θ * (P.et * P.t)) ≤ Real.exp (θ * P.dv x l) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by unfold Dat.dv; linarith) hθ)
      linarith
    · have : Real.exp (θ * (P.et * P.t)) ≤ Real.exp (-(θ * P.dv x l)) := by
        rw [Real.exp_le_exp, ← mul_neg]; exact mul_le_mul_of_nonneg_left (by unfold Dat.dv; linarith) hθ
      linarith

/-- the weight of the bad paths against the potential -/
theorem bad_pot (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) : ∀ (k : ℕ) (x : Nd r), Pre P κ k x →
    P.bad κ k x ≤ Real.exp (-(θ * (P.et * P.t))) *
      (Real.exp ((θ * (4 * C * P.h) + 4 * θ ^ 2) * k) * (P.pot θ x + r * k)) := by
  set β := θ * (4 * C * P.h) + 4 * θ ^ 2 with hβ
  have h0 := E.N.h0
  have C0 := E.C0
  have β0 : 0 ≤ β := by positivity
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have off : ∀ (k : ℕ) (x : Nd r), Pre P κ k x → ¬ P.Ok x →
      1 ≤ Real.exp (-(θ * (P.et * P.t))) * (Real.exp (β * k) * (P.pot θ x + r * k)) := fun k x hp hx => by
    have a := E.not_ok hκ hp hx hθ0
    have b : 1 ≤ Real.exp (β * k) := Real.one_le_exp (by positivity)
    have c : P.pot θ x ≤ Real.exp (β * k) * (P.pot θ x + r * k) := by
      have := P.pot_nonneg θ x
      have : (0:ℝ) ≤ r * k := by positivity
      nlinarith
    calc (1:ℝ) = Real.exp (-(θ * (P.et * P.t))) * Real.exp (θ * (P.et * P.t)) := by rw [← Real.exp_add]; simp
      _ ≤ _ := by gcongr; exact a.trans c
  have nn : ∀ (k : ℕ) (x : Nd r), 0 ≤ Real.exp (-(θ * (P.et * P.t))) * (Real.exp (β * k) * (P.pot θ x + r * k)) :=
    fun k x => by have := P.pot_nonneg θ x; positivity
  intro k
  induction k with
  | zero =>
    intro x hp
    by_cases hx : P.Ok x
    · have : P.bad κ 0 x = 0 := by simp [Dat.bad, hx]
      rw [this]; exact nn 0 x
    · have : P.bad κ 0 x = 1 := by simp [Dat.bad, hx]
      rw [this]; exact off 0 x hp hx
  | succ k ih =>
    intro x hp
    by_cases hx : P.Ok x
    · rw [bad_succ hx]
      have hpr0 := E.pr_nonneg hx
      have hpr1 := pr_sum P x
      calc ∑ i, P.pr x i * P.bad κ k (P.child κ x i)
          ≤ ∑ i, P.pr x i * (Real.exp (-(θ * (P.et * P.t))) * (Real.exp (β * k) * (P.pot θ (P.child κ x i) + r * k))) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ (E.pre_child hκ hp hx i)) (hpr0 i)
        _ = Real.exp (-(θ * (P.et * P.t))) * (Real.exp (β * k) * (∑ i, P.pr x i * P.pot θ (P.child κ x i) + r * k)) := by
            have e : ∀ i, P.pr x i * (Real.exp (-(θ * (P.et * P.t))) * (Real.exp (β * k) * (P.pot θ (P.child κ x i) + r * k))) =
                Real.exp (-(θ * (P.et * P.t))) * Real.exp (β * k) * (P.pr x i * P.pot θ (P.child κ x i)) +
                Real.exp (-(θ * (P.et * P.t))) * Real.exp (β * k) * (r * k) * P.pr x i := fun i => by ring
            simp_rw [e]
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, hpr1]
            ring
        _ ≤ Real.exp (-(θ * (P.et * P.t))) * (Real.exp (β * k) * (Real.exp β * P.pot θ x + r + r * k)) := by
            gcongr; exact E.pot_step hx hκ hκ1 hθ0 hθ
        _ ≤ Real.exp (-(θ * (P.et * P.t))) * (Real.exp (β * ↑(k + 1)) * (P.pot θ x + r * ↑(k + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have e1 : Real.exp (β * ↑(k + 1)) = Real.exp (β * k) * Real.exp β := by
              rw [← Real.exp_add]; push_cast; ring_nf
            rw [e1]
            have b : 1 ≤ Real.exp β := Real.one_le_exp β0
            have := P.pot_nonneg θ x
            have bk := Real.exp_pos (β * k)
            have : (0:ℝ) ≤ r * k := by positivity
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ Real.exp (β * k) * (r + r * k))]
    · have : P.bad κ (k + 1) x = 1 := by simp [Dat.bad, hx]
      rw [this]; exact off (k + 1) x hp hx

end Env
end Corner
