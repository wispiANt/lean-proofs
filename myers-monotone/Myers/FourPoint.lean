module

public import Mathlib

@[expose] public section

/-! From an arbitrary symmetric colouring, sampled with replacement, to the two
rational identities on 64 graphs. This is the four-point model of the averaging bridge. -/
open Finset
namespace Myers.Four
set_option linter.all false
/-- colouring of the six pairs of four draws -/
structure G where
  (ab ac ad bc bd cd : Bool)
deriving Fintype, DecidableEq
def G.R (g : G) : Fin 4 → Fin 4 → Bool :=
  ![![false, g.ab, g.ac, g.ad], ![g.ab, false, g.bc, g.bd], ![g.ac, g.bc, false, g.cd], ![g.ad, g.bd, g.cd, false]]
/-- a vector of the table, indexed by the colours of a further draw to the two roots -/
def nu (n : Fin 4 → ℤ) (x y : Bool) : ℤ := match x, y with
  | true, true => n 0 | true, false => n 1 | false, true => n 2 | false, false => n 3
def b2 (b : Bool) : ℤ := if b then 1 else 0
def mono (g : G) : ℤ :=
  b2 (g.ab && g.ac && g.ad && g.bc && g.bd && g.cd) + b2 (!g.ab && !g.ac && !g.ad && !g.bc && !g.bd && !g.cd)
/-- the square with roots 1, 2 and the independent draws 3, 4 -/
def sq (c : Bool) (n : Fin 4 → ℤ) (g : G) : ℤ := if g.ab = c then nu n g.ac g.bc * nu n g.ad g.bd else 0
/-- 540 times the first integrand -/
def f1 (g : G) : ℤ := 540 * mono g + 180 * b2 g.ab - 80 - (43 * sq false ![-1,-1,-1,2] g + 63 * sq false ![0,-1,-1,2] g
  + 9 * sq false ![1,-1,-1,2] g + 225 * sq false ![0,1,-1,0] g + 34 * sq true ![2,-1,-1,-1] g + 126 * sq true ![2,0,0,-1] g)
/-- 216 times the second integrand -/
def f2 (g : G) : ℤ := 216 * mono g + 216 * b2 g.ab - 216 * b2 (g.ab && g.ac && g.bc) - 56 - (40 * sq false ![1,-1,-1,2] g
  + 36 * sq false ![0,1,-1,0] g + 13 * sq true ![2,-1,-1,-1] g + 27 * sq true ![2,0,0,-1] g)
/-- draws in another order -/
def perm (g : G) (p : Equiv.Perm (Fin 4)) : G :=
  ⟨g.R (p 0) (p 1), g.R (p 0) (p 2), g.R (p 0) (p 3), g.R (p 1) (p 2), g.R (p 1) (p 3), g.R (p 2) (p 3)⟩
set_option maxRecDepth 100000 in
theorem avg1 : ∀ g : G, 0 ≤ ∑ p : Equiv.Perm (Fin 4), f1 (perm g p) := by decide +kernel
set_option maxRecDepth 100000 in
theorem avg2 : ∀ g : G, 0 ≤ ∑ p : Equiv.Perm (Fin 4), f2 (perm g p) := by decide +kernel

variable {V : Type*} [Fintype V] (r : V → V → Bool)
/-- colours of a quadruple of draws -/
def gr (v : Fin 4 → V) : G := ⟨r (v 0) (v 1), r (v 0) (v 2), r (v 0) (v 3), r (v 1) (v 2), r (v 1) (v 3), r (v 2) (v 3)⟩
theorem gr_perm (hr : ∀ x y, r x y = r y x) (v : Fin 4 → V) (p : Equiv.Perm (Fin 4)) : gr r (v ∘ p) = perm (gr r v) p := by
  have key : ∀ i j : Fin 4, i ≠ j → (gr r v).R i j = r (v i) (v j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl | exact hr _ _
  simp only [gr, perm, Function.comp]
  congr 1 <;> exact (key _ _ (p.injective.ne (by decide))).symm
/-- exchangeability: an average that is pointwise nonnegative gives a nonnegative expectation -/
theorem exch (hr : ∀ x y, r x y = r y x) (f : G → ℤ) (hf : ∀ g, 0 ≤ ∑ p : Equiv.Perm (Fin 4), f (perm g p)) :
    0 ≤ ∑ v : Fin 4 → V, f (gr r v) := by
  have h1 : ∀ p : Equiv.Perm (Fin 4), ∑ v : Fin 4 → V, f (perm (gr r v) p) = ∑ v : Fin 4 → V, f (gr r v) := fun p => by
    rw [← Equiv.sum_comp (Equiv.arrowCongr p.symm (Equiv.refl V)) (fun v => f (gr r v))]
    exact sum_congr rfl fun v _ => by rw [← gr_perm r hr]; rfl
  have h2 : 0 ≤ ∑ p : Equiv.Perm (Fin 4), ∑ v : Fin 4 → V, f (perm (gr r v) p) := by
    rw [sum_comm]; exact sum_nonneg fun v _ => hf _
  simp only [h1, sum_const, smul_eq_mul, nsmul_eq_mul] at h2
  exact nonneg_of_mul_nonneg_right h2 (by simp [Fintype.card_perm, Nat.factorial])
theorem sum4 (F : V → V → V → V → ℤ) : ∑ v : Fin 4 → V, F (v 0) (v 1) (v 2) (v 3) = ∑ a, ∑ b, ∑ c, ∑ d, F a b c d := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun v => (v 0, v 1, v 2, v 3), fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2], fun v => ?_, fun x => ?_⟩ _ _ fun v => rfl
  · ext i; fin_cases i <;> rfl
  · rfl
/-- conditional independence of draws 3 and 4 -/
theorem sq_nonneg (c : Bool) (n : Fin 4 → ℤ) : 0 ≤ ∑ v : Fin 4 → V, sq c n (gr r v) := by
  have : ∑ v : Fin 4 → V, sq c n (gr r v) = ∑ a, ∑ b, if r a b = c then (∑ x, nu n (r a x) (r b x)) ^ 2 else 0 := by
    rw [show (∑ v : Fin 4 → V, sq c n (gr r v)) = _ from
      sum4 (fun a b x y => if r a b = c then nu n (r a x) (r b x) * nu n (r a y) (r b y) else 0)]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [_root_.pow_two, sum_mul_sum]
    · simp
  rw [this]; exact sum_nonneg fun a _ => sum_nonneg fun b _ => by split_ifs <;> positivity

/-- The left sides are `N^4 (A+B)`, `N^4 P`, `N^4 R` written as sums over quadruples. -/
theorem four_point (hr : ∀ x y, r x y = r y x) :
    4 * (Fintype.card V : ℤ) ^ 4 ≤ ∑ v : Fin 4 → V, (27 * mono (gr r v) + 9 * b2 (r (v 0) (v 1))) ∧
    7 * (Fintype.card V : ℤ) ^ 4 ≤ ∑ v : Fin 4 → V, (27 * mono (gr r v) + 27 * b2 (r (v 0) (v 1))
      - 27 * b2 (r (v 0) (v 1) && r (v 0) (v 2) && r (v 1) (v 2))) := by
  have hc : ∑ v : Fin 4 → V, (1 : ℤ) = (Fintype.card V : ℤ) ^ 4 := by simp
  have s := fun c n => sq_nonneg r c n
  constructor
  · have h := exch r hr f1 avg1
    simp only [f1, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
    have h80 : ∑ v : Fin 4 → V, (80 : ℤ) = 80 * (Fintype.card V : ℤ) ^ 4 := by rw [← hc, mul_sum]; simp
    rw [h80] at h
    simp only [sum_add_distrib, ← mul_sum]
    have e : ∑ v : Fin 4 → V, b2 (gr r v).ab = ∑ v : Fin 4 → V, b2 (r (v 0) (v 1)) := rfl
    rw [e] at h
    linarith [s false ![-1,-1,-1,2], s false ![0,-1,-1,2], s false ![1,-1,-1,2], s false ![0,1,-1,0], s true ![2,-1,-1,-1], s true ![2,0,0,-1]]
  · have h := exch r hr f2 avg2
    simp only [f2, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
    have h80 : ∑ v : Fin 4 → V, (56 : ℤ) = 56 * (Fintype.card V : ℤ) ^ 4 := by rw [← hc, mul_sum]; simp
    rw [h80] at h
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have e : ∑ v : Fin 4 → V, b2 (gr r v).ab = ∑ v : Fin 4 → V, b2 (r (v 0) (v 1)) := rfl
    have e' : ∑ v : Fin 4 → V, b2 ((gr r v).ab && (gr r v).ac && (gr r v).bc) =
      ∑ v : Fin 4 → V, b2 (r (v 0) (v 1) && r (v 0) (v 2) && r (v 1) (v 2)) := rfl
    rw [e, e'] at h
    linarith [s false ![1,-1,-1,2], s false ![0,1,-1,0], s true ![2,-1,-1,-1], s true ![2,0,0,-1]]
end Myers.Four
