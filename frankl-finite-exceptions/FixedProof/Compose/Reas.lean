module

public import FixedProof.Compose.Shift
public import FixedProof.Compose.Smooth

@[expose] public section

/-! Positions are given to other rows: the change of the mean of a smooth weight, against a test of one row. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N : ℕ} {ι : Type*} [Fintype ι]
variable {κ κ₁ : Fin N → ι → ℝ} {H : (ι → ℝ) → ℝ} {C : ℝ} {R : Finset (Fin N)} {ψ : Finset (Fin N) → ℝ} {p : ℝ} {d : Fin N → ℝ} {s A : ℝ}

/-- one position -/
theorem reas_one (hs : 0 ≤ s) (hA : 0 ≤ A) (hm : Mom d s) (ha : ∀ z, |d z| ≤ A / √N) (hN : 0 < N) (hp : 0 < p) (hp1 : p ≤ 1) (hκ : ∀ q, ‖κ q‖ ≤ 1) (hκ₁ : ∀ q, ‖κ₁ q‖ ≤ 1)
    (hH : Bw 3 H C) {q : Fin N} (he : ∀ w, w ≠ q → κ w = κ₁ w) {Z : Finset (Fin N)} (hZ : p * N ≤ Z.card) (hR : ∀ w ∈ Z, (q ∈ R ↔ w ∈ R)) (x0 : ι → ℝ) :
    |avg N 0 fun π => ψ (π • R) * (H (xs x0 d κ₁ π) - H (xs x0 d κ π))| ≤ 60 * (1 + A) ^ 2 * (1 + s) * C * (1 / (p * N)) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R) := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have C0 := hH.C0
  set a := A / √N with had
  have a2 : a ^ 2 = A ^ 2 * (1 / N) := by rw [had, div_pow, Real.sq_sqrt N0.le]; ring
  have a0 : 0 ≤ a := by positivity
  set T := n4 fun π : Equiv.Perm (Fin N) => ψ (π • R) with hT
  have T0 : 0 ≤ T := n4_nonneg _
  have e1 : ∀ π, xs x0 d κ₁ π = xs x0 d κ π + d (π q) • (κ₁ q - κ q) := fun π => by
    unfold xs
    rw [← add_sum_erase _ _ (mem_univ q), ← add_sum_erase univ (fun q => d (π q) • κ q) (mem_univ q),
      sum_congr rfl fun w hw => by rw [← he w (mem_erase.mp hw).1]]
    module
  have n2 : ‖κ₁ q - κ q‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hκ q, hκ₁ q])
  have hX : ∀ z, ∀ π : Equiv.Perm (Fin N), ‖xs x0 d κ (π * Equiv.swap q z) - xs x0 d κ π‖ ≤ 8 * a := fun z π => by
    rw [xs_swap, add_sub_cancel_left]
    have := smul_dn (asl (ha (π z)) (ha (π q))) ((norm_sub_le (κ q) (κ z)).trans (add_le_add (hκ q) (hκ z)))
    linarith
  have one : √(avg N 0 fun π : Equiv.Perm (Fin N) => (fun _ => (1 : ℝ)) (π • (∅ : Finset (Fin N))) ^ 2) = 1 := by simp
  have t1 := dlin (φ := fun _ => 1) (ψ := ψ) (P := ∅) (R := R) hs hm ha hN hp hH hZ (fun w hw => by simp) hR (fun z _ π => hX z π) (ν := κ₁ q - κ q) (n2.trans (by norm_num))
  have t2 := tay (φ := fun _ => 1) (ψ := ψ) (P := ∅) (R := R) hH (xs x0 d κ) (fun π => d (π q) • (κ₁ q - κ q)) (b := 2 * a) fun π => by
    have := smul_dn (ha (π q)) n2; linarith
  rw [one, one_mul, ← hT] at t1 t2
  have split : (avg N 0 fun π => ψ (π • R) * (H (xs x0 d κ₁ π) - H (xs x0 d κ π))) =
      (avg N 0 fun π => 1 * ψ (π • R) * (H (xs x0 d κ π + d (π q) • (κ₁ q - κ q)) - H (xs x0 d κ π) - fderiv ℝ H (xs x0 d κ π) (d (π q) • (κ₁ q - κ q)))) +
        avg N 0 fun π => 1 * ψ (π • R) * (fderiv ℝ H (xs x0 d κ π) (d (π q) • (κ₁ q - κ q))) := by
    rw [← avg_add]; congr 1; funext π; rw [e1]; ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add t2 t1).trans ?_)
  set q1 := 1 / (p * N) with hq1
  have q0 : 0 ≤ q1 := by positivity
  have i1 : 1 / (N : ℝ) ≤ q1 := one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_left N0.le hp1)
  have j1 : a ^ 2 ≤ A ^ 2 * q1 := a2.trans_le (mul_le_mul_of_nonneg_left i1 (sq_nonneg _))
  calc _ = C * T * (52 * a ^ 2 + 6 * (q1 * s)) := by ring
    _ ≤ C * T * (52 * (A ^ 2 * q1) + 6 * (q1 * s)) := by gcongr
    _ = C * T * q1 * (52 * A ^ 2 + 6 * s) := by ring
    _ ≤ C * T * q1 * (60 * (1 + A) ^ 2 * (1 + s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg hA hs, mul_nonneg (sq_nonneg A) hs]
    _ = _ := by ring

/-- all positions of a set `W` -/
theorem reas (hs : 0 ≤ s) (hA : 0 ≤ A) (hm : Mom d s) (ha : ∀ z, |d z| ≤ A / √N) (hN : 0 < N) (hp : 0 < p) (hp1 : p ≤ 1) (hκ₁ : ∀ q, ‖κ₁ q‖ ≤ 1)
    (hH : Bw 3 H C) (h1 : p * N ≤ R.card) (h2 : p * N ≤ Rᶜ.card) (x0 : ι → ℝ) (W : Finset (Fin N)) : ∀ κ : Fin N → ι → ℝ, (∀ q, ‖κ q‖ ≤ 1) → (∀ q ∉ W, κ q = κ₁ q) →
    |avg N 0 fun π => ψ (π • R) * (H (xs x0 d κ₁ π) - H (xs x0 d κ π))| ≤
      W.card * (60 * (1 + A) ^ 2 * (1 + s) * C * (1 / (p * N)) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R)) := by
  classical
  induction W using Finset.induction_on with
  | empty => intro κ _ h; rw [show κ = κ₁ from funext fun q => h q (notMem_empty _)]; simp
  | insert q W hq ih =>
    intro κ hκ h
    set κ₂ : Fin N → ι → ℝ := Function.update κ q (κ₁ q) with hκ₂
    have n2 : ∀ w, ‖κ₂ w‖ ≤ 1 := fun w => by
      by_cases hw : w = q
      · subst hw; rw [hκ₂, Function.update_self]; exact hκ₁ _
      · rw [hκ₂, Function.update_of_ne hw]; exact hκ _
    have b1 := ih κ₂ n2 fun w hw => by
      by_cases hw' : w = q
      · subst hw'; rw [hκ₂, Function.update_self]
      · rw [hκ₂, Function.update_of_ne hw']; exact h w (by simp [hw, hw'])
    have b2 : |avg N 0 fun π => ψ (π • R) * (H (xs x0 d κ₂ π) - H (xs x0 d κ π))| ≤ 60 * (1 + A) ^ 2 * (1 + s) * C * (1 / (p * N)) * n4 fun π : Equiv.Perm (Fin N) => ψ (π • R) := by
      by_cases hqR : q ∈ R
      · exact reas_one hs hA hm ha hN hp hp1 hκ n2 hH (q := q) (fun w hw => by rw [hκ₂, Function.update_of_ne hw]) h1 (fun w hw => by simp [hqR, hw]) x0
      · exact reas_one hs hA hm ha hN hp hp1 hκ n2 hH (q := q) (fun w hw => by rw [hκ₂, Function.update_of_ne hw]) h2 (fun w hw => by simp [hqR, mem_compl.mp hw]) x0
    rw [card_insert_of_notMem hq]
    have e : (avg N 0 fun π => ψ (π • R) * (H (xs x0 d κ₁ π) - H (xs x0 d κ π))) =
        (avg N 0 fun π => ψ (π • R) * (H (xs x0 d κ₁ π) - H (xs x0 d κ₂ π))) + avg N 0 fun π => ψ (π • R) * (H (xs x0 d κ₂ π) - H (xs x0 d κ π)) := by
      rw [← avg_add]; congr 1; funext π; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
    push_cast; ring

end Last.Comp
