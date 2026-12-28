module

public import Joined.Exchange
public import Joined.Tree.CurvaturePositionalExchange

@[expose] public section

open Finset Window WindowCompare
open scoped BigOperators Pointwise

namespace WindowTree

/-- The exchange identity written on a fixed pair of straddling
positions. The test may be translated by a score from the other
part of the central row. -/
theorem curvature_positional_pairing {n k : ℕ} {A : Row n} (hA : A ∈ slice n k)
    (hk : 0 < k) (hkn : k < n) (s t : Fin n) (hs : s ∈ A) (ht : t ∉ A)
    (c : Fin n → ℝ) (hc : Centered c) (b : ℝ) (h : ℝ → ℝ) :
    let κ := (n : ℝ)/(k*((n : ℝ)-k))
    let Z (p : Equiv.Perm (Fin n)) := score c (p • A)
    let Δ (p : Equiv.Perm (Fin n)) := c (p t)-c (p s)
    (𝔼 p : Equiv.Perm (Fin n), Z p*h (Z p+b)) =
      (𝔼 p : Equiv.Perm (Fin n), Δ p*(h (Z p+b+Δ p)-h (Z p+b)))/(2*κ) := by
  intro κ Z Δ
  have h0 := (exchange_identity n k hk hkn c c hc hc).2 (fun x => h (x+b))
  simp only [Window.expectation,← expect_eq_sum_div_card] at h0
  let F (X Y : Row n) :=
    (score c Y-score c X)*(h (score c Y+b)-h (score c X+b))
  have hstep (X : Row n) (r t : Fin n) (hr : r ∈ X) (ht : t ∉ X) :
      score c (insert t (X.erase r)) = score c X+(c t-c r) := by
    unfold score
    rw [sum_insert (fun h => ht (erase_subset _ _ h)),sum_erase_eq_sub hr]
    ring
  have hΔ (p : Equiv.Perm (Fin n)) : score c (p • insert t (A.erase s)) = Z p+Δ p := by
    have he : p • insert t (A.erase s) = insert (p t) ((p • A).erase (p s)) := by
      rw [smul_finset_insert,← sdiff_singleton_eq_erase,smul_finset_sdiff,
        smul_finset_singleton,sdiff_singleton_eq_erase]
      rfl
    rw [he]
    exact hstep (p • A) (p s) (p t) (show p • s ∈ p • A from (smul_mem_smul_finset_iff p).mpr hs)
      (show p • t ∉ p • A from fun h => ht ((smul_mem_smul_finset_iff p).mp h))
  have hJ : (𝔼 p : Equiv.Perm (Fin n), Δ p*(h (Z p+b+Δ p)-h (Z p+b))) =
      𝔼 X ∈ slice n k, 𝔼 xy ∈ exchanges X,
        exchangeDelta c xy*(h (score c X+exchangeDelta c xy+b)-h (score c X+b)) := by
    calc
      _ = 𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • insert t (A.erase s)) := by
        refine expect_congr rfl fun p _ => ?_
        dsimp only [F]
        rw [hΔ,show score c (p • A) = Z p from rfl,add_sub_cancel_left,add_right_comm (Z p)]
      _ = _ := by
        rw [curvature_positional_exchange_law hA hs ht F]
        refine expect_congr rfl fun X _ => ?_
        have hcX : univ \ X = Xᶜ := by ext x; simp
        rw [exchanges,expect_product,hcX]
        refine expect_congr rfl fun r hr => expect_congr rfl fun t ht => ?_
        simp only [F,hstep X r t hr (mem_compl.mp ht),exchangeDelta,add_sub_cancel_left]
  change (𝔼 p : Equiv.Perm (Fin n), (fun X => score c X*h (score c X+b)) (p • A)) = _
  rw [uniform_permuted_row hA (fun X => score c X * h (score c X+b)),hJ]
  simpa only [κ] using h0

/-- The jump-square moment of the same exchange. -/
theorem curvature_positional_jump_square {n k : ℕ} {A : Row n} (hA : A ∈ slice n k)
    (hk : 0 < k) (hkn : k < n) (s t : Fin n) (hs : s ∈ A) (ht : t ∉ A)
    (c : Fin n → ℝ) (hc : Centered c) :
    let κ := (n : ℝ)/(k*((n : ℝ)-k))
    (𝔼 p : Equiv.Perm (Fin n), (c (p t)-c (p s))^2) =
      (2*κ)*(𝔼 p : Equiv.Perm (Fin n), (score c (p • A))^2) := by
  intro κ
  have h := curvature_positional_pairing hA hk hkn s t hs ht c hc 0 id
  simp only [id_eq,add_zero,add_sub_cancel_left,← pow_two] at h
  have hκ : 0 < κ := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
    dsimp only [κ]
    exact div_pos hn (mul_pos hk' (sub_pos.mpr hkn'))
  simpa only [mul_comm] using ((eq_div_iff (by positivity : 2*κ ≠ 0)).mp h).symm

end WindowTree
