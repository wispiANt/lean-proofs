module

public import Joined.MatchingCanonicalDirichlet

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The one-coordinate matching Dirichlet estimate survives
averaging over the other terminal slice by Cauchy–Schwarz. -/
theorem matching_product_dirichlet {n m k l : ℕ} (hn : 2 ≤ n)
    (F : Row n → Row m → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (𝔼 V : SlicePoint m l, 𝔼 π : Equiv.Perm (Fin n), 𝔼 U : SlicePoint n k,
      matchingNoiseSquaredChange p
        ((consecutiveMatching n π).map (fun e => relabelSlice (n := n) (k := k)
          (Equiv.swap e.val.1 e.val.2))) (fun X => F X.val V.val) U) ≤
      2*p/(n : ℝ)*
        Real.sqrt (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k, (F U.val V.val)^2)*
        Real.sqrt (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k,
          (hiddenExchangeSum (fun X => F X V.val) U.val)^2) := by
  let A (V : SlicePoint m l) := Real.sqrt (𝔼 U : SlicePoint n k, (F U.val V.val)^2)
  let B (V : SlicePoint m l) :=
    Real.sqrt (𝔼 U : SlicePoint n k, (hiddenExchangeSum (fun X => F X V.val) U.val)^2)
  let c := 2*p/(n : ℝ)
  have hc : 0 ≤ c := by unfold c; exact div_nonneg (mul_nonneg (by norm_num) hp.1) (Nat.cast_nonneg _)
  have hPt (V : SlicePoint m l) := canonical_slice_matching_dirichlet (k := k) hn
    (fun X => F X V.val) p hp
  refine (expect_le_expect (fun V _ => hPt V)).trans ?_
  change (𝔼 V, c*A V*B V) ≤ c*Real.sqrt _*Real.sqrt _
  simp only [mul_assoc,← mul_expect]
  apply mul_le_mul_of_nonneg_left _ hc
  have hN₁ : 0 ≤ (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k, (F U.val V.val)^2) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have hN₂ : 0 ≤ (𝔼 V : SlicePoint m l, 𝔼 U : SlicePoint n k,
      (hiddenExchangeSum (fun X => F X V.val) U.val)^2) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  refine (le_abs_self _).trans ?_
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hN₁,Real.sq_sqrt hN₂]
  have hA (V : SlicePoint m l) : (A V)^2 = 𝔼 U : SlicePoint n k, (F U.val V.val)^2 :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hB (V : SlicePoint m l) : (B V)^2 =
      𝔼 U : SlicePoint n k, (hiddenExchangeSum (fun X => F X V.val) U.val)^2 :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  simpa only [hA,hB] using expect_mul_sq_le_sq_mul_sq (univ : Finset (SlicePoint m l)) A B

end WindowRanks
