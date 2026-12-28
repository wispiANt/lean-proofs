module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import Joined.Tree.PrivateProductFramePairLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Sum the tested-rank comparisons on the conditional common-union
experiment. The same full orders are used at every test rank. -/
theorem private_frame_cutoff_agreement {m N k l : ℕ}
    (A : Row m) (B : Row N) (hA : A ∈ slice m k) (hB : B ∈ slice N l)
    (T : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℤ) (lo hi : ℤ)
    (hT : ∀ p, T p ∈ Icc lo hi) (e : ℤ → ℝ)
    (hbound : ∀ z ∈ Ioc lo hi, ∀ (ρ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N)),
      ρ • A = A → τ • B = B →
      (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
        |(if z ≤ T p then (1 : ℝ) else 0)-(if z ≤ T (p*(ρ,τ)) then 1 else 0)|) ≤ e z) :
    let S (U : Row m) := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • A = U)
    let R (V : Row N) := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • B = V)
    (𝔼 U ∈ slice m k, 𝔼 V ∈ slice N l, 𝔼 p ∈ S U ×ˢ R V, 𝔼 q ∈ S U ×ˢ R V,
      if T p ≠ T q then (1 : ℝ) else 0) ≤ ∑ z ∈ Ioc lo hi, e z := by
  intro S R
  let D := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • A = A)
  let E := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • B = B)
  have hn : (D ×ˢ E).Nonempty := nonempty_product.mpr
    ⟨⟨1,mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩,⟨1,mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩⟩
  rw [← private_two_part_frame_pair_disintegration A B hA hB
    (fun p q => if T p ≠ T q then (1 : ℝ) else 0)]
  let P (z : ℤ) (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) : ℝ := if z ≤ T p then 1 else 0
  have htest (p q : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :
      (if T p ≠ T q then (1 : ℝ) else 0) ≤ ∑ z ∈ Ioc lo hi, |P z p-P z q| := by
    by_cases he : T p = T q
    · simp only [he,ne_self_iff_false,ite_false]
      exact sum_nonneg fun z _ => abs_nonneg _
    · rw [ite_eq_left he]
      let z := max (T p) (T q)
      have ha := mem_Icc.mp (hT p)
      have hb := mem_Icc.mp (hT q)
      have hx : z ∈ Ioc lo hi := by
        refine mem_Ioc.mpr ⟨?_,max_le ha.2 hb.2⟩
        rcases lt_or_gt_of_ne he with h | h
        · exact (ha.1.trans_lt h).trans_le (le_max_right ..)
        · exact (hb.1.trans_lt h).trans_le (le_max_left ..)
      have hr : |P z p-P z q| = 1 := by
        rcases lt_or_gt_of_ne he with h | h
        · simp [P,z,max_eq_right h.le,not_le_of_gt h]
        · simp [P,z,max_eq_left h.le,not_le_of_gt h]
      rw [← hr]
      exact single_le_sum (f := fun z => |P z p-P z q|) (fun _ _ => abs_nonneg _) hx
  calc
    _ ≤ 𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), 𝔼 r ∈ D ×ˢ E,
        ∑ z ∈ Ioc lo hi, |P z p-P z (p*r)| :=
      expect_le_expect fun p _ => expect_le_expect fun r _ => htest p (p*r)
    _ = ∑ z ∈ Ioc lo hi, 𝔼 r ∈ D ×ˢ E, 𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
        |P z p-P z (p*r)| := by
      simp_rw [expect_sum_comm]
      exact sum_congr rfl fun z _ => expect_comm ..
    _ ≤ _ := by
      refine sum_le_sum fun z hz => ?_
      rw [← expect_const hn (e z)]
      refine expect_le_expect fun r hr => ?_
      obtain ⟨hr₁,hr₂⟩ := mem_product.mp hr
      exact hbound z hz r.1 r.2 (mem_filter.mp hr₁).2 (mem_filter.mp hr₂).2

end WindowTree
