module

public import Joined.Tree.PrivateFrameAgreement
public import Joined.Tree.PrivateFrameThresholdVariance

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 750000 in
/-- Sum the common-union cutoff disagreement over all tested
offsets. At each offset the only probability term is the
conditional Bernoulli variance of its frozen trial. -/
theorem private_pair_gain_agreement {m N k l : ℕ}
    (A : Row m) (B : Row N) (hA : A ∈ slice m k) (hB : B ∈ slice N l)
    (T : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℤ) (lo hi : ℤ)
    (hT : ∀ p, T p ∈ Icc lo hi)
    (C : ℤ → Row m) (D : ℤ → Row N)
    (hC : ∀ z ∈ Ioc lo hi, A ⊆ C z ∨ C z ⊆ A)
    (hD : ∀ z ∈ Ioc lo hi, B ⊆ D z ∨ D z ⊆ B)
    (F : ℤ → Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ)
    (hF : ∀ z ∈ Ioc lo hi, ∀ p, F z p = 0 ∨ F z p = 1)
    (H : ℤ → Row m → Row N → ℝ)
    (hH : ∀ z ∈ Ioc lo hi, ∀ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      H z (p.1 • C z) (p.2 • D z) ∈ Set.Icc 0 1)
    (hmean : ∀ z ∈ Ioc lo hi,
      (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), F z p*(1-2*H z (p.1 • C z) (p.2 • D z))) =
      𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
        H z (p.1 • C z) (p.2 • D z)*(1-2*H z (p.1 • C z) (p.2 • D z)))
    (ε E : ℤ → ℝ)
    (hε : ∀ z ∈ Ioc lo hi,
      (𝔼 p, |(if z ≤ T p then (1 : ℝ) else 0)-F z p|) ≤ ε z)
    (hE : ∀ z ∈ Ioc lo hi, ∀ (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin N)),
      ∀ (θ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N)),
        (∀ x, (x ∈ ρ • C z ↔ x ∈ C z) → θ x = x) →
        (∀ x, (x ∈ σ • D z ↔ x ∈ D z) → τ x = x) →
        ((ρ • C z) \ C z).card+(C z \ (ρ • C z)).card ≤
          2*(((C z).card-A.card)+(A.card-(C z).card)) →
        ((σ • D z) \ D z).card+(D z \ (σ • D z)).card ≤
          2*(((D z).card-B.card)+(B.card-(D z).card)) →
        (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), |F z p-F z (p*(θ,τ))|) ≤ E z) :
    let S (U : Row m) := (univ : Finset (Equiv.Perm (Fin m))).filter (fun ρ => ρ • A = U)
    let R (V : Row N) := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • B = V)
    (𝔼 U ∈ slice m k, 𝔼 V ∈ slice N l, 𝔼 p ∈ S U ×ˢ R V, 𝔼 q ∈ S U ×ˢ R V,
      if T p ≠ T q then (1 : ℝ) else 0) ≤
      (∑ z ∈ Ioc lo hi, (2*ε z+E z))+
        4*∑ z ∈ Ioc lo hi, (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
          H z (p.1 • C z) (p.2 • D z)*(1-H z (p.1 • C z) (p.2 • D z))) := by
  intro S R
  let v (z : ℤ) := 𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
    H z (p.1 • C z) (p.2 • D z)*(1-H z (p.1 • C z) (p.2 • D z))
  let e (z : ℤ) := 2*ε z+E z+4*v z
  have he (z : ℤ) (hz : z ∈ Ioc lo hi) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin N))
      (hρ : ρ • A = A) (hσ : σ • B = B) :
      (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
        |(if z ≤ T p then (1 : ℝ) else 0)-(if z ≤ T (p*(ρ,σ)) then 1 else 0)|) ≤ e z :=
    nested_union_threshold_disagreement A (C z) B (D z) (hC z hz) (hD z hz)
      (fun p => if z ≤ T p then (1 : ℝ) else 0) (F z) (hF z hz) (H z) (hH z hz) (hmean z hz)
      (ε z) (E z) (hε z hz) (hE z hz) ρ σ hρ hσ
  refine (private_frame_cutoff_agreement A B hA hB T lo hi hT e he).trans_eq ?_
  change (∑ z ∈ Ioc lo hi, (2*ε z+E z+4*v z)) = (∑ z ∈ Ioc lo hi, (2*ε z+E z))+4*∑ z ∈ Ioc lo hi, v z
  rw [sum_add_distrib,← mul_sum (a := (4 : ℝ))]

end WindowTree
