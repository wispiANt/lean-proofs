module

public import Joined.Tree.PrivateCutoffShifted
public import Joined.Tree.RepartitionRealizedCutoff

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem uniform_two_private_seeds {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (x y : ι) (hxy : x ≠ y) (F : Ω → Ω → ℝ) :
    (𝔼 s : ι → Ω, F (s x) (s y)) = 𝔼 a : Ω, 𝔼 b : Ω, F a b := by
  let e : Bool ↪ ι := ⟨(fun b => if b then y else x),fun a b h => by
    cases a <;> cases b <;> simp_all [Ne.symm hxy]⟩
  calc
    _ = 𝔼 s : Bool → Ω, F (s false) (s true) :=
      repartition_uniform_seed_restriction e (fun s => F (s false) (s true))
    _ = 𝔼 p : Ω × Ω, F p.1 p.2 :=
      Fintype.expect_equiv (Equiv.boolArrowEquivProd Ω) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ,expect_product]

/-- Two distinct stage/row addresses have independent conditional
cutoffs. Their joint negative tail is the product of the two
positional rejection functions. -/
theorem binary_repartition_endpoint_rejection {m N n d : ℕ} (A : CompletedOrderData m N n)
    (B : BinaryRepartitionState m N A.K A.g d)
    (s : Fin d → (Fin d → Bool) → RepartitionHalfSeed A.K × RepartitionHalfSeed A.g)
    (p : OrderPair m N) (a b : Fin (d+1)) (x y : Fin d → Bool) (hxy : (a,x) ≠ (b,y))
    (j k : ℕ) (hI : 2*A.K ≤ m) (hO : 2*A.g ≤ N) :
    let C := binaryRepartitionRun B s a.val
    let D := binaryRepartitionRun B s b.val
    (𝔼 z : (Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g),
      if binaryRepartitionCutoff A B s a.val (by omega) p z x < -(j : ℤ) ∧
        binaryRepartitionCutoff A B s b.val (by omega) p z y < -(k : ℤ) then (1 : ℝ) else 0) =
      actualPrivateRejection A j (p.1 • C.inside x) (p.2 • C.outside x)*
      actualPrivateRejection A k (p.1 • D.inside y) (p.2 • D.outside y) := by
  classical
  intro C D
  haveI : Nonempty (RepartitionPrivateSeed m N A.K A.g) :=
    let ⟨r,hr⟩ := private_trial_fixers_nonempty m N A.K A.g false
    ⟨⟨r,hr⟩⟩
  let X (z : RepartitionPrivateSeed m N A.K A.g) :=
    if repartitionReadCutoff A C p x z < -(j : ℤ) then (1 : ℝ) else 0
  let Y (z : RepartitionPrivateSeed m N A.K A.g) :=
    if repartitionReadCutoff A D p y z < -(k : ℤ) then (1 : ℝ) else 0
  have h₁ (z : Fin (d+1) × (Fin d → Bool) → RepartitionPrivateSeed m N A.K A.g) :
      (if binaryRepartitionCutoff A B s a.val (by omega) p z x < -(j : ℤ) ∧
        binaryRepartitionCutoff A B s b.val (by omega) p z y < -(k : ℤ) then (1 : ℝ) else 0) =
      X (z (a,x))*Y (z (b,y)) := by
    change (if repartitionReadCutoff A C p x (z (a,x)) < -(j : ℤ) ∧
      repartitionReadCutoff A D p y (z (b,y)) < -(k : ℤ) then (1 : ℝ) else 0) = _
    dsimp only [X,Y]
    by_cases hX : repartitionReadCutoff A C p x (z (a,x)) < -(j : ℤ) <;>
      by_cases hY : repartitionReadCutoff A D p y (z (b,y)) < -(k : ℤ) <;> simp [hX,hY]
  rw [expect_congr rfl (fun z _ => h₁ z),uniform_two_private_seeds (a,x) (b,y) hxy (fun a b => X a*Y b)]
  simp only [← mul_expect,← expect_mul]
  have hx := repartition_read_cutoff_law A C p x hI hO (fun t => if t < -(j : ℤ) then 1 else 0)
  have hy := repartition_read_cutoff_law A D p y hI hO (fun t => if t < -(k : ℤ) then 1 else 0)
  exact congrArg₂ (· * ·) hx hy

end WindowTree
