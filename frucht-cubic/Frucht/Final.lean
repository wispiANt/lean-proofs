module

public import Frucht.Action
public import Frucht.Faithful
public import Frucht.Translate
public import Frucht.Transfer
public import Frucht.Ten

@[expose] public section

universe u
noncomputable section
open scoped Classical

namespace Frucht

variable {G : Type u} [Group G] [Finite G]

/-- F4: removing the recovered left translation leaves an automorphism fixing every ring. -/
theorem cayleyLeftTranslation_surjective (h : 3 ≤ Nat.card G) :
    Function.Surjective (cayleyLeftTranslation G) := by
  intro f
  let a := cayleyRingPerm h f 1
  let k := cayleyLeftTranslation G a⁻¹ * f
  have hk : k = 1 := by
    apply cayley_eq_one_of_fix_rings h k
    intro g
    let p : RingPort (genCount G) := (⟨0, by have := genCount_two_le G h; omega⟩, false)
    obtain ⟨q, hq⟩ := cayley_ringPerm_port h f g p
    obtain ⟨r, hr⟩ := cayley_ringPerm_port h k g p
    rw [show k (.port g p) = .port g q by
      change (cayleyLeftTranslation G a⁻¹ * f) (.port g p) = _
      rw [RelIso.mul_apply, hq, cayleyLeftTranslation_apply, cayleyRingPerm_eq_leftMul]
      change BuildVertex.port (a⁻¹ * (a * g)) q = .port g q
      simp] at hr
    exact (BuildVertex.port.inj hr).1.symm
  refine ⟨a, ?_⟩
  calc
    cayleyLeftTranslation G a = cayleyLeftTranslation G a * k := by rw [hk, mul_one]
    _ = f := by
      change cayleyLeftTranslation G a * (cayleyLeftTranslation G a⁻¹ * f) = f
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- F4 in the direction used by the final theorem. -/
def cayleyAutMulEquiv (h : 3 ≤ Nat.card G) : (cayleyBuild G ≃g cayleyBuild G) ≃* G :=
  (MulEquiv.ofBijective (cayleyLeftTranslation G)
    ⟨cayleyLeftTranslation_injective G h, cayleyLeftTranslation_surjective h⟩).symm

/-- F5: relabel the large-order construction without computing its vertex count. -/
theorem cayleyBuild_fin (h : 3 ≤ Nat.card G) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.Connected ∧ (∀ v, H.degree v = 3) ∧ Nonempty ((H ≃g H) ≃* G) := by
  let := Fintype.ofFinite G
  let e := Fintype.equivFin (BuildVertex G (genCount G))
  refine ⟨_, (cayleyBuild G).map e, (finTransfer_connected _ e).mpr (cayleyBuild_connected h),
    ?_, ⟨(finTransfer_autMulEquiv _ e).trans (cayleyAutMulEquiv h)⟩⟩
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  convert (finTransfer_degree _ e v).trans (cayleyBuild_cubic G h v) using 2

end Frucht
