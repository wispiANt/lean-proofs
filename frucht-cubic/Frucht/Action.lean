module

public import Frucht.Build

@[expose] public section

namespace Frucht

universe u

variable {G : Type u} [Group G] {k : ℕ}

/-- Change the group index of a vertex, leaving its tag and local coordinates alone. -/
def leftTranslate (a : G) : BuildVertex G k → BuildVertex G k
  | .port g p => .port (a * g) p
  | .spine g p => .spine (a * g) p
  | .mark g p v => .mark (a * g) p v

/-- F2: Left translation is a graph automorphism, with inverse translation by `a⁻¹`. -/
def buildLeftTranslation (s : Fin k → G) (a : G) : buildGraph s ≃g buildGraph s where
  toEquiv :=
    { toFun := leftTranslate a
      invFun := leftTranslate a⁻¹
      left_inv := by intro v; cases v <;> simp [leftTranslate, ← mul_assoc]
      right_inv := by intro v; cases v <;> simp [leftTranslate, ← mul_assoc] }
  map_rel_iff' := by
    intro v w
    change buildAdj s (leftTranslate a v) (leftTranslate a w) ↔ buildAdj s v w
    cases v <;> cases w <;> simp [leftTranslate, buildAdj, mul_assoc]

@[simp] theorem buildLeftTranslation_apply (s : Fin k → G) (a : G) (v : BuildVertex G k) :
    buildLeftTranslation s a v = leftTranslate a v := rfl

@[simp] theorem buildLeftTranslation_symm_apply (s : Fin k → G) (a : G)
    (v : BuildVertex G k) : (buildLeftTranslation s a).symm v = leftTranslate a⁻¹ v := rfl

variable (G) [Finite G]

/-- F3: Left translation as a homomorphism into the Cayley-built graph's automorphisms. -/
noncomputable def cayleyLeftTranslation : G →* (cayleyBuild G ≃g cayleyBuild G) where
  toFun := buildLeftTranslation (fun i => (genEquiv G i).val)
  map_one' := by
    apply RelIso.ext
    intro v
    change leftTranslate (1 : G) v = v
    cases v <;> simp [leftTranslate]
  map_mul' a b := by
    apply RelIso.ext
    intro v
    let s : Fin (genCount G) → G := fun i => (genEquiv G i).val
    change buildLeftTranslation s (a * b) v = (buildLeftTranslation s a * buildLeftTranslation s b) v
    rw [RelIso.mul_apply]
    change leftTranslate (a * b) v = leftTranslate a (leftTranslate b v)
    cases v <;> simp [leftTranslate, mul_assoc]

@[simp] theorem cayleyLeftTranslation_apply (a : G) (v : BuildVertex G (genCount G)) :
    cayleyLeftTranslation G a v = leftTranslate a v := rfl

/-- F3: Evaluation at the first outgoing port of the identity recovers the multiplier. -/
theorem cayleyLeftTranslation_injective (h : 3 ≤ Nat.card G) :
    Function.Injective (cayleyLeftTranslation G) := by
  let p : RingPort (genCount G) := (⟨0, by have := genCount_two_le G h; omega⟩, false)
  intro a b hab
  have hp := congrArg (fun e : cayleyBuild G ≃g cayleyBuild G => e (.port 1 p)) hab
  change BuildVertex.port (a * 1) p = BuildVertex.port (b * 1) p at hp
  simpa using (BuildVertex.port.inj hp).1

#print axioms buildLeftTranslation
#print axioms buildLeftTranslation_symm_apply
#print axioms cayleyLeftTranslation
#print axioms cayleyLeftTranslation_injective

end Frucht
