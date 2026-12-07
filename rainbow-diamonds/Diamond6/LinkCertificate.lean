module

public import Diamond6.LinkWitness
public import Diamond6.LinkArithmetic

@[expose] public section

namespace Diamond6

/-- The assertion checked at each labelled link. -/
def maskCertificate (m : ℕ) : Prop :=
  eligible (maskLink m) → fastTest (maskLink m) →
    ReLabels (maskLink m) (relabelWitness m).1 (relabelWitness m).2

instance (m : ℕ) : Decidable (maskCertificate m) := by
  unfold maskCertificate
  infer_instance

end Diamond6
