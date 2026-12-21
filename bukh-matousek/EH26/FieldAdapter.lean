module

public import EH26.FieldCauchy
public import EH26.FieldDecide

@[expose] public section

/-! Adapter for an abstract univariate polynomial library. The last
external hypothesis is the whole-line sign theorem on Fin n. All steps
from the polynomial identities to a scalar decider are proved here. -/
namespace EH26.Sweep.Scalar.Field

variable {F P : Type} {o : Ops F} [Add P] [Mul P]

namespace Algebra
variable (r : Algebra o P)

def product : List P → P
  | [] => r.C (o.int 1)
  | p::l =>
    if r.sgn (r.lc p) = .zero then product l else p * product l

def family (c : Tests F) : List (P × Sign) := c.map fun t => (r.H t.1,t.2)

theorem H_product (c : Tests F) :
    r.H (Line.product r.toGround c) = r.product ((r.family c).map Prod.fst) := by
  induction c with
  | nil => exact r.H_scalar _
  | cons t c ih =>
    rcases t with ⟨p,s⟩
    change _ = r.product (r.H p :: (r.family c).map Prod.fst)
    rw [Line.product,product,r.lead_eq,List.reverse_reverse]
    change r.H (if r.sgn (r.lc (r.H p)) = .zero then _ else _) = _
    split <;> simp only [r.H_mul,ih]

def Fits (l : List (P × Sign)) (s : P → Sign) := ∀ t ∈ l, s t.1 = t.2

omit [Add P] [Mul P] in
theorem fits_iff (l : List (P × Sign)) (s : P → Sign) :
    Fits l s ↔ ∀ i : Fin l.length, s (l.get i).1 = (l.get i).2 := by
  constructor
  · exact fun h i => h _ (List.get_mem ..)
  · intro h t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact h i

theorem fits_value (c : Tests F) (x : F) :
    Fits (r.family c) (fun p => r.sgn (r.value x p)) ↔ Meets r.toGround x c := by
  simp only [Fits,family,Meets,List.forall_mem_map,r.eval_H]

theorem fits_end (c : Tests F) (left : Bool) :
    Fits (r.family c) (r.infinity left) ↔ Line.AtEnd r.toGround left c := by
  simp only [Fits,family,Line.AtEnd,List.forall_mem_map,r.lead_eq,List.reverse_reverse]

end Algebra

variable [Neg P]

/-- Polynomial form of the remaining library facts. Compare
TauCeti.SignDetermination.exists_sign_eval_eq_iff. -/
structure Library {F : Type} (o : Ops F) (P : Type) [Add P] [Mul P] [Neg P]
    extends Sturm o P where
  divide : ∀ a b, a ≠ o.int 0 → ∃ x, o.mul x a = b
  sample : ∀ (n : Nat) (Q : Fin n → P) (s : Fin n → Sign),
    (∃ x, ∀ i, sgn (value x (Q i)) = s i) ↔
      (∃ x ∈ roots (toAlgebra.product (List.ofFn Q) * D (toAlgebra.product (List.ofFn Q))),
         ∀ i, sgn (value x (Q i)) = s i) ∨
      (∀ i, toAlgebra.infinity false (Q i) = s i) ∨
      (∀ i, toAlgebra.infinity true (Q i) = s i)

namespace Library
variable (r : Library o P)

theorem sample_list (l : List (P × Sign)) :
    (∃ x, Algebra.Fits l (fun p => r.sgn (r.value x p))) ↔
      Algebra.Fits l (r.infinity false) ∨ Algebra.Fits l (r.infinity true) ∨
      ∃ x ∈ r.roots (r.product (l.map Prod.fst) * r.D (r.product (l.map Prod.fst))),
        Algebra.Fits l (fun p => r.sgn (r.value x p)) := by
  have hh := r.sample l.length (Prod.fst ∘ l.get) (Prod.snd ∘ l.get)
  have hl : List.ofFn (Prod.fst ∘ l.get) = l.map Prod.fst := by
    apply List.ext_getElem <;> simp
  rw [hl] at hh
  simp only [Algebra.fits_iff]
  exact hh.trans (or_left_comm.trans (or_congr Iff.rfl or_comm))

theorem line (c : Tests F) :
    (∃ x, Meets r.toGround x c) ↔
      Line.AtEnd r.toGround false c ∨ Line.AtEnd r.toGround true c ∨
      ∃ x ∈ r.roots (r.H (Line.sample o (Line.product r.toGround c))), Meets r.toGround x c := by
  rw [Line.sample,r.H_mul,r.H_deriv,r.H_product]
  simpa only [r.fits_value,r.fits_end] using r.sample_list (r.family c)

def laws : Line.Laws o where
  toMoments := r.moments
  divide := r.divide
  line := r.line

include r in
theorem correct (p : Sentence) : check p = true ↔ p.holds o (empty o) :=
  check_iff r.laws p

end Library

/-- Only a proof of existence is needed. A noncomputable library of
polynomial operations will not enter the generated decision code. -/
def ofLibrary (P : Type) [Add P] [Mul P] [Neg P] (h : Nonempty (Library o P)) : Decider o where
  check := check
  correct p := h.elim fun r => r.correct p

end EH26.Sweep.Scalar.Field
