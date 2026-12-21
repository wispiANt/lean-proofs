module

public import TreeSwitchZero.SubstitutionStep
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section


/-!
# Relations of an arrangement

The denominator-free critical equations of Wu–Yang Lemma 3.3 say
∑ yᵢ aᵢ = t q for λᵢ = yᵢ aᵢ. The deleted and contracted relations
used in the two induction calls are lifted here explicitly.
-/

namespace TreeSwitchZero.Substitution

open MvPolynomial Finset
variable {ι K P : Type} [Field K] [CommRing P] [Algebra K P]

/-- Unused labels are unrestricted. This lets every induction call use
the original type of parameters. -/
def relations (K : Type) [Field K] [Algebra K P] (s : Finset ι) (a : ι → P) (q : P) :
    Submodule K (ι → K) where
  carrier := {y | ∃ t : K, ∑ i ∈ s, y i • a i = t • q}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u+v, by simp [add_smul, sum_add_distrib, hu, hv]⟩
  smul_mem' := by
    rintro c x ⟨t, ht⟩
    exact ⟨c*t, by simp [mul_smul, ← Finset.smul_sum, ht]⟩

variable [DecidableEq ι] {s : Finset ι} {h : ι} {a : ι → P} {q : P}
  {G : MvPolynomial ι P}

lemma delete_relations (hh : h ∈ s) (hv : Vanishes a (relations K s a q) G) :
    Vanishes a (relations K (s.erase h) a q) (zeroAt h G) := by
  apply deletion hv
  rintro y ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [← add_sum_erase _ _ hh, ← ht]
  simp only [ite_true, zero_smul, zero_add]
  exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]

/-- To lift a contracted relation, correct only the coefficient of the
erased label. The map r subtracts a multiple of aₕ from each linear form. -/
lemma lift_relation (hh : h ∈ s) (r : P →ₐ[K] P) (c : ι → K) (b : K)
    (ra : ∀ i ∈ s.erase h, r (a i) = a i - c i • a h)
    (rq : r q = q - b • a h)
    (y : ι → K) (hy : y ∈ relations K (s.erase h) (r ∘ a) (r q)) :
    ∃ z ∈ relations K s a q, ∀ i, i ≠ h → z i = y i := by
  obtain ⟨t, ht⟩ := hy
  let u := ∑ i ∈ s.erase h, y i * c i
  have eq : (∑ i ∈ s.erase h, y i • a i) - u • a h = t • q - (t*b) • a h := by
    rw [mul_smul, ← smul_sub, ← rq, ← ht]
    unfold u
    rw [sum_smul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Function.comp_apply, ra i hi, smul_sub, mul_smul]
  refine ⟨fun i => if i = h then t*b-u else y i, ⟨t, ?_⟩, ?_⟩
  · rw [← add_sum_erase _ _ hh]; simp only [ite_true, sub_smul]
    have he : (∑ i ∈ s.erase h, (if i = h then t*b-u else y i) • a i) =
        ∑ i ∈ s.erase h, y i • a i :=
      sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]
    rw [he, sub_add_eq_add_sub, add_sub_assoc, eq, add_sub_cancel]
  · exact fun i hi => ite_eq_right hi

theorem contract_relations (hh : h ∈ s) (hv : Vanishes a (relations K s a q) G)
    (r : P →ₐ[K] P) (hr : r (a h) = 0) (c : ι → K) (b : K)
    (ra : ∀ i ∈ s.erase h, r (a i) = a i - c i • a h)
    (rq : r q = q - b • a h) :
    Vanishes (r ∘ a) (relations K (s.erase h) (r ∘ a) (r q))
      (MvPolynomial.map r.toRingHom (zeroAt h G)) :=
  contraction hv r hr (lift_relation hh r c b ra rq)

/-- A spanning solution for the remaining labels together with q
exhibits a freely cancellable parameter. -/
theorem free_coordinate (hh : h ∈ s) (y : ι → K) (t : K)
    (hy : a h = t • q - ∑ i ∈ s.erase h, y i • a i) :
    ∃ z ∈ relations K s a q, z h ≠ 0 := by
  refine ⟨fun i => if i = h then 1 else y i, ⟨t, ?_⟩, by simp⟩
  rw [← add_sum_erase _ _ hh]; simp only [ite_true, one_smul]
  have he : (∑ i ∈ s.erase h, (if i = h then 1 else y i) • a i) =
      ∑ i ∈ s.erase h, y i • a i :=
    sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]
  rw [he, hy, sub_add_cancel]


end TreeSwitchZero.Substitution
