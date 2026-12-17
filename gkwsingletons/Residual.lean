module

public import Matching
public import Deletion

@[expose] public section

open scoped Classical
noncomputable section
namespace GKWReflection

variable {V : Type*} [Fintype V]

def matchingSet (D : Set V → Prop) (R : Set (Set V)) : Set V :=
  {i | ∃ B ∈ R, D B ∧ i ∈ B}

variable (S D : Set V → Prop) (w : Set V → ℝ)
    (h : ∀ B, S B → ¬ D B) (hw : ∀ B, S B → w B = 1)

omit [Fintype V] in
include h in
theorem matchingSet_union {P Q : Set (Set V)} {A : Set V}
    (hp : P ∈ pack S A) (hq : Q ∈ parts D (A \ ⋃₀ P)) :
    matchingSet D (P ∪ Q) = A \ ⋃₀ P := by
  rw [← hq.2.2]
  ext i
  constructor
  · rintro ⟨B,hB,hD,hi⟩
    exact ⟨B,hB.resolve_left (fun hb => h B (hp.1 B hb) hD),hi⟩
  · rintro ⟨B,hB,hi⟩
    exact ⟨B,.inr hB,hq.1 B hB,hi⟩

include hw in
theorem square_wt {P : Set (Set V)} {A : Set V} (hp : P ∈ pack S A) : wt w P = 1 :=
  Finset.prod_eq_one fun B hb => hw B (hp.1 B (Set.mem_toFinset.mp hb))

include h hw in
theorem residual_sum (A : Set V) (f : Set V → ℝ) :
    (∑ P ∈ (pack S A).toFinset, Z D w (A \ ⋃₀ P) * f (A \ ⋃₀ P)) =
      ∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset, wt w R * f (matchingSet D R) := by
  rw [sum_split S D w A h (fun R => f (matchingSet D R))]
  refine Finset.sum_congr rfl fun P hp => ?_
  rw [Z, Finset.sum_mul]
  replace hp := Set.mem_toFinset.mp hp
  refine Finset.sum_congr rfl fun Q hq => ?_
  rw [square_wt S w hw hp, one_mul, matchingSet_union S D h hp (Set.mem_toFinset.mp hq)]

variable (t : ℝ) (hz : ∀ U, 0 < Z D w U)
    (hs : ∀ j, D {j}) (ht : ∀ j, w {j} = t)

include hz hs ht in
theorem monomer_mass (U : Set V) (j : V) :
    Z D w U * Deletion.p t (Z D w) j U =
      ∑ Q ∈ (parts D U).toFinset, if {j} ∈ Q then wt w Q else 0 := by
  by_cases hj : j ∈ U
  · rw [← Z_block D w U {j} (hs j) (Set.singleton_nonempty j)
        (Set.singleton_subset_iff.mpr hj), ht, Deletion.p, ite_eq_left hj]
    field_simp [(hz U).ne']
  · rw [Deletion.p, ite_eq_right hj, mul_zero]
    symm
    refine Finset.sum_eq_zero fun Q hq => ite_eq_right fun hQ => hj ?_
    rw [← (Set.mem_toFinset.mp hq).2.2]
    exact ⟨{j},hQ,rfl⟩

include h hw hz hs ht in
theorem residual_monomer_sum (A : Set V) (f : Set V → ℝ) (j : V) :
    (∑ P ∈ (pack S A).toFinset, Z D w (A \ ⋃₀ P) *
      (f (A \ ⋃₀ P) * Deletion.p t (Z D w) j (A \ ⋃₀ P))) =
      ∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset,
        wt w R * (if {j} ∈ R then f (matchingSet D R) else 0) := by
  rw [sum_split S D w A h (fun R => if {j} ∈ R then f (matchingSet D R) else 0)]
  refine Finset.sum_congr rfl fun P hp => ?_
  replace hp := Set.mem_toFinset.mp hp
  have hnj : {j} ∉ P := fun hb => h {j} (hp.1 _ hb) (hs j)
  rw [mul_comm (f _), ← mul_assoc, monomer_mass D w t hz hs ht, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Q hq => ?_
  rw [square_wt S w hw hp, one_mul, matchingSet_union S D h hp (Set.mem_toFinset.mp hq)]
  by_cases hj : {j} ∈ Q <;> simp [hnj, hj]

include h hw in
theorem residual_avail (A : Set V) (i : V) :
    (∑ P ∈ (pack S A).toFinset, Z D w (A \ ⋃₀ P) * (if i ∈ A \ ⋃₀ P then 1 else 0)) =
      ∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset,
        if i ∈ matchingSet D R then wt w R else 0 := by
  simpa [mul_ite] using residual_sum S D w h hw A (fun U => if i ∈ U then 1 else 0)

include h hw hz hs ht in
theorem residual_mixed (A : Set V) (i j : V) :
    (∑ P ∈ (pack S A).toFinset, Z D w (A \ ⋃₀ P) *
      ((if i ∈ A \ ⋃₀ P then 1 else 0) * Deletion.p t (Z D w) j (A \ ⋃₀ P))) =
      ∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset,
        if i ∈ matchingSet D R ∧ {j} ∈ R then wt w R else 0 := by
  have H := residual_monomer_sum S D w h hw t hz hs ht A (fun U => if i ∈ U then 1 else 0) j
  suffices hh : (∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset, wt w R *
      (if {j} ∈ R then (if i ∈ matchingSet D R then 1 else 0) else 0)) =
      ∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset,
        if i ∈ matchingSet D R ∧ {j} ∈ R then wt w R else 0 by
    refine Eq.trans ?_ (H.trans hh)
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases hi : i ∈ A \ ⋃₀ P <;> simp only [hi, ite_true, ite_false]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hj : {j} ∈ R <;> simp [hj, mul_ite]

include h hw hz hs ht in
theorem residual_mass (A : Set V) (j : V) (hj : j ∈ A) :
    (∑ P ∈ (pack S A).toFinset, Z D w (A \ ⋃₀ P) *
      Deletion.p t (Z D w) j (A \ ⋃₀ P)) =
      t * Z (fun B => S B ∨ D B) w (A \ {j}) := by
  have hB := Z_block (fun B => S B ∨ D B) w A {j} (.inr (hs j))
    (Set.singleton_nonempty j) (Set.singleton_subset_iff.mpr hj)
  rw [ht] at hB
  rw [hB]
  simpa [mul_ite] using residual_monomer_sum S D w h hw t hz hs ht A (fun _ => 1) j

end GKWReflection
