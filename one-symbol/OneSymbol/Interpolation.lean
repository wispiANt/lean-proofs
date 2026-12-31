module
public import OneSymbol.Moments

@[expose] public noncomputable section
namespace OneSymbol
open Finset
variable {n k l : ℕ} {K : Type} [Field K] {F : Finset (Fin n → Fin k)}

abbrev Letters (k l : ℕ) := Fin k ≃ Option (Option (Fin l))

def mark (e : Letters k l) (j : Fin l) (a : Fin k) : K :=
  if e a = some (some j) then 1 else 0

def marked (e : Letters k l) (v : Tests n k K) (A : Finset (Fin n))
    (u : Fin n → Fin l) : Tests n k K :=
  fun i => if i ∈ A then mark e (u i) else v i

def Anchored (e : Letters k l) (v : Tests n k K) : Prop :=
  ∀ i, v i (e.symm none) = 0 ∧ v i (e.symm (some none)) = 1

theorem interpolate (e : Letters k l) {v : Tests n k K} (h : Anchored e v)
    (i : Fin n) (f : Fin k → K) :
    ∃ a b : K, ∃ c : Fin l → K, ∀ x, f x = a + b * v i x + ∑ j, c j * mark e j x := by
  let a := f (e.symm none)
  let b := f (e.symm (some none)) - a
  let c := fun j => f (e.symm (some (some j))) - (a + b * v i (e.symm (some (some j))))
  refine ⟨a,b,c,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := e.symm.surjective x
  rcases z with _ | (_ | j)
  · simp [mark, a, (h i).1]
  · simp [mark, b, (h i).2]
  · rw [sum_eq_single_of_mem j (mem_univ _) (by
      intro t _ ht
      simp [mark, Ne.symm ht])]
    simp [c, mark]

theorem reweight_span (e : Letters k l) {v : Tests n k K} (h : Anchored e v)
    (i : Fin n) (f : Fin k → K) (w : F → K) (V : Finset (Fin n)) (z : Tests n k K)
    (hs : moment w V z = 0)
    (hg : moment (reweight w i (v i)) V z = 0)
    (hm : ∀ j, moment (reweight w i (mark e j)) V z = 0) :
    moment (reweight w i f) V z = 0 := by
  obtain ⟨a,b,c,he⟩ := interpolate e h i f
  calc
    _ = a * moment w V z + b * moment (reweight w i (v i)) V z +
        ∑ j, c j * moment (reweight w i (mark e j)) V z := by
      unfold moment reweight
      simp_rw [mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin l))), ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [he, add_mul, mul_add, sum_mul, mul_sum]
      have hr : (∑ j, (∏ t ∈ V, z t (x.val t)) * (c j * mark e j (x.val i) * w x)) =
          ∑ j, c j * ((∏ t ∈ V, z t (x.val t)) * (mark e j (x.val i) * w x)) :=
        sum_congr rfl fun _ _ => by ring
      rw [hr]
      ring
    _ = 0 := by simp [hs,hg,hm]

/-- If the labelled tests vanish on all subsets of V, so do arbitrary
product tests on V. The constant letter functional removes one site. -/
theorem complete_tests (e : Letters k l) {v : Tests n k K} (h : Anchored e v)
    [NeZero l] (V : Finset (Fin n)) (w : F → K)
    (hw : ∀ U ⊆ V, ∀ A ⊆ U, ∀ u, moment w U (marked e v A u) = 0)
    (z : Tests n k K) : moment w V z = 0 := by
  induction V using Finset.induction_on generalizing w with
  | empty => simpa [moment] using hw ∅ Subset.rfl ∅ Subset.rfl (fun _ => 0)
  | @insert i V hi ih =>
    rw [moment_insert w V z hi]
    apply ih
    intro U hu A ha u
    have hn : i ∉ U := fun he => hi (hu he)
    have hna : i ∉ A := fun he => hn (ha he)
    apply reweight_span e h
    · exact hw U (hu.trans (subset_insert _ _)) A ha u
    · have he := hw (insert i U) (insert_subset_insert i hu) A
        (ha.trans (subset_insert _ _)) u
      rw [moment_insert _ _ _ hn, show marked e v A u i = v i by simp [marked,hna]] at he
      exact he
    intro j
    have he := hw (insert i U) (insert_subset_insert i hu) (insert i A)
      (insert_subset_insert i ha) (Function.update u i j)
    rw [moment_insert _ _ _ hn, show marked e v (insert i A) (Function.update u i j) i =
        mark e j by simp [marked]] at he
    refine Eq.trans (moment_ext _ _ ?_) he
    intro t ht
    have hti : t ≠ i := by rintro rfl; contradiction
    simp [marked,hti]

end OneSymbol
