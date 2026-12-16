module

public import Mathlib
public import FK

@[expose] public section

open Finset

/-- Frankl–Kupavskii, Conjecture 2, equation (10), specialized to s = 2. -/
theorem frankl_kupavskii_two (n k : ℕ) (F : Finset (Finset (Fin n)))
    (hu : ∀ X ∈ F, X.card = k)
    (ht : ¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F,
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z)
    (hp : ∃ X ∈ F, ∃ Y ∈ F, Disjoint X Y)
    (he : ∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ F, Disjoint X T) :
    F.card ≤ max (n.choose k - (n-2).choose k + 1 - (n-2-k).choose (k-1))
      ((Icc 2 k).sup fun i => (
        ((univ : Finset (Fin n)).powersetCard k).filter fun X =>
          i ≤ (X ∩ (univ.filter fun x : Fin n => x.val < 3*i-1)).card).card) := by
  have h : FK.Admissible k F := ⟨hu,ht,hp,he⟩
  exact (FK.upper h).trans (FK.sharpSize_le_bound h.parameters.1 h.parameters.2)

/-- The exact maximum and its attainment on every feasible ground set. -/
theorem frankl_kupavskii_two_sharp (n k : ℕ) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ X ∈ F, X.card = k) ∧
      (¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F,
        Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) ∧
      (∃ X ∈ F, ∃ Y ∈ F, Disjoint X Y) ∧
      (∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ F, Disjoint X T) ∧ F.card = b}
      (if n < 3*k then n.choose k
       else if n = 3*k then (3*k-1).choose k
       else if n < (if k = 2 then 8 else if k = 3 then 12 else if k = 4 then 15
                    else if k = 5 then 17 else 3*k+1)
         then n.choose k - ((n-5).choose k + 5*(n-5).choose (k-1))
       else n.choose k - (n-2).choose k + 1 - (n-2-k).choose (k-1)) := by
  obtain ⟨⟨F,h,hc⟩,hmax⟩ := FK.sharp hk hn
  refine ⟨⟨F,h.uniform,h.noThree,h.two,h.escape,hc⟩,?_⟩
  rintro b ⟨G,hu,ht,hp,he,rfl⟩
  exact hmax ⟨G,⟨hu,ht,hp,he⟩,rfl⟩
