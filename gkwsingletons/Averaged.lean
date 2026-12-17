module

public import Analysis
public import Residual

@[expose] public section

open scoped Classical
noncomputable section
namespace GKWReflection

variable {V : Type*} [Fintype V]

def availableMass (S D : Set V → Prop) (w : Set V → ℝ) (A : Set V) (i : V) : ℝ :=
  ∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset,
    if i ∈ matchingSet D R then wt w R else 0

def mixedMass (S D : Set V → Prop) (w : Set V → ℝ) (A : Set V) (i j : V) : ℝ :=
  ∑ R ∈ (parts (fun B => S B ∨ D B) A).toFinset,
    if i ∈ matchingSet D R ∧ {j} ∈ R then wt w R else 0

theorem averaged (S D : Set V → Prop) (w : Set V → ℝ)
    (h : ∀ B, S B → ¬ D B) (hw : ∀ B, S B → w B = 1)
    (t : ℝ) (ht : 0 < t) (N : V → Finset V)
    (hn : ∀ i, i ∉ N i)
    (hd : ∀ i B, i ∈ B → (D B ↔ B = {i} ∨ ∃ j ∈ N i, B = {i,j}))
    (hs : ∀ i, w {i} = t) (he : ∀ i, ∀ j ∈ N i, w {i,j} = 1)
    (hz : ∀ U, 0 < Z D w U)
    (A : Set V) (i : V) (hi : i ∈ A) :
    t * (availableMass S D w A i)^2 ≤
      Z (fun B => S B ∨ D B) w (A \ {i}) *
        ((t^2 + 1) * availableMass S D w A i + ∑ j ∈ N i, mixedMass S D w A i j) := by
  have hsi (j : V) : D {j} := (hd j {j} rfl).mpr (.inl rfl)
  let U (P : Set (Set V)) := A \ ⋃₀ P
  let W (P : Set (Set V)) := Z D w (U P)
  let a (P : Set (Set V)) : ℝ := if i ∈ A \ ⋃₀ P then 1 else 0
  let p (j : V) (P : Set (Set V)) := Deletion.p t (Z D w) j (U P)
  let b (P : Set (Set V)) := ∑ j ∈ N i, a P * p j P
  have pp (j : V) (P : Set (Set V)) (hj : j ∈ U P) : 0 < p j P := by
    unfold p Deletion.p
    rw [ite_eq_left hj]
    exact div_pos (mul_pos ht (hz _)) (hz _)
  have pn (j : V) (P : Set (Set V)) : 0 ≤ p j P := by
    by_cases hj : j ∈ U P
    · exact (pp j P hj).le
    · simp [p, Deletion.p, hj]
  have an (P : Set (Set V)) : 0 ≤ a P := by unfold a; split <;> simp
  refine Singleton.mixed_average (pack S A).toFinset W a (p i) b t _ _ _ ht
    (fun P _ => (hz _).le) (fun P _ => pn i P) (fun P _ => an P)
    (fun P _ => Finset.sum_nonneg fun j _ => mul_nonneg (an P) (pn j P)) ?_
    (residual_mass S D w h hw t hz hsi hs A i hi)
    (residual_avail S D w h hw A i) ?_
  · intro P _
    by_cases hm : i ∈ U P
    · have ha : a P = 1 := ite_eq_left hm
      have hr := Deletion.reciprocal ht hz hn (Z_matching D w t N hn hd hs he) (U P) i hm
      have hh := (div_le_iff₀ (pp i P hm)).mp hr
      rw [mul_comm _ (p i P)] at hh
      simpa only [b, ha, one_mul, mul_one] using hh
    · have ha : a P = 0 := ite_eq_right hm
      simp [b, ha]
  · unfold b
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun j _ => residual_mixed S D w h hw t hz hsi hs A i j).le

end GKWReflection
