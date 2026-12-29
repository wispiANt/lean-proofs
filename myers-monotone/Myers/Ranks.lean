module

public import Myers.Supporting

@[expose] public section

open Finset
namespace Myers
variable {n : ℕ} (π : Equiv.Perm (Fin n))

abbrev a (v : Fin n) := deg (Red π) univ v
abbrev b (v : Fin n) := deg (Blue π) univ v
abbrev c (v : Fin n) := deg (fl (Red π)) univ v
abbrev d (v : Fin n) := deg (fl (Blue π)) univ v

private theorem count_split (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (t : Finset (Fin n)) (h : ∀ x, x ∈ t ↔ p x ∨ q x)
    (hd : ∀ x, p x → q x → False) :
    #{x | p x} + #{x | q x} = #t := by
  rw [← card_union_of_disjoint (disjoint_filter.mpr (fun x _ => hd x))]
  congr 1
  ext x
  simp [h]

theorem ranks (v : Fin n) :
    a π v + b π v = v.val ∧ c π v + d π v = n-1-v.val ∧
    a π v + d π v = (π v).val ∧ b π v + c π v = n-1-(π v).val := by
  have h1 : #(Iio v) = v.val := by simp
  have h2 : #(Ioi v) = n-1-v.val := by rw [Fin.card_Ioi]
  have h3 : #((Iio (π v)).map π.symm.toEmbedding) = (π v).val := by simp
  have h4 : #((Ioi (π v)).map π.symm.toEmbedding) = n-1-(π v).val := by
    rw [card_map, Fin.card_Ioi]
  unfold a b c d deg
  rw [← h1, ← h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply count_split
    · intro x
      simp only [mem_Iio, Red, Blue]
      have := π.injective
      grind
    · unfold Red Blue; grind
  · rw [h1, ← h2]
    apply count_split
    · intro x
      simp only [mem_Ioi, fl, Red, Blue]
      have := π.injective
      grind
    · unfold fl Red Blue; grind
  · apply count_split
    · intro x
      simp [fl, Red, Blue]
      grind
    · unfold fl Red Blue; grind
  · rw [h3, ← h4]
    apply count_split
    · intro x
      simp [fl, Red, Blue]
      grind
    · unfold fl Red Blue; grind

theorem triples :
    monoCount π 3 = ∑ v, (a π v * c π v + b π v * d π v) := by
  rw [← mono_eq π 2 (by decide), mono, sum_add_distrib,
    ← tot_split (Red π) 1 1, ← tot_split (Blue π) 1 1]
  simp only [ch_one, a, b, c, d]

end Myers
