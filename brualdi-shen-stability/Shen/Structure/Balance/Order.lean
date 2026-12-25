module

public import Shen.Structure.Staircase.Normalize
public import Shen.Matching
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
namespace BrualdiShen.Restore
open Finset Staircase
variable {m n : ℕ} {B : Board m n}

/-- Inclusion of column cuts forces inclusion of row cuts as well. -/
theorem dual_chain (D : Board m n) (h : ∀ x y, cuts D x ⊆ cuts D y ∨ cuts D y ⊆ cuts D x)
    (i j : Fin m) :
    cuts (transpose D) i ⊆ cuts (transpose D) j ∨ cuts (transpose D) j ⊆ cuts (transpose D) i := by
  by_cases a : cuts (transpose D) i ⊆ cuts (transpose D) j
  · exact .inl a
  obtain ⟨x,hx,hj⟩ := Set.not_subset.mp a
  right
  intro y hy
  rcases h x y with b|b
  · exact b hx
  · exact False.elim (hj (b hy))

theorem trans (h : SignedStaircase B) : SignedStaircase (transpose B) := by
  obtain ⟨r,c,hr,hc,h⟩ := h
  refine ⟨c,r,hc,hr,?_⟩
  let D : Board m n := fun i x => r i * B i x * c x
  have he (x i) : c x * transpose B x i * r i = transpose D x i := by
    unfold transpose D
    ac_rfl
  intro i j
  simp only [he]
  exact dual_chain D h i j

/-- After sorting, one of the two signs in each column is an interval.
The interval is allowed to be empty. -/
def IntervalOrder (B : Board m n) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ x, ∃ z : ℤ, IsSign z ∧ ∀ a b c, a ≤ b → b ≤ c →
    B (σ a) x = z → B (σ c) x = z → B (σ b) x = z

theorem ordered (hs : ∀ i x, IsSign (B i x)) (h : SignedStaircase B) :
    ∃ σ, IntervalOrder B σ := by
  obtain ⟨r,c,hr,hc,h⟩ := h
  let D : Board m n := fun i x => r i * B i x * c x
  let R := fun i => univ.filter fun x => D i x = -1
  have chain (i j) : R i ⊆ R j ∨ R j ⊆ R i := by
    have aux (a b) (ha : cuts (transpose D) a ⊆ cuts (transpose D) b) : R a ⊆ R b :=
      fun _ ht => mem_filter.mpr ⟨mem_univ _,ha (mem_filter.mp ht).2⟩
    exact (dual_chain D h i j).imp (aux i j) (aux j i)
  have inc (i j) (hl : (R i).card ≤ (R j).card) : R i ⊆ R j := by
    rcases chain i j with a|a
    · exact a
    · exact (eq_of_subset_of_card_le a hl).symm.subset
  let key := fun i => if r i = 1 then (R i).card else n+1+(R i).card
  let σ := Tuple.sort key
  have mono {a b} (hab : a ≤ b) : key (σ a) ≤ key (σ b) := Tuple.monotone_sort key hab
  have bound (i) : (R i).card ≤ n := by simpa using card_le_univ (R i)
  refine ⟨σ, fun x => ⟨-c x, ?_, ?_⟩⟩
  · rcases hc x with hx|hx <;> simp [IsSign,hx]
  have pos (i) (hi : r i = 1) : x ∈ R i ↔ B i x = -c x := by
    rcases hs i x with a|a <;> rcases hc x with b|b <;> simp [R,D,hi,a,b]
  have neg (i) (hi : r i ≠ 1) : x ∉ R i ↔ B i x = -c x := by
    have h' := (hr i).resolve_left hi
    rcases hs i x with a|a <;> rcases hc x with b|b <;> simp [R,D,h',a,b]
  intro a b t hab hbt ha ht
  by_cases hb : r (σ b) = 1
  · have hle := mono hab
    by_cases h₀ : r (σ a) = 1
    · simp only [key,h₀,hb,↓reduceIte] at hle
      exact (pos _ hb).mp (inc _ _ hle ((pos _ h₀).mpr ha))
    · simp only [key,h₀,hb,↓reduceIte] at hle
      have := bound (σ b)
      omega
  · have hle := mono hbt
    by_cases h₀ : r (σ t) = 1
    · simp only [key,h₀,hb,↓reduceIte] at hle
      have := bound (σ t)
      omega
    · simp only [key,h₀,hb,↓reduceIte] at hle
      exact (neg _ hb).mp fun hx => (neg _ h₀).mpr ht (inc _ _ (by omega) hx)

end BrualdiShen.Restore
