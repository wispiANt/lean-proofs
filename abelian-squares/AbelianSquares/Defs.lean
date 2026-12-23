module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Definitions (arXiv:1604.02238, sections 1 and 2) and basic facts about the maximum. -/

namespace AbelianSquares

/-- The Parikh vector of a word: how often each letter occurs. -/
def parikh {σ : ℕ} (w : List (Fin σ)) : Fin σ → ℕ := fun a => w.count a

/-- `P` is the Parikh vector of the half of an abelian square occurring in `w`: some factor `u ++ v`
of `w` has nonempty halves with the same Parikh vector `P`. -/
def IsSquareVector {σ : ℕ} (w : List (Fin σ)) (P : Fin σ → ℕ) : Prop :=
  ∃ u v : List (Fin σ), u ≠ [] ∧ v ≠ [] ∧ u ++ v <:+: w ∧ parikh u = P ∧ parikh v = P

/-- The number of nonequivalent abelian squares in `w`. Two abelian squares are equivalent when
their halves have the same Parikh vector. -/
noncomputable def numSquares {σ : ℕ} (w : List (Fin σ)) : ℕ := {P | IsSquareVector w P}.ncard

/-- `SQ′_Abel(n, σ)`: the maximum of `numSquares w` over all words `w` of length `n` over an
alphabet with `σ` letters. -/
noncomputable def SQ (n σ : ℕ) : ℕ :=
  sSup {k | ∃ w : List (Fin σ), w.length = n ∧ numSquares w = k}

section basic
variable {σ : ℕ}

lemma squareVectors_finite (w : List (Fin σ)) : {P | IsSquareVector w P}.Finite := by
  refine ((List.finite_toSet w.sublists).image parikh).subset ?_
  rintro P ⟨u, v, -, -, h, hu, -⟩
  refine ⟨u, ?_, hu⟩
  have : u.Sublist w := (List.sublist_append_left u v).trans h.sublist
  simpa using this

lemma numSquares_set_finite (n σ : ℕ) :
    {k | ∃ w : List (Fin σ), w.length = n ∧ numSquares w = k}.Finite := by
  refine (Set.finite_range fun w : List.Vector (Fin σ) n => numSquares w.1).subset ?_
  rintro k ⟨w, hw, rfl⟩
  exact ⟨⟨w, hw⟩, rfl⟩

lemma le_SQ (w : List (Fin σ)) : numSquares w ≤ SQ w.length σ :=
  le_csSup (numSquares_set_finite _ _).bddAbove ⟨w, rfl, rfl⟩

/-- The maximum is attained, for a nonempty alphabet. -/
theorem SQ_attained (n : ℕ) {σ : ℕ} (hσ : 1 ≤ σ) :
    ∃ w : List (Fin σ), w.length = n ∧ numSquares w = SQ n σ := by
  have hne : {k | ∃ w : List (Fin σ), w.length = n ∧ numSquares w = k}.Nonempty :=
    ⟨_, List.replicate n ⟨0, hσ⟩, by simp, rfl⟩
  exact hne.csSup_mem (numSquares_set_finite _ _)

lemma numSquares_mono {w w' : List (Fin σ)} (h : w <:+: w') : numSquares w ≤ numSquares w' := by
  refine Set.ncard_le_ncard ?_ (squareVectors_finite _)
  rintro P ⟨u, v, hu, hv, hw, h1, h2⟩
  exact ⟨u, v, hu, hv, hw.trans h, h1, h2⟩

/-- For a fixed nonempty alphabet, the maximum number of classes is nondecreasing in the word length. -/
theorem SQ_mono_left {n n' : ℕ} (h : n ≤ n') {σ : ℕ} (hσ : 1 ≤ σ) : SQ n σ ≤ SQ n' σ := by
  obtain ⟨w, hw, e⟩ := SQ_attained n hσ
  have hl : (w ++ List.replicate (n' - n) (⟨0, hσ⟩ : Fin σ)).length = n' := by simp [hw]; omega
  rw [← e]
  have h1 := le_SQ (w ++ List.replicate (n' - n) (⟨0, hσ⟩ : Fin σ))
  rw [hl] at h1
  exact (numSquares_mono (List.prefix_append w _).isInfix).trans h1

lemma numSquares_map_le {τ : ℕ} (g : Fin σ → Fin τ) (hg : Function.Injective g)
    (w : List (Fin σ)) : numSquares w ≤ numSquares (w.map g) := by
  have key : ∀ u : List (Fin σ), ∀ a, parikh (u.map g) (g a) = parikh u a := fun u a => by
    simp [parikh, List.count_map_of_injective _ _ hg]
  have key2 : ∀ u v : List (Fin σ), parikh u = parikh v → parikh (u.map g) = parikh (v.map g) := by
    intro u v h
    have : u.Perm v := List.perm_iff_count.2 fun a => congrFun h a
    funext b
    exact List.perm_iff_count.1 (this.map g) b
  classical
  have hch : ∀ P : Fin σ → ℕ, ∃ Q : Fin τ → ℕ, IsSquareVector w P →
      IsSquareVector (w.map g) Q ∧ ∀ a, Q (g a) = P a := by
    intro P
    by_cases hP : IsSquareVector w P
    · obtain ⟨u, v, hu, hv, ⟨s, t, hw⟩, h1, h2⟩ := hP
      refine ⟨parikh (u.map g), fun _ => ⟨⟨u.map g, v.map g, by simpa, by simpa,
        ⟨s.map g, t.map g, by simp [← hw]⟩, rfl, (key2 u v (h1.trans h2.symm)).symm⟩, ?_⟩⟩
      intro a; rw [key, h1]
    · exact ⟨0, fun h => absurd h hP⟩
  choose Q hQ using hch
  refine Set.ncard_le_ncard_of_injOn Q (fun P hP => (hQ P hP).1) ?_ (squareVectors_finite _)
  intro P hP P' hP' e
  funext a
  rw [← (hQ P hP).2 a, ← (hQ P' hP').2 a, e]

/-- Larger alphabets give at least as many squares. -/
theorem SQ_mono_right (n : ℕ) {σ τ : ℕ} (hσ : 1 ≤ σ) (h : σ ≤ τ) : SQ n σ ≤ SQ n τ := by
  obtain ⟨w, hw, e⟩ := SQ_attained n hσ
  have hl : (w.map (Fin.castLE h)).length = n := by simp [hw]
  rw [← e]
  have h1 := le_SQ (w.map (Fin.castLE h))
  rw [hl] at h1
  exact (numSquares_map_le _ (Fin.castLE_injective h) w).trans h1

end basic
end AbelianSquares
