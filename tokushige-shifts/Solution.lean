module
public import ShiftExample
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace ShiftExample

open Finset

abbrev Point := Fin 6
abbrev Member := Finset Point

def missing (s : Member) : Member := univ \ s

/-- All arguments are omissions. The output consists of members. -/
def withPairs (a b c d e f : Member) : Family 6 :=
  {missing ∅, missing {0}, missing {1}, missing {2}, missing {3}, missing {4}, missing {5},
   missing a, missing b, missing c, missing d, missing e, missing f}

/-- Balanced linked cubes of Balogh, Chen, Hendrey, Lund, Luo, Tompkins and Tran.
The one-based omission pairs are 12, 13, 23, 45, 46, 56. -/
def start := withPairs {0,1} {0,2} {1,2} {3,4} {3,5} {4,5}

attribute [local instance high] Finset.decidableDforallFinset Finset.decidableExistsAndFinset
set_option maxHeartbeats 4000000 in
theorem blocked : ∀ X ∈ (univ : Member).powerset, X ∉ start →
    ∃ A ∈ start, ∃ B ∈ start, X ∩ A ∩ B = ∅ := by
  decide +kernel

def Triples (G : Family 6) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, ∀ C ∈ G, A ∩ B ∩ C ≠ ∅

set_option maxHeartbeats 4000000 in
theorem good : Triples start := by
  unfold Triples
  decide +kernel

/-- A triple is exactly a choice indexed by Fin 3. -/
theorem triple_iff (G : Family 6) : Intersects 3 1 G ↔ Triples G := by
  constructor
  · intro h A ha B hb C hc
    let f : Fin 3 → G := ![⟨A, ha⟩, ⟨B, hb⟩, ⟨C, hc⟩]
    obtain ⟨x, hx⟩ := card_pos.mp (h f)
    have hall := (mem_filter.mp hx).2
    exact (show (A ∩ B ∩ C).Nonempty from
      ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨hall 0, hall 1⟩, hall 2⟩⟩).ne_empty
  · intro h f
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr
      (h _ (f 0).property _ (f 1).property _ (f 2).property)
    rw [mem_inter, mem_inter] at hx
    apply card_pos.mpr
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro j
    fin_cases j
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2

theorem maximal_start : MaximalFamily 3 1 start := by
  refine ⟨(triple_iff _).mpr good, ?_⟩
  intro X hx h
  obtain ⟨A, ha, B, hb, empty⟩ := blocked X (mem_powerset.mpr (subset_univ _)) hx
  exact (triple_iff _).mp h X (mem_insert_self ..)
    A (mem_insert_of_mem ha) B (mem_insert_of_mem hb) empty

/-- The only changes are to two-point omissions.
After (1,4) they are 24, 34, 23, 45, 46, 56. -/
def first := withPairs {1,3} {2,3} {1,2} {3,4} {3,5} {4,5}

/-- After (2,5) they are 24, 34, 35, 45, 46, 56. -/
def second := withPairs {1,3} {2,3} {2,4} {3,4} {3,5} {4,5}

/-- After (4,6) they are 26, 36, 35, 45, 46, 56. -/
def lastFamily := withPairs {1,5} {2,5} {2,4} {3,4} {3,5} {4,5}

theorem step_one : shift start 0 3 = first := by decide +kernel
theorem step_two : shift first 1 4 = second := by decide +kernel
theorem step_three : shift second 3 5 = lastFamily := by decide +kernel

theorem path : Reachable start lastFamily := by
  refine ⟨[⟨(0,3), by decide⟩, ⟨(1,4), by decide⟩, ⟨(3,5), by decide⟩], ?_⟩
  change shift (shift (shift start 0 3) 1 4) 3 5 = lastFamily
  rw [step_one, step_two, step_three]

set_option maxHeartbeats 4000000 in
theorem add_pair : missing {1,4} ∉ first ∧
    Intersects 3 1 (insert (missing {1,4}) first) := by
  rw [triple_iff]
  unfold Triples
  decide +kernel

theorem loss : ¬ MaximalFamily 3 1 (shift start 0 3) := by
  rw [step_one]
  exact fun h => h.2 _ add_pair.1 add_pair.2

theorem fixed : Shifted lastFamily := by
  unfold Shifted
  decide +kernel

theorem strict : lastFamily ⊂ model 6 3 1 1 := by decide +kernel
theorem start_size : start.card = 13 := by decide +kernel
theorem model_size : (model 6 3 1 1).card = 20 := by decide +kernel

theorem iso_card {n : ℕ} {G H : Family n} (h : Iso G H) : G.card = H.card := by
  obtain ⟨e, rfl⟩ := h
  exact (card_image_of_injective G (map_injective e.toEmbedding)).symm

theorem six_points :
    ∃ G H : Family 6, MaximalFamily 3 1 G ∧ Shifted H ∧ Reachable G H ∧
      H ⊂ model 6 3 1 1 ∧ G.card = 13 ∧ (model 6 3 1 1).card = 20 ∧
      ¬ Iso G (model 6 3 1 1) := by
  refine ⟨start, lastFamily, maximal_start, fixed, path, strict, start_size, model_size, ?_⟩
  intro h
  have eq := iso_card h
  rw [start_size, model_size] at eq
  contradiction

theorem not_conjecture3 : ¬ Conjecture3 := by
  intro claim
  obtain ⟨G, H, m, s, p, sub, _, _, ne⟩ := six_points
  exact ne (claim 6 3 1 1 (by decide) (by decide) (by decide) (by decide)
    G H m s p sub.1)

theorem not_lemma4 : ¬ Lemma4 := by
  intro claim
  obtain ⟨G, H, m, s, p, sub, _, _, ne⟩ := six_points
  exact ne (claim 6 1 1 (by decide) (by decide) (by decide) (Or.inr rfl)
    G H m s p sub.1)

end ShiftExample
