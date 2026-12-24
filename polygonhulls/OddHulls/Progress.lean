module

public import OddHulls.Assembly
public import OddHulls.Derived
public import OddHulls.A.Disc
public import OddHulls.A.Contact
public import OddHulls.A.Small
public import OddHulls.A.Normalize
public import OddHulls.A.NodesFive
public import OddHulls.B.Realize
public import OddHulls.B.Packing
public import OddHulls.B.WordsFive
public import OddHulls.B.WordsSeven
public import OddHulls.B.Uniform
public import OddHulls.C.Transfer
public import OddHulls.D.Final

/-! The four parts of the odd proof collected as target statements, the case `k = 5`, and the reduction of the main theorem to
`loses_seven`, which `Main.lean` supplies. -/

@[expose] public section

set_option autoImplicit false
namespace OddHulls
open Real MeasureTheory

/-- Part A is complete. -/
theorem part_A : Target.normalize ∧ Target.tree ∧ Target.corners_exist ∧ Target.labels ∧ Target.walk ∧
    Target.missing ∧ Target.one_off ∧ Target.degrees ∧ Target.bipartite ∧ Target.contact_types ∧ Target.contact ∧
    Target.disc ∧ Target.nodes_seven ∧ Target.nodes_five ∧ Target.small ∧ Target.polygon :=
  ⟨A.normalize, A.tree, A.corners_exist, A.labels, walk_of_labels A.corners_exist A.labels, A.missing, A.one_off,
    A.degrees, A.bipartite, A.contact_types, contact_of_types A.contact_types, A.disc, A.nodes_seven, A.nodes_five,
    A.small, A.polygon⟩

/-- Part B is complete. -/
theorem part_B : Target.path_value ∧ Target.realize ∧ Target.word_packing ∧ Target.words_five ∧ Target.words_seven ∧
    Target.block ∧ Target.rounded ∧ Target.uniform :=
  ⟨B.path_value, B.realize, B.word_packing, B.words_five, B.words_seven, B.block, B.rounded, B.uniform⟩

/-- The three general statements of part C that part D uses. -/
theorem part_C_general : Target.sine ∧ Target.transfer ∧ Target.direct := ⟨C.sine, C.transfer, C.direct⟩

/-- A relaxed path polygon bounds the area for every pentagon packing that is not one-sided. -/
theorem part_D : Target.loses_five :=
  D.loses_five A.tree (walk_of_labels A.corners_exist A.labels) A.missing A.bipartite A.disc A.nodes_five A.one_off
    C.transfer C.direct B.words_five

/-- For every positive number of pentagons, an ordered word attains the maximum. The proof specializes
the argument of `maximum_of_targets` to `k = 5`. -/
theorem maximum_five (n : ℕ) (hn : 1 ≤ n) :
    ∃ q : ℝ, IsGreatest (wordValues 5 (n - 1)) q ∧ IsGreatest (values 5 n) q := by
  have hk : 5 ≤ 5 := le_rfl
  have ho : Odd 5 := by decide
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h, hO, hC, hB⟩ := B.realize 5 m hk ho
  have key : ∀ (P : Fin (m + 1) → Point) (σ : Fin (m + 1) → ℤ), Animal 5 P σ →
      volume.real (hull 5 P σ) ≤ volume.real (wordHull 5 m h) := by
    intro P σ hA
    suffices hull2 5 P σ ≤ 2 * volume.real (wordHull 5 m h) by unfold hull2 at this; linarith
    by_cases h1 : OneSided 5 P σ
    · obtain ⟨h', L, hL, he⟩ := A.polygon 5 m P σ hk ho hA h1
      exact he ▸ hB h' L hL
    · obtain ⟨h', L, hL, hX⟩ := part_D m P σ (by by_contra hm; exact h1 (A.small 5 m P σ hk ho (by omega) hA)) hA h1
      exact hX.trans (hB h' L hL)
  have ub : volume.real (wordHull 5 m h) / volume.real (wordCell 5 h 0) ∈ upperBounds (values 5 (m + 1)) := by
    rintro _ ⟨r, p, a, i, hp, rfl⟩
    obtain ⟨P, σ, hA, he⟩ := A.normalize 5 (m + 1) r p a hk ho hp
    rw [he i, wordCell_zero (by omega)]
    exact div_le_div_of_nonneg_right (key P σ hA) measureReal_nonneg
  have sub := wordValues_subset B.word_packing m hk ho
  have hq : volume.real (wordHull 5 m h) / volume.real (wordCell 5 h 0) ∈ wordValues 5 m := ⟨h, hO, hC, rfl⟩
  exact ⟨_, ⟨hq, fun x hx => ub (sub hx)⟩, sub hq, ub⟩

/-- The main theorem from `loses_seven`, proved in `C/Final.lean` and applied in `Main.lean`. -/
theorem maximum_of_rest (h7 : Target.loses_seven) : Maximum :=
  maximum_of_targets A.normalize A.small A.polygon B.word_packing B.realize h7 part_D

end OddHulls
