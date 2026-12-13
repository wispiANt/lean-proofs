module

public import BryantHorsley.Repack
public import BryantHorsley.Colouring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# Bryant–Horsley Theorem 6.9 = Andersen–Hilton–Mendelsohn (1980) Lemma 4

**Statement (BH Theorem 6.9).** Let `(U, A)` be a PSTS of order `u ≡ 0, 1 (mod 3)` with leave `L`.
If `Δ(L) < h := ⌈(u+1)/2⌉` and some PSTS of order `h` has `ε(L)/3` triples, then `(U, A)` embeds
in an STS of order `2u + 1`.

Lean: `BryantHorsley.theorem_6_9` (the BH form) and `BryantHorsley.theorem_6_9'` (the same with
`3 * |P| = ε(L)` and without the congruence, which the proof never uses: it only serves to make
`ε(L)` divisible by 3). Orders: old points `V`, `n = |V|`; new points `0, ..., n` (`n + 1` of them);
`h = (n + 2) / 2`, so `2h ≤ n + 2`.

## Paper proof (settled here; it follows AHM pp. 563–568 with the citations replaced)

AHM never use maximality of `A` in the direction needed (their Remark after Lemma 1), so no
maximalisation step is needed.

1. *Colouring.* Vizing (`Colouring.vizing_aux`, `Δ(L) < h`) colours `L` with colours `0..h-1`.
   Encode it as the PSTS `C0` on `V ⊕ Fin h` with blocks `{x, y, c}` (`xy ∈ L` coloured `c`).
   Lemma 3.3 (`exists_balanced_repacking`, old side `V`) gives a repacking `C`: it keeps the
   covered old pairs (exactly the edges of `L`), keeps the number of blocks of each type (so every
   block of `C` has exactly one colour point; no colour pair is covered), and balances the leave
   degrees of the colour points within 2. This is the equalized colouring (McDiarmid, de Werra):
   `r_C(c)` = number of edges of colour `c`, all within 1 of each other, summing to `ε(L)`.
2. *Equitable PSTS (AHM Theorem 4 for this use).* Lemma 3.3 with old side empty applied to the
   given PSTS of order `h` gives `P1` with `ε(L)/3` blocks and replication numbers within 1,
   summing to `ε(L)`. Two sequences of length `h` with spread at most 1 and equal sums are
   rearrangements of each other (`exists_perm_of_balanced`), so after relabelling `P` has
   `r_P(c) = r_C(c)` for every colour `c`.
3. *The square (AHM Lemma 1, sufficiency).* Rows and columns are the new points `0..n`. Row `i`
   has diagonal symbol set `D i` = old points met by an edge of colour `i` (empty for `i ≥ h`),
   blocked cells `(i, j)` for pairs covered by `P`, and `|D i| = 2 r_C(i) = 2 r_P(i)` = number of
   blocked cells in row `i`. A filling `φ` of all unblocked off-diagonal cells is wanted that is
   symmetric, has no repeated symbol in a row, and avoids `D i` in row `i`; then every row
   holds every old point exactly once (counting). The STS is
   `A ∪ C ∪ P ∪ {{i, j, φ i j}}`: old pairs are covered by `A` or (if in `L`) by `C`; an old point
   `x` and new point `i` by `C` if `x ∈ D i`, else by the cell of row `i` holding `x`; two new
   points by `P` if blocked, else by their cell. Coverage is unique in each case.
4. *Filling (AHM Lemmas 2 and 3, one column at a time).* Invariant at stage `s` (square on
   `0..s-1`): symmetric, proper, avoiding; `N(x)`, the number of rows holding `x`, has the parity
   of the number of `i < s` with `x ∈ D i`; and for `s ≥ h`, `N(x) ≥ 2s - n - 1`.
   Column `s` is a choice `g i` for each row `i < s` whose cell `(i, s)` is unblocked, injective,
   avoiding row `i` and `D s`.
   * `s < h` (AHM Lemma 3, greedy): each row `i` holds at most `h - 2` symbols (its `h - 1`
     cells inside the first `h` columns, minus the blocked ones, minus cell `s`, plus `D i`),
     and `|D s| + #rows ≤ h - 1`, so each row has at least `n - 2h + 3 + #rows > #rows` choices;
     Hall gives distinct choices.
   * `s ≥ h` (AHM Lemma 2): every row `i < s` holds exactly `s - 1` symbols, so misses `n - s + 1`;
     symbol `x` is missed by `s - N(x) ≤ n - s + 1` rows. Hall with `n - s` dummy rows joined to
     the non-tight symbols gives an injective choice that uses every tight symbol
     (`N(x) = 2s - n - 1`). This replaces König's theorem (one colour class of a König colouring is
     exactly such a matching).
   * `N` grows by 2 for each chosen symbol and by 1 for each element of `D s`, which keeps the
     parity; tight symbols gain 2, others had slack 2 by parity, which keeps the bound. At `s = h`
     the bound follows from parity: `N(x) ≡ deg_L(x) ≡ n - 1 (mod 2)` and `2h ≤ n + 2`.
   * At `s = n + 1` row `i` has `|D i| + (n - |D i|) = n` distinct symbols: every old point.

No König, McDiarmid–de Werra or Schönheim theorem is needed as an import: they are replaced by
Hall (Mathlib) and Lemma 3.3 (`Repack.lean`). Vizing comes from `Colouring.lean`.
-/

namespace BryantHorsley
namespace AHM

open Finset BryantHorsley.Graph

universe u v w

/-! ## General PSTS constructions -/

section General

variable {V : Type u} {X : Type v}

/-- Image of a PSTS under an injective map of points. -/
def mapPSTS (B : PSTS V) (f : V ↪ X) : PSTS X where
  blocks := B.blocks.map ⟨fun t => t.map f, Finset.map_injective f⟩
  triple := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    change (s.map f).card = 3
    rw [Finset.card_map]
    exact B.triple hs
  pair_unique := by
    intro s t x y hs ht hxy hxs hys hxt hyt
    obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    change x ∈ s'.map f at hxs
    change y ∈ s'.map f at hys
    change x ∈ t'.map f at hxt
    change y ∈ t'.map f at hyt
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hys
    have ha' := (Finset.mem_map' f).mp hxt
    have hb' := (Finset.mem_map' f).mp hyt
    have hab : a ≠ b := fun h => hxy (by rw [h])
    rw [B.pair_unique hs' ht' hab ha hb ha' hb']

theorem mem_mapPSTS {B : PSTS V} {f : V ↪ X} {t : Finset X} :
    t ∈ (mapPSTS B f).blocks ↔ ∃ s ∈ B.blocks, s.map f = t := by
  change t ∈ B.blocks.map _ ↔ _
  rw [Finset.mem_map]
  rfl

theorem covered_mapPSTS_iff {B : PSTS V} {f : V ↪ X} {x y : V} :
    (mapPSTS B f).Covered (f x) (f y) ↔ B.Covered x y := by
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    obtain ⟨s, hs, rfl⟩ := mem_mapPSTS.mp ht
    exact ⟨s, hs, (Finset.mem_map' f).mp hx, (Finset.mem_map' f).mp hy⟩
  · rintro ⟨s, hs, hx, hy⟩
    exact ⟨s.map f, mem_mapPSTS.mpr ⟨s, hs, rfl⟩, (Finset.mem_map' f).mpr hx,
      (Finset.mem_map' f).mpr hy⟩

theorem covered_map_range {B : PSTS V} {f : V ↪ X} {p q : X} (h : (mapPSTS B f).Covered p q) :
    ∃ x y, p = f x ∧ q = f y ∧ B.Covered x y := by
  obtain ⟨t, ht, hp, hq⟩ := h
  obtain ⟨s, hs, rfl⟩ := mem_mapPSTS.mp ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hq
  exact ⟨x, y, rfl, rfl, s, hs, hx, hy⟩

theorem card_through_mapPSTS (B : PSTS V) (f : V ↪ X) (x : V) :
    ((mapPSTS B f).through (f x)).card = (B.through x).card := by
  have e : (mapPSTS B f).through (f x) =
      (B.through x).map ⟨fun t => t.map f, Finset.map_injective f⟩ := by
    ext t
    rw [PSTS.mem_through, Finset.mem_map, mem_mapPSTS]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hx⟩
      exact ⟨s, PSTS.mem_through.mpr ⟨hs, (Finset.mem_map' f).mp hx⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, hx⟩ := PSTS.mem_through.mp hs
      exact ⟨⟨s, hs, rfl⟩, (Finset.mem_map' f).mpr hx⟩
  rw [e, Finset.card_map]

/-- Union of two PSTS with no common covered pair. -/
def unionPSTS [DecidableEq V] (B C : PSTS V)
    (h : ∀ x y, x ≠ y → B.Covered x y → C.Covered x y → False) : PSTS V where
  blocks := B.blocks ∪ C.blocks
  triple := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact B.triple ht
    · exact C.triple ht
  pair_unique := by
    intro s t x y hs ht hxy hxs hys hxt hyt
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact B.pair_unique hs ht hxy hxs hys hxt hyt
    · exact (h x y hxy ⟨s, hs, hxs, hys⟩ ⟨t, ht, hxt, hyt⟩).elim
    · exact (h x y hxy ⟨t, ht, hxt, hyt⟩ ⟨s, hs, hxs, hys⟩).elim
    · exact C.pair_unique hs ht hxy hxs hys hxt hyt

theorem covered_unionPSTS [DecidableEq V] {B C : PSTS V}
    {h : ∀ x y, x ≠ y → B.Covered x y → C.Covered x y → False} {x y : V} :
    (unionPSTS B C h).Covered x y ↔ B.Covered x y ∨ C.Covered x y := by
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    rcases Finset.mem_union.mp ht with ht | ht
    · exact Or.inl ⟨t, ht, hx, hy⟩
    · exact Or.inr ⟨t, ht, hx, hy⟩
  · rintro (⟨t, ht, hx, hy⟩ | ⟨t, ht, hx, hy⟩)
    · exact ⟨t, Finset.mem_union_left _ ht, hx, hy⟩
    · exact ⟨t, Finset.mem_union_right _ ht, hx, hy⟩

/-- Covered degree is twice the replication number. -/
theorem card_used_eq [Fintype V] (B : PSTS V) (x : V) :
    (neighborsWithin B.used Finset.univ x).card = 2 * (B.through x).card := by
  classical
  have h1 := B.degree_partition Finset.univ x
  have h2 := B.leave_degree_add x
  simp only [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h1
  unfold Graph.degree at h2
  omega

/-- Lemma 3.3 turns leave-degree balance into replication balance. -/
theorem through_bal {Y : Type w} [Fintype Y] {U : Finset Y} {C : PSTS Y}
    (hbal : ∀ ⦃x y⦄, x ∉ U → y ∉ U → degree C.leave x ≤ degree C.leave y + 2)
    {x y : Y} (hx : x ∉ U) (hy : y ∉ U) :
    (C.through x).card ≤ (C.through y).card + 1 := by
  have h1 := hbal hy hx
  have h2 := C.leave_degree_add x
  have h3 := C.leave_degree_add y
  omega

/-- **Equitable PSTS** (AHM Theorem 4): any number of triples realised on `k` points is realised
with replication numbers differing by at most one. -/
theorem exists_equitable {k : ℕ} (P0 : PSTS (Fin k)) :
    ∃ P : PSTS (Fin k), P.blocks.card = P0.blocks.card ∧
      ∀ i j, (P.through i).card ≤ (P.through j).card + 1 := by
  obtain ⟨P, hrep, hbal⟩ := PSTS.exists_balanced_repacking (∅ : Finset (Fin k)) P0
  exact ⟨P, hrep.card_blocks, fun i j => through_bal hbal (Finset.notMem_empty i)
    (Finset.notMem_empty j)⟩

theorem blockType_eq_filter {Y : Type w} [DecidableEq Y] (S t : Finset Y) :
    PSTS.blockType S t = (t.filter (· ∈ S)).card := by
  unfold PSTS.blockType
  congr 1
  ext y
  simp

end General

/-! ## Hall: systems of distinct representatives -/

section Hall

theorem exists_sdr_of_card {ι : Type u} {α : Type v} [DecidableEq α] [Nonempty α]
    (R : Finset ι) (A : ι → Finset α) (hA : ∀ i ∈ R, R.card ≤ (A i).card) :
    ∃ g : ι → α, (∀ i ∈ R, g i ∈ A i) ∧ ∀ i ∈ R, ∀ j ∈ R, g i = g j → i = j := by
  classical
  have hall : ∀ s : Finset R, s.card ≤ (s.biUnion (fun i : R => A i.1)).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc s.card ≤ (Finset.univ : Finset R).card := Finset.card_le_univ s
        _ = R.card := by rw [Finset.card_univ, Fintype.card_coe]
        _ ≤ (A i.1).card := hA i.1 i.2
        _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem (fun i : R => A i.1) hi)
  obtain ⟨f, hf, hfA⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  refine ⟨fun i => if h : i ∈ R then f ⟨i, h⟩ else Classical.arbitrary α, ?_, ?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact hfA _
  · intro i hi j hj e
    simp only [dif_pos hi, dif_pos hj] at e
    exact congrArg Subtype.val (hf e)

/-- Hall with dummies: rows of degree `D`, symbols of degree at most `D`; an injective choice that
uses every symbol of degree exactly `D` (the matching of AHM Lemma 2, replacing König). -/
theorem exists_sdr_tight {ι : Type u} {α : Type v} [Fintype α] [DecidableEq α] [DecidableEq ι]
    [Nonempty α] (R : Finset ι) (A : ι → Finset α) (D : ℕ) (hD : 0 < D)
    (hR : ∀ i ∈ R, (A i).card = D)
    (hα : ∀ x : α, (R.filter (fun i => x ∈ A i)).card ≤ D)
    (hcard : R.card ≤ Fintype.card α) :
    ∃ g : ι → α, (∀ i ∈ R, g i ∈ A i) ∧ (∀ i ∈ R, ∀ j ∈ R, g i = g j → i = j) ∧
      ∀ x : α, (R.filter (fun i => x ∈ A i)).card = D → ∃ i ∈ R, g i = x := by
  classical
  set k := Fintype.card α - R.card with hk
  let NT : Finset α := Finset.univ.filter (fun x => (R.filter (fun i => x ∈ A i)).card < D)
  let T : Finset α := Finset.univ.filter (fun x => ¬ (R.filter (fun i => x ∈ A i)).card < D)
  let t : R ⊕ Fin k → Finset α := fun y => Sum.elim (fun i : R => A i.1) (fun _ => NT) y
  have key1 : ∀ X ⊆ R, X.card ≤ (X.biUnion A).card := by
    intro X hX
    have hm := Finset.card_mul_le_card_mul (s := X) (t := X.biUnion A)
      (r := fun i x => x ∈ A i) (m := D) (n := D)
      (by
        intro i hi
        simp only [Finset.bipartiteAbove]
        rw [← hR i (hX hi)]
        exact Finset.card_le_card (fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, hx⟩))
      (by
        intro x _
        simp only [Finset.bipartiteBelow]
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hX)) (hα x))
    exact Nat.le_of_mul_le_mul_right hm hD
  have key2 : ∀ X ⊆ R, (T \ X.biUnion A).card ≤ (R \ X).card := by
    intro X hX
    have hm := Finset.card_mul_le_card_mul (s := T \ X.biUnion A) (t := R \ X)
      (r := fun x i => x ∈ A i) (m := D) (n := D)
      (by
        intro x hx
        simp only [Finset.bipartiteAbove]
        have hxT : x ∈ T := (Finset.mem_sdiff.mp hx).1
        have hxN : x ∉ X.biUnion A := (Finset.mem_sdiff.mp hx).2
        have htight : (R.filter (fun i => x ∈ A i)).card = D := by
          have := hα x
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT
          omega
        rw [← htight]
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_sdiff.mpr ⟨hi.1, fun hiX => hxN ?_⟩, hi.2⟩
        exact Finset.mem_biUnion.mpr ⟨i, hiX, hi.2⟩)
      (by
        intro i hi
        simp only [Finset.bipartiteBelow]
        calc ((T \ X.biUnion A).filter (fun x => x ∈ A i)).card ≤ (A i).card :=
              Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = D := hR i (Finset.mem_sdiff.mp hi).1)
    exact Nat.le_of_mul_le_mul_right hm hD
  have hall : ∀ s : Finset (R ⊕ Fin k), s.card ≤ (s.biUnion t).card := by
    intro s
    let X : Finset ι := s.toLeft.map (Function.Embedding.subtype _)
    have hXR : X ⊆ R := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.2
    have hXcard : X.card = s.toLeft.card := Finset.card_map _
    have hsc := Finset.card_toLeft_add_card_toRight (u := s)
    have hsub1 : X.biUnion A ⊆ s.biUnion t := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_biUnion.mpr ⟨Sum.inl j, Finset.mem_toLeft.mp hj, hxi⟩
    by_cases hr : s.toRight = ∅
    · have h0 : s.toRight.card = 0 := by rw [hr]; rfl
      have h1 := key1 X hXR
      have h2 := Finset.card_le_card hsub1
      omega
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hr
      have hsub2 : NT ⊆ s.biUnion t := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨Sum.inr d, Finset.mem_toRight.mp hd, hx⟩
      have hrk : s.toRight.card ≤ k := by
        calc s.toRight.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      have hsub3 : NT ∪ (T ∩ X.biUnion A) ⊆ s.biUnion t :=
        Finset.union_subset hsub2 (fun x hx => hsub1 (Finset.mem_inter.mp hx).2)
      have hdisj : Disjoint NT (T ∩ X.biUnion A) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx').1).2
        exact h2 h1
      have h3 := Finset.card_le_card hsub3
      rw [Finset.card_union_of_disjoint hdisj] at h3
      have hNT : NT.card + T.card = Fintype.card α := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
          (fun x => (R.filter (fun i => x ∈ A i)).card < D)
        rw [Finset.card_univ] at this
        exact this
      have hIT := Finset.card_inter_add_card_sdiff T (X.biUnion A)
      have h4 := key2 X hXR
      have h5 : (R \ X).card + X.card = R.card := Finset.card_sdiff_add_card_eq_card hXR
      omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hcardι : Fintype.card (R ⊕ Fin k) = Fintype.card α := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcardι⟩
  refine ⟨fun i => if h : i ∈ R then f (Sum.inl ⟨i, h⟩) else Classical.arbitrary α, ?_, ?_, ?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact hft (Sum.inl ⟨i, hi⟩)
  · intro i hi j hj e
    simp only [dif_pos hi, dif_pos hj] at e
    have := hf e
    simp only [Sum.inl.injEq, Subtype.mk.injEq] at this
    exact this
  · intro x hx
    obtain ⟨y, hy⟩ := hbij.2 x
    cases y with
    | inl i =>
      refine ⟨i.1, i.2, ?_⟩
      show (if h : i.1 ∈ R then f (Sum.inl ⟨i.1, h⟩) else _) = x
      rw [dif_pos i.2]
      exact hy
    | inr d =>
      have h1 := hft (Sum.inr d)
      rw [hy] at h1
      have h2 : (R.filter (fun i => x ∈ A i)).card < D := (Finset.mem_filter.mp h1).2
      omega

end Hall

/-! ## Completion of the square (AHM Lemmas 2 and 3) -/

section Completion

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Input of the completion. New points are the naturals below `card V + 1`; `D i` is the
diagonal symbol set of row `i`, `bl i j` marks the cells covered by hexagons, `r` is the order of
the initial square (`⌈(n+1)/2⌉` in the application). -/
structure SquareData (V : Type u) [Fintype V] [DecidableEq V] where
  r : ℕ
  D : ℕ → Finset V
  bl : ℕ → ℕ → Bool
  two_r : 2 * r ≤ Fintype.card V + 2
  bl_symm : ∀ i j, bl i j = bl j i
  bl_irrefl : ∀ i, bl i i = false
  bl_lt : ∀ i j, bl i j = true → i < r ∧ j < r
  D_out : ∀ i, r ≤ i → D i = ∅
  card_bl : ∀ i < r, ((Finset.range r).filter (fun j => bl i j = true)).card = (D i).card
  parity : ∀ x, ((Finset.range r).filter (fun i => x ∈ D i)).card % 2 = (Fintype.card V + 1) % 2

namespace SquareData

variable (d : SquareData V)

/-- An unblocked off-diagonal cell. -/
def cell (i j : ℕ) : Prop := i ≠ j ∧ d.bl i j = false

instance decCell (i j : ℕ) : Decidable (d.cell i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ d.bl i j = false))

theorem cell_symm {i j : ℕ} (h : d.cell i j) : d.cell j i :=
  ⟨h.1.symm, by rw [d.bl_symm]; exact h.2⟩

/-- Symbols of row `i` in the `s × s` square: the diagonal set and the filled cells. -/
def row (s : ℕ) (φ : ℕ → ℕ → V) (i : ℕ) : Finset V :=
  d.D i ∪ ((Finset.range s).filter (fun j => d.cell i j)).image (φ i)

theorem mem_row {s : ℕ} {φ : ℕ → ℕ → V} {i : ℕ} {x : V} :
    x ∈ d.row s φ i ↔ x ∈ d.D i ∨ ∃ j < s, d.cell i j ∧ φ i j = x := by
  unfold row
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, hj, e⟩)
    · exact Or.inl h
    · rw [Finset.mem_filter, Finset.mem_range] at hj
      exact Or.inr ⟨j, hj.1, hj.2, e⟩
  · rintro (h | ⟨j, hj, hc, e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hc⟩, e⟩

/-- Number of rows below `s` holding `x`. -/
def occ (s : ℕ) (φ : ℕ → ℕ → V) (x : V) : ℕ :=
  ((Finset.range s).filter (fun i => x ∈ d.row s φ i)).card

/-- Number of diagonal sets below `s` holding `x`. -/
def dcount (s : ℕ) (x : V) : ℕ := ((Finset.range s).filter (fun i => x ∈ d.D i)).card

theorem parity' (x : V) : d.dcount d.r x % 2 = (Fintype.card V + 1) % 2 := d.parity x

theorem dcount_of_ge {s : ℕ} (hs : d.r ≤ s) (x : V) : d.dcount s x = d.dcount d.r x := by
  unfold dcount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hx⟩
    refine ⟨?_, hx⟩
    by_contra hi
    rw [d.D_out i (by omega)] at hx
    exact Finset.notMem_empty x hx
  · rintro ⟨hi, hx⟩
    exact ⟨by omega, hx⟩

/-- The invariant of the column-by-column construction. -/
structure Inv (s : ℕ) (φ : ℕ → ℕ → V) : Prop where
  symm : ∀ i < s, ∀ j < s, d.cell i j → φ i j = φ j i
  proper : ∀ i < s, ∀ j < s, ∀ k < s, d.cell i j → d.cell i k → φ i j = φ i k → j = k
  avoid : ∀ i < s, ∀ j < s, d.cell i j → φ i j ∉ d.D i
  par : ∀ x, d.occ s φ x % 2 = d.dcount s x % 2
  bound : d.r ≤ s → ∀ x, 2 * s ≤ d.occ s φ x + Fintype.card V + 1

theorem inv_zero (φ : ℕ → ℕ → V) : d.Inv 0 φ where
  symm := fun i hi => absurd hi (Nat.not_lt_zero i)
  proper := fun i hi => absurd hi (Nat.not_lt_zero i)
  avoid := fun i hi => absurd hi (Nat.not_lt_zero i)
  par := fun x => by simp [occ, dcount]
  bound := fun _ _ => by omega

theorem card_bl_range {i s : ℕ} (hs : d.r ≤ s) :
    ((Finset.range s).filter (fun j => d.bl i j = true)).card = (d.D i).card := by
  by_cases hi : i < d.r
  · rw [← d.card_bl i hi]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hb⟩
      exact ⟨(d.bl_lt i j hb).2, hb⟩
    · rintro ⟨hj, hb⟩
      exact ⟨by omega, hb⟩
  · rw [d.D_out i (by omega), Finset.card_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hb
    exact hi (d.bl_lt i j hb).1

/-- Row `i` of the `s × s` square has `s - 1` cells, `|D i|` of them blocked. -/
theorem card_cells {i s : ℕ} (hi : i < s) (hs : d.r ≤ s) :
    ((Finset.range s).filter (fun j => d.cell i j)).card + (d.D i).card = s - 1 := by
  have h1 : ((Finset.range s).filter (fun j => j ≠ i)).card = s - 1 := by
    rw [Finset.filter_ne' (Finset.range s) i, Finset.card_erase_of_mem (Finset.mem_range.mpr hi),
      Finset.card_range]
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.range s).filter (fun j => j ≠ i)) (fun j => d.bl i j = true)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : (Finset.range s).filter (fun j => j ≠ i ∧ d.bl i j = true) =
      (Finset.range s).filter (fun j => d.bl i j = true) := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h, _, hb⟩
      exact ⟨h, hb⟩
    · rintro ⟨h, hb⟩
      refine ⟨h, ?_, hb⟩
      rintro rfl
      rw [d.bl_irrefl] at hb
      exact absurd hb (by decide)
  have e2 : (Finset.range s).filter (fun j => j ≠ i ∧ ¬ d.bl i j = true) =
      (Finset.range s).filter (fun j => d.cell i j) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨h, hne, hb⟩
      exact ⟨h, Ne.symm hne, by simpa using hb⟩
    · rintro ⟨h, hne, hb⟩
      exact ⟨h, Ne.symm hne, by simp [hb]⟩
  rw [e1, e2, d.card_bl_range hs] at h2
  omega

theorem card_row {s : ℕ} {φ : ℕ → ℕ → V} (hI : d.Inv s φ) {i : ℕ} (hi : i < s) :
    (d.row s φ i).card = (d.D i).card + ((Finset.range s).filter (fun j => d.cell i j)).card := by
  have hdisj : Disjoint (d.D i) (((Finset.range s).filter (fun j => d.cell i j)).image (φ i)) := by
    rw [Finset.disjoint_left]
    intro x hxD hx
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact hI.avoid i hi j hj.1 hj.2 (e ▸ hxD)
  have hinj : Set.InjOn (φ i) ((Finset.range s).filter (fun j => d.cell i j) : Finset ℕ) := by
    intro j hj k hk e
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hk' := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
    rw [Finset.mem_range] at hj' hk'
    exact hI.proper i hi j hj'.1 k hk'.1 hj'.2 hk'.2 e
  unfold row
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]

/-- Adding column `s`: `g i` goes into cells `(i, s)` and `(s, i)`. -/
theorem extend {s : ℕ} {φ : ℕ → ℕ → V} (hI : d.Inv s φ) (g : ℕ → V)
    (hg : ∀ i < s, d.cell i s → g i ∉ d.row s φ i ∧ g i ∉ d.D s)
    (hinj : ∀ i < s, ∀ j < s, d.cell i s → d.cell j s → g i = g j → i = j)
    (htight : d.r ≤ s → ∀ x, d.occ s φ x + Fintype.card V + 1 = 2 * s →
      ∃ i < s, d.cell i s ∧ g i = x) :
    d.Inv (s + 1) (fun i j => if j = s then g i else if i = s then g j else φ i j) := by
  set φ' : ℕ → ℕ → V := fun i j => if j = s then g i else if i = s then g j else φ i j with hφ'
  have e1 : ∀ i, φ' i s = g i := fun i => by rw [hφ']; simp
  have e2 : ∀ j, j ≠ s → φ' s j = g j := fun j hj => by rw [hφ']; simp [hj]
  have e3 : ∀ i j, i ≠ s → j ≠ s → φ' i j = φ i j := fun i j hi hj => by rw [hφ']; simp [hi, hj]
  have cs : ¬ d.cell s s := fun h => h.1 rfl
  have m1 : ∀ i < s, ∀ x, x ∈ d.row (s + 1) φ' i ↔ x ∈ d.row s φ i ∨ (d.cell i s ∧ g i = x) := by
    intro i hi x
    rw [d.mem_row, d.mem_row]
    constructor
    · rintro (h | ⟨j, hj, hc, he⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hjs : j = s
        · rw [hjs] at hc he
          exact Or.inr ⟨hc, (e1 i).symm.trans he⟩
        · exact Or.inl (Or.inr ⟨j, by omega, hc, (e3 i j (by omega) hjs).symm.trans he⟩)
    · rintro ((h | ⟨j, hj, hc, he⟩) | ⟨hc, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, hc, (e3 i j (by omega) (by omega)).trans he⟩
      · exact Or.inr ⟨s, by omega, hc, (e1 i).trans he⟩
  have m2 : ∀ x, x ∈ d.row (s + 1) φ' s ↔ x ∈ d.D s ∨ ∃ j < s, d.cell j s ∧ g j = x := by
    intro x
    rw [d.mem_row]
    constructor
    · rintro (h | ⟨j, hj, hc, he⟩)
      · exact Or.inl h
      · have hjs : j ≠ s := fun e => cs (by rwa [e] at hc)
        exact Or.inr ⟨j, by omega, d.cell_symm hc, (e2 j hjs).symm.trans he⟩
    · rintro (h | ⟨j, hj, hc, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, d.cell_symm hc, (e2 j (by omega)).trans he⟩
  let c : V → ℕ := fun x => ((Finset.range s).filter (fun i => d.cell i s ∧ g i = x)).card
  have c_le : ∀ x, c x ≤ 1 := by
    intro x
    apply Finset.card_le_one.mpr
    intro i hi j hj
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    exact hinj i hi.1 j hj.1 hi.2.1 hj.2.1 (hi.2.2.trans hj.2.2.symm)
  have c_pos : ∀ x, 0 < c x ↔ ∃ j < s, d.cell j s ∧ g j = x := by
    intro x
    rw [Finset.card_pos]
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i, hi.1, hi.2⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩⟩
  have occ_succ : ∀ x, d.occ (s + 1) φ' x =
      d.occ s φ x + (if x ∈ d.D s then 1 else 0) + 2 * c x := by
    intro x
    unfold occ
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
    have hsplit : ∀ i ∈ Finset.range s, (if x ∈ d.row (s + 1) φ' i then 1 else 0) =
        (if x ∈ d.row s φ i then 1 else 0) + (if d.cell i s ∧ g i = x then 1 else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hm := m1 i hi x
      by_cases h1 : x ∈ d.row s φ i
      · have h2 : ¬ (d.cell i s ∧ g i = x) := fun h => (hg i hi h.1).1 (h.2 ▸ h1)
        rw [if_pos (hm.mpr (Or.inl h1)), if_pos h1, if_neg h2]
      · by_cases h2 : d.cell i s ∧ g i = x
        · rw [if_pos (hm.mpr (Or.inr h2)), if_neg h1, if_pos h2]
        · have h3 : x ∉ d.row (s + 1) φ' i := fun h => (hm.mp h).elim h1 h2
          rw [if_neg h3, if_neg h1, if_neg h2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hc : (∑ i ∈ Finset.range s, if d.cell i s ∧ g i = x then 1 else 0) = c x := by
      rw [← Finset.card_filter]
    have hlast : (if x ∈ d.row (s + 1) φ' s then 1 else 0) =
        (if x ∈ d.D s then 1 else 0) + c x := by
      have hm := m2 x
      have hcx := c_le x
      have hcp := c_pos x
      by_cases h1 : x ∈ d.D s
      · have h2 : ¬ ∃ j < s, d.cell j s ∧ g j = x := by
          rintro ⟨j, hj, hcj, he⟩
          exact (hg j hj hcj).2 (he ▸ h1)
        rw [if_pos (hm.mpr (Or.inl h1)), if_pos h1]
        have : c x = 0 := by
          by_contra hne
          exact h2 (hcp.mp (Nat.pos_of_ne_zero hne))
        omega
      · rw [if_neg h1]
        by_cases h2 : ∃ j < s, d.cell j s ∧ g j = x
        · rw [if_pos (hm.mpr (Or.inr h2))]
          have := hcp.mpr h2
          omega
        · have h3 : x ∉ d.row (s + 1) φ' s := fun h => (hm.mp h).elim h1 h2
          rw [if_neg h3]
          have : c x = 0 := by
            by_contra hne
            exact h2 (hcp.mp (Nat.pos_of_ne_zero hne))
          omega
    rw [hc, hlast]
    omega
  have dcount_succ : ∀ x, d.dcount (s + 1) x = d.dcount s x + (if x ∈ d.D s then 1 else 0) := by
    intro x
    unfold dcount
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
  have par' : ∀ x, d.occ (s + 1) φ' x % 2 = d.dcount (s + 1) x % 2 := by
    intro x
    rw [occ_succ, dcount_succ]
    have := hI.par x
    omega
  have bound' : d.r ≤ s + 1 → ∀ x, 2 * (s + 1) ≤ d.occ (s + 1) φ' x + Fintype.card V + 1 := by
    intro hr x
    have hp := par' x
    by_cases hs : d.r ≤ s
    · have hb := hI.bound hs x
      have hpo := hI.par x
      have hds : d.dcount s x = d.dcount d.r x := d.dcount_of_ge hs x
      have hpar := d.parity' x
      have hz : (if x ∈ d.D s then 1 else 0) = 0 := by
        rw [d.D_out s hs]
        exact if_neg (Finset.notMem_empty x)
      rw [occ_succ, hz]
      by_cases ht : d.occ s φ x + Fintype.card V + 1 = 2 * s
      · obtain ⟨i, hi, hc, he⟩ := htight hs x ht
        have := (c_pos x).mpr ⟨i, hi, hc, he⟩
        omega
      · omega
    · have hrs : d.r = s + 1 := by omega
      have hdc : d.dcount (s + 1) x % 2 = (Fintype.card V + 1) % 2 := by
        rw [← hrs]
        exact d.parity' x
      have := d.two_r
      omega
  refine ⟨?_, ?_, ?_, par', bound'⟩
  · intro i hi j hj hc
    by_cases his : i = s
    · rw [his] at hc ⊢
      have hjs : j ≠ s := fun e => cs (by rwa [e] at hc)
      rw [e2 j hjs, e1 j]
    · by_cases hjs : j = s
      · rw [hjs, e1 i, e2 i his]
      · rw [e3 i j his hjs, e3 j i hjs his]
        exact hI.symm i (by omega) j (by omega) hc
  · intro i hi j hj k hk hcj hck he
    by_cases his : i = s
    · rw [his] at hcj hck he
      have hjs : j ≠ s := fun e => cs (by rwa [e] at hcj)
      have hks : k ≠ s := fun e => cs (by rwa [e] at hck)
      rw [e2 j hjs, e2 k hks] at he
      exact hinj j (by omega) k (by omega) (d.cell_symm hcj) (d.cell_symm hck) he
    · have hi' : i < s := by omega
      by_cases hjs : j = s
      · by_cases hks : k = s
        · rw [hjs, hks]
        · exfalso
          rw [hjs] at he hcj
          rw [e1 i, e3 i k his hks] at he
          exact (hg i hi' hcj).1 (d.mem_row.mpr (Or.inr ⟨k, by omega, hck, he.symm⟩))
      · by_cases hks : k = s
        · exfalso
          rw [hks] at he hck
          rw [e1 i, e3 i j his hjs] at he
          exact (hg i hi' hck).1 (d.mem_row.mpr (Or.inr ⟨j, by omega, hcj, he⟩))
        · rw [e3 i j his hjs, e3 i k his hks] at he
          exact hI.proper i hi' j (by omega) k (by omega) hcj hck he
  · intro i hi j hj hc
    by_cases his : i = s
    · rw [his] at hc ⊢
      have hjs : j ≠ s := fun e => cs (by rwa [e] at hc)
      rw [e2 j hjs]
      exact (hg j (by omega) (d.cell_symm hc)).2
    · by_cases hjs : j = s
      · rw [hjs] at hc ⊢
        rw [e1 i]
        intro hD
        exact (hg i (by omega) hc).1 (d.mem_row.mpr (Or.inl hD))
      · rw [e3 i j his hjs]
        exact hI.avoid i (by omega) j (by omega) hc

/-- Column `s < r` (AHM Lemma 3, greedy filling of the initial square). -/
theorem choose_small [Nonempty V] {s : ℕ} {φ : ℕ → ℕ → V} (hI : d.Inv s φ) (hs : s < d.r) :
    ∃ g : ℕ → V, (∀ i < s, d.cell i s → g i ∉ d.row s φ i ∧ g i ∉ d.D s) ∧
      (∀ i < s, ∀ j < s, d.cell i s → d.cell j s → g i = g j → i = j) := by
  let R := (Finset.range s).filter (fun i => d.cell i s)
  let A : ℕ → Finset V := fun i => (d.row s φ i ∪ d.D s)ᶜ
  have hR : R.card + (d.D s).card ≤ d.r - 1 := by
    have hsub : R ⊆ (Finset.range d.r).filter (fun j => d.cell s j) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by omega, d.cell_symm hi.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := d.card_cells (i := s) (s := d.r) hs le_rfl
    omega
  have hA : ∀ i ∈ R, R.card ≤ (A i).card := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hir : i < d.r := by omega
    have h1 := d.card_cells (i := i) (s := d.r) hir le_rfl
    have hrow := d.card_row hI hi.1
    have hsub : insert s ((Finset.range s).filter (fun j => d.cell i j)) ⊆
        (Finset.range d.r).filter (fun j => d.cell i j) := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hj with rfl | hj
      · exact ⟨hs, hi.2⟩
      · exact ⟨by omega, hj.2⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp)] at h2
    have h3 : (A i).card = Fintype.card V - (d.row s φ i ∪ d.D s).card := Finset.card_compl _
    have h4 := Finset.card_union_le (d.row s φ i) (d.D s)
    have h5 := d.two_r
    omega
  obtain ⟨g, hgA, hgi⟩ := exists_sdr_of_card R A hA
  refine ⟨g, ?_, ?_⟩
  · intro i hi hc
    have h := hgA i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc⟩)
    rw [Finset.mem_compl, Finset.mem_union, not_or] at h
    exact h
  · intro i hi j hj hci hcj he
    exact hgi i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hci⟩) j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hcj⟩) he

/-- Column `s ≥ r` (AHM Lemma 2): a matching that uses every tight symbol. -/
theorem choose_big [Nonempty V] {s : ℕ} {φ : ℕ → ℕ → V} (hI : d.Inv s φ) (hs : d.r ≤ s)
    (hsn : s < Fintype.card V + 1) :
    ∃ g : ℕ → V, (∀ i < s, d.cell i s → g i ∉ d.row s φ i ∧ g i ∉ d.D s) ∧
      (∀ i < s, ∀ j < s, d.cell i s → d.cell j s → g i = g j → i = j) ∧
      (∀ x, d.occ s φ x + Fintype.card V + 1 = 2 * s → ∃ i < s, d.cell i s ∧ g i = x) := by
  have hDs : d.D s = ∅ := d.D_out s hs
  have hcell : ∀ i < s, d.cell i s := by
    intro i hi
    refine ⟨by omega, ?_⟩
    cases hb : d.bl i s
    · rfl
    · exact absurd (d.bl_lt i s hb).2 (by omega)
  let A : ℕ → Finset V := fun i => (d.row s φ i)ᶜ
  have hcnt : ∀ x, ((Finset.range s).filter (fun i => x ∈ A i)).card + d.occ s φ x = s := by
    intro x
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range s)
      (fun i => x ∈ d.row s φ i)
    rw [Finset.card_range] at h
    have e : (Finset.range s).filter (fun i => x ∈ A i) =
        (Finset.range s).filter (fun i => ¬ x ∈ d.row s φ i) := by
      ext i
      simp [A]
    rw [e]
    unfold occ
    omega
  obtain ⟨g, hgA, hgi, hgt⟩ := exists_sdr_tight (Finset.range s) A (Fintype.card V + 1 - s)
    (by omega)
    (by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 := d.card_row hI hi
      have h2 := d.card_cells hi hs
      show (d.row s φ i)ᶜ.card = _
      rw [Finset.card_compl]
      omega)
    (by
      intro x
      have h1 := hcnt x
      have h2 := hI.bound hs x
      omega)
    (by rw [Finset.card_range]; omega)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi _
    refine ⟨?_, by rw [hDs]; exact Finset.notMem_empty _⟩
    exact Finset.mem_compl.mp (hgA i (Finset.mem_range.mpr hi))
  · intro i hi j hj _ _ he
    exact hgi i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) he
  · intro x hx
    obtain ⟨i, hi, he⟩ := hgt x (by have := hcnt x; omega)
    exact ⟨i, Finset.mem_range.mp hi, hcell i (Finset.mem_range.mp hi), he⟩

theorem exists_inv [Nonempty V] : ∀ s, s ≤ Fintype.card V + 1 → ∃ φ, d.Inv s φ := by
  intro s
  induction s with
  | zero => intro _; exact ⟨fun _ _ => Classical.arbitrary V, d.inv_zero _⟩
  | succ s ih =>
    intro hs
    obtain ⟨φ, hI⟩ := ih (by omega)
    by_cases hsr : s < d.r
    · obtain ⟨g, hg, hinj⟩ := d.choose_small hI hsr
      exact ⟨_, d.extend hI g hg hinj (fun h => absurd h (by omega))⟩
    · obtain ⟨g, hg, hinj, ht⟩ := d.choose_big hI (by omega) (by omega)
      exact ⟨_, d.extend hI g hg hinj (fun _ => ht)⟩

/-- **AHM Lemmas 2 and 3**: the square of order `card V + 1` can be completed. -/
theorem complete_square [Nonempty V] : ∃ φ : ℕ → ℕ → V,
    (∀ i < Fintype.card V + 1, ∀ j < Fintype.card V + 1, d.cell i j → φ i j = φ j i) ∧
    (∀ i < Fintype.card V + 1, ∀ j < Fintype.card V + 1, ∀ k < Fintype.card V + 1,
      d.cell i j → d.cell i k → φ i j = φ i k → j = k) ∧
    (∀ i < Fintype.card V + 1, ∀ j < Fintype.card V + 1, d.cell i j → φ i j ∉ d.D i) ∧
    (∀ i < Fintype.card V + 1, ∀ x, x ∉ d.D i →
      ∃ j < Fintype.card V + 1, d.cell i j ∧ φ i j = x) := by
  obtain ⟨φ, hI⟩ := d.exists_inv (Fintype.card V + 1) le_rfl
  refine ⟨φ, hI.symm, hI.proper, hI.avoid, ?_⟩
  intro i hi x hx
  have hr : d.r ≤ Fintype.card V + 1 := by have := d.two_r; omega
  have h1 := d.card_row hI hi
  have h2 := d.card_cells hi hr
  have hfull : d.row (Fintype.card V + 1) φ i = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [h1]; omega)
  have hxr : x ∈ d.row (Fintype.card V + 1) φ i := hfull ▸ Finset.mem_univ x
  rcases d.mem_row.mp hxr with h | h
  · exact absurd h hx
  · exact h

end SquareData

end Completion

/-! ## Balanced sequences -/

section Balanced

theorem sum_balanced {k : ℕ} (f : Fin k → ℕ) (m : ℕ) (hm : ∀ i, f i = m ∨ f i = m + 1) :
    ∑ i, f i = k * m + (Finset.univ.filter (fun i => f i = m + 1)).card := by
  have h : ∀ i, f i = m + (if f i = m + 1 then 1 else 0) := by
    intro i
    rcases hm i with h | h <;> simp [h]
  calc ∑ i, f i = ∑ i, (m + (if f i = m + 1 then 1 else 0)) :=
        Finset.sum_congr rfl (fun i _ => h i)
    _ = k * m + ∑ i, (if f i = m + 1 then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    _ = _ := by rw [Finset.card_filter]

theorem balanced_shape {k : ℕ} (hk : 0 < k) (f : Fin k → ℕ) (hf : ∀ i j, f i ≤ f j + 1) :
    ∃ m, (∀ i, f i = m ∨ f i = m + 1) ∧
      (Finset.univ.filter (fun i => f i = m + 1)).card < k := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ f ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨f i0, fun i => ?_, ?_⟩
  · have h1 := hi0 i (Finset.mem_univ _)
    have h2 := hf i i0
    omega
  · calc (Finset.univ.filter (fun i => f i = f i0 + 1)).card
        < (Finset.univ : Finset (Fin k)).card := by
          apply Finset.card_lt_card
          refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
          have := Finset.mem_filter.mp (h (Finset.mem_univ i0))
          omega
      _ = k := by simp

theorem fibre_card {k : ℕ} (f : Fin k → ℕ) (m : ℕ) (hm : ∀ i, f i = m ∨ f i = m + 1) (v : ℕ) :
    (Finset.univ.filter (fun i => f i = v)).card =
      if v = m then k - (Finset.univ.filter (fun i => f i = m + 1)).card
      else if v = m + 1 then (Finset.univ.filter (fun i => f i = m + 1)).card else 0 := by
  split_ifs with h1 h2
  · subst h1
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i => f i = v)
    have e : Finset.univ.filter (fun i => ¬ f i = v) = Finset.univ.filter (fun i => f i = v + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hm i with hi | hi <;> rw [hi] <;> omega
    rw [e, Finset.card_univ, Fintype.card_fin] at h
    omega
  · subst h2
    rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    rcases hm i with h | h <;> omega

/-- Two sequences with spread at most one and equal sums are rearrangements of each other. -/
theorem exists_perm_of_balanced {k : ℕ} (f g : Fin k → ℕ)
    (hf : ∀ i j, f i ≤ f j + 1) (hg : ∀ i j, g i ≤ g j + 1) (hs : ∑ i, f i = ∑ i, g i) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, g (σ i) = f i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Equiv.refl _, fun i => i.elim0⟩
  obtain ⟨a, ha, hac⟩ := balanced_shape hk f hf
  obtain ⟨b, hb, hbc⟩ := balanced_shape hk g hg
  have sa := sum_balanced f a ha
  have sb := sum_balanced g b hb
  have ea : (∑ i, f i) / k = a ∧ (∑ i, f i) % k = (Finset.univ.filter (fun i => f i = a + 1)).card :=
    (Nat.div_mod_unique hk).mpr ⟨by rw [sa]; ring, hac⟩
  have eb : (∑ i, g i) / k = b ∧ (∑ i, g i) % k = (Finset.univ.filter (fun i => g i = b + 1)).card :=
    (Nat.div_mod_unique hk).mpr ⟨by rw [sb]; ring, hbc⟩
  rw [hs] at ea
  have hab : a = b := ea.1.symm.trans eb.1
  have hcnt : (Finset.univ.filter (fun i => f i = a + 1)).card =
      (Finset.univ.filter (fun i => g i = b + 1)).card := ea.2.symm.trans eb.2
  have hfib : ∀ v, Fintype.card {i // f i = v} = Fintype.card {i // g i = v} := by
    intro v
    rw [Fintype.card_subtype, Fintype.card_subtype, fibre_card f a ha v, fibre_card g b hb v,
      hcnt, hab]
  exact ⟨Equiv.ofFiberEquiv (fun v => Fintype.equivOfCardEq (hfib v)),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

end Balanced

/-! ## The colouring of the leave as a PSTS on `V ⊕ Fin h` -/

section ColourPSTS

variable {V : Type u} [Fintype V] [DecidableEq V] {h : ℕ}

/-- The old side of `V ⊕ Fin h`. -/
def Ucol (V : Type u) (h : ℕ) [Fintype V] : Finset (V ⊕ Fin h) :=
  Finset.univ.filter (fun y => y.isLeft = true)

theorem inl_mem_Ucol {x : V} : (Sum.inl x : V ⊕ Fin h) ∈ Ucol V h := by simp [Ucol]

theorem inr_not_mem_Ucol {c : Fin h} : (Sum.inr c : V ⊕ Fin h) ∉ Ucol V h := by simp [Ucol]

variable (L : SimpleGraph V) [DecidableRel L.Adj] (κ : L.lineGraph.Coloring (Fin h))

/-- The block `{x, y, c}` of an edge `xy` of colour `c`. -/
noncomputable def cblk (e : L.edgeSet) : Finset (V ⊕ Fin h) := by
  classical
  exact Finset.univ.filter (fun y => Sum.elim (fun x => x ∈ (e : Sym2 V)) (fun c => c = κ e) y)

theorem mem_cblk_inl {e : L.edgeSet} {x : V} :
    (Sum.inl x : V ⊕ Fin h) ∈ cblk L κ e ↔ x ∈ (e : Sym2 V) := by
  classical
  simp [cblk]

theorem mem_cblk_inr {e : L.edgeSet} {c : Fin h} :
    (Sum.inr c : V ⊕ Fin h) ∈ cblk L κ e ↔ c = κ e := by
  classical
  simp [cblk]

theorem cblk_eq {a b : V} (hab : L.Adj a b) :
    cblk L κ ⟨s(a, b), L.mem_edgeSet.mpr hab⟩ =
      {Sum.inl a, Sum.inl b, Sum.inr (κ ⟨s(a, b), L.mem_edgeSet.mpr hab⟩)} := by
  ext y
  cases y with
  | inl x =>
    rw [mem_cblk_inl]
    simp [Sym2.mem_iff]
  | inr c =>
    rw [mem_cblk_inr]
    simp

theorem cblk_card (e : L.edgeSet) : (cblk L κ e).card = 3 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    have hab : L.Adj a b := L.mem_edgeSet.mp he
    rw [cblk_eq L κ hab]
    have hne : a ≠ b := L.ne_of_adj hab
    simp [hne]

/-- The PSTS of the colouring. -/
noncomputable def C0 : PSTS (V ⊕ Fin h) where
  blocks := Finset.univ.image (cblk L κ)
  triple := by
    intro t ht
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ht
    exact cblk_card L κ e
  pair_unique := by
    intro s t p q hs ht hpq hps hqs hpt hqt
    obtain ⟨e1, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨e2, -, rfl⟩ := Finset.mem_image.mp ht
    suffices e1 = e2 by rw [this]
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        have hab : a ≠ b := fun h => hpq (by rw [h])
        rw [mem_cblk_inl] at hps hqs hpt hqt
        apply Subtype.ext
        rw [(Sym2.mem_and_mem_iff hab).mp ⟨hps, hqs⟩, (Sym2.mem_and_mem_iff hab).mp ⟨hpt, hqt⟩]
      | inr c =>
        rw [mem_cblk_inl] at hps hpt
        rw [mem_cblk_inr] at hqs hqt
        by_contra hne
        exact κ.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, a, hps, hpt⟩)
          (hqs.symm.trans hqt)
    | inr c =>
      cases q with
      | inl b =>
        rw [mem_cblk_inl] at hqs hqt
        rw [mem_cblk_inr] at hps hpt
        by_contra hne
        exact κ.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, b, hqs, hqt⟩)
          (hps.symm.trans hpt)
      | inr c' =>
        rw [mem_cblk_inr] at hps hqs
        exact (hpq (by rw [hps, hqs])).elim

theorem C0_cov_inl {a b : V} (hab : a ≠ b) :
    (C0 L κ).Covered (Sum.inl a) (Sum.inl b) ↔ L.Adj a b := by
  constructor
  · rintro ⟨t, ht, ha, hb⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ht
    rw [mem_cblk_inl] at ha hb
    have he := (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩
    rw [← L.mem_edgeSet, ← he]
    exact e.2
  · intro hadj
    exact ⟨_, Finset.mem_image.mpr ⟨⟨s(a, b), L.mem_edgeSet.mpr hadj⟩, Finset.mem_univ _, rfl⟩,
      (mem_cblk_inl L κ).mpr (Sym2.mem_mk_left a b),
      (mem_cblk_inl L κ).mpr (Sym2.mem_mk_right a b)⟩

theorem C0_card : (C0 L κ).blocks.card = edgeCount L := by
  have hinj : Function.Injective (cblk L κ) := by
    intro e1 e2 he
    apply Subtype.ext
    apply Sym2.ext
    intro x
    rw [← mem_cblk_inl L κ (e := e1), ← mem_cblk_inl L κ (e := e2), he]
  change (Finset.univ.image (cblk L κ)).card = _
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, edgeCount_eq_natCard,
    Nat.card_eq_fintype_card]

theorem C0_type (e : L.edgeSet) : PSTS.blockType (Ucol V h) (cblk L κ e) = 2 := by
  rw [blockType_eq_filter]
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    have hab : L.Adj a b := L.mem_edgeSet.mp he
    rw [cblk_eq L κ hab]
    have hf : ({Sum.inl a, Sum.inl b, Sum.inr (κ ⟨s(a, b), L.mem_edgeSet.mpr hab⟩)} :
        Finset (V ⊕ Fin h)).filter (· ∈ Ucol V h) = {Sum.inl a, Sum.inl b} := by
      ext y
      cases y <;> simp [Ucol]
    rw [hf]
    simp [L.ne_of_adj hab]

variable {L κ} {C : PSTS (V ⊕ Fin h)}

theorem C_cov_inl (hrep : Repacking (Ucol V h) (C0 L κ) C) {a b : V} (hab : a ≠ b) :
    C.Covered (Sum.inl a) (Sum.inl b) ↔ L.Adj a b := by
  have h1 := hrep.leave_inside (inl_mem_Ucol (x := a)) (inl_mem_Ucol (x := b))
  rw [PSTS.leave_adj, PSTS.leave_adj] at h1
  have hne : (Sum.inl a : V ⊕ Fin h) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
  rw [← C0_cov_inl L κ hab]
  tauto

theorem C_type (hrep : Repacking (Ucol V h) (C0 L κ) C) :
    ∀ t ∈ C.blocks, (t.filter (· ∈ Ucol V h)).card = 2 := by
  have hall0 : (C0 L κ).blocksOfType (Ucol V h) 2 = (C0 L κ).blocks := by
    apply Finset.Subset.antisymm
    · intro t ht
      exact (PSTS.mem_blocksOfType.mp ht).1
    · intro t ht
      refine PSTS.mem_blocksOfType.mpr ⟨ht, ?_⟩
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ht
      exact C0_type L κ e
  have hc := hrep.card_block_type 2
  rw [hall0, ← hrep.card_blocks] at hc
  have heq : C.blocksOfType (Ucol V h) 2 = C.blocks :=
    Finset.eq_of_subset_of_card_le (fun t ht => (PSTS.mem_blocksOfType.mp ht).1) hc.ge
  intro t ht
  rw [← heq] at ht
  rw [← blockType_eq_filter]
  exact (PSTS.mem_blocksOfType.mp ht).2

theorem C_not_cov_inr (hrep : Repacking (Ucol V h) (C0 L κ) C) {c d : Fin h} (hcd : c ≠ d) :
    ¬ C.Covered (Sum.inr c) (Sum.inr d) := by
  rintro ⟨t, ht, hc, hd⟩
  have h2 := C_type hrep t ht
  have h3 := C.triple ht
  have hsplit := Finset.card_filter_add_card_filter_not (s := t) (fun y => y ∈ Ucol V h)
  have hsub : ({Sum.inr c, Sum.inr d} : Finset (V ⊕ Fin h)) ⊆
      t.filter (fun y => ¬ y ∈ Ucol V h) := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hc, inr_not_mem_Ucol⟩
    · exact Finset.mem_filter.mpr ⟨hd, inr_not_mem_Ucol⟩
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_pair_eq_two_iff.mpr (fun e => hcd (Sum.inr_injective e))] at h4
  omega

theorem C_sum (hrep : Repacking (Ucol V h) (C0 L κ) C) :
    ∑ c : Fin h, (C.through (Sum.inr c)).card = edgeCount L := by
  have hone : ∀ t ∈ C.blocks, (Finset.univ.filter (fun c : Fin h => Sum.inr c ∈ t)).card = 1 := by
    intro t ht
    have h2 := C_type hrep t ht
    have h3 := C.triple ht
    have hsplit := Finset.card_filter_add_card_filter_not (s := t) (fun y => y ∈ Ucol V h)
    have himg : (Finset.univ.filter (fun c : Fin h => Sum.inr c ∈ t)).image Sum.inr =
        t.filter (fun y => ¬ y ∈ Ucol V h) := by
      ext y
      cases y with
      | inl x => simp [Ucol]
      | inr c => simp [Ucol]
    rw [← Finset.card_image_of_injective _
      (Sum.inr_injective : Function.Injective (Sum.inr : Fin h → V ⊕ Fin h)), himg]
    omega
  calc ∑ c : Fin h, (C.through (Sum.inr c)).card
      = ∑ c : Fin h, ∑ t ∈ C.blocks, (if Sum.inr c ∈ t then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← Finset.card_filter]
        congr 1
        ext t
        simp
    _ = ∑ t ∈ C.blocks, ∑ c : Fin h, (if Sum.inr c ∈ t then 1 else 0) := Finset.sum_comm
    _ = ∑ t ∈ C.blocks, 1 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.card_filter]
        exact hone t ht
    _ = C.blocks.card := by simp
    _ = (C0 L κ).blocks.card := hrep.card_blocks
    _ = edgeCount L := C0_card L κ

/-- Old points met by an edge of colour `c`. -/
noncomputable def Dc (C : PSTS (V ⊕ Fin h)) (c : Fin h) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => C.Covered (Sum.inl x) (Sum.inr c))

theorem mem_Dc {C : PSTS (V ⊕ Fin h)} {c : Fin h} {x : V} :
    x ∈ Dc C c ↔ C.Covered (Sum.inl x) (Sum.inr c) := by
  classical
  simp [Dc]

theorem C_Dc_card (hrep : Repacking (Ucol V h) (C0 L κ) C) (c : Fin h) :
    (Dc C c).card = 2 * (C.through (Sum.inr c)).card := by
  rw [← card_used_eq]
  have e : neighborsWithin C.used Finset.univ (Sum.inr c) = (Dc C c).image Sum.inl := by
    ext y
    rw [mem_neighborsWithin, Finset.mem_image, PSTS.used_adj]
    cases y with
    | inl x =>
      constructor
      · rintro ⟨-, -, hcov⟩
        exact ⟨x, mem_Dc.mpr ((C.covered_comm _ _).mp hcov), rfl⟩
      · rintro ⟨a, ha, he⟩
        obtain rfl := Sum.inl_injective he
        exact ⟨Finset.mem_univ _, Sum.inr_ne_inl, (C.covered_comm _ _).mp (mem_Dc.mp ha)⟩
    | inr d =>
      constructor
      · rintro ⟨-, hne, hcov⟩
        exact absurd hcov (C_not_cov_inr hrep (fun e => hne (by rw [e])))
      · rintro ⟨a, -, he⟩
        exact absurd he Sum.inl_ne_inr
  rw [e, Finset.card_image_of_injective _ Sum.inl_injective]

theorem C_cols (hrep : Repacking (Ucol V h) (C0 L κ) C) (x : V) :
    (Finset.univ.filter (fun c : Fin h => x ∈ Dc C c)).card + degree L x =
      2 * (C.through (Sum.inl x)).card := by
  rw [← card_used_eq]
  have e : neighborsWithin C.used Finset.univ (Sum.inl x) =
      (neighborsWithin L Finset.univ x).image Sum.inl ∪
        (Finset.univ.filter (fun c : Fin h => x ∈ Dc C c)).image Sum.inr := by
    ext y
    rw [mem_neighborsWithin, Finset.mem_union, Finset.mem_image, Finset.mem_image, PSTS.used_adj]
    cases y with
    | inl z =>
      constructor
      · rintro ⟨-, hne, hcov⟩
        have hxz : x ≠ z := fun h => hne (by rw [h])
        exact Or.inl ⟨z, mem_neighborsWithin.mpr ⟨Finset.mem_univ _, (C_cov_inl hrep hxz).mp hcov⟩,
          rfl⟩
      · rintro (⟨w, hw, he⟩ | ⟨c, -, he⟩)
        · obtain rfl := Sum.inl_injective he
          have hadj := (mem_neighborsWithin.mp hw).2
          exact ⟨Finset.mem_univ _, fun h => L.ne_of_adj hadj (Sum.inl_injective h),
            (C_cov_inl hrep (L.ne_of_adj hadj)).mpr hadj⟩
        · exact absurd he Sum.inr_ne_inl
    | inr c =>
      constructor
      · rintro ⟨-, -, hcov⟩
        exact Or.inr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_Dc.mpr hcov⟩, rfl⟩
      · rintro (⟨w, -, he⟩ | ⟨c', hc', he⟩)
        · exact absurd he Sum.inl_ne_inr
        · obtain rfl := Sum.inr_injective he
          exact ⟨Finset.mem_univ _, Sum.inl_ne_inr, mem_Dc.mp (Finset.mem_filter.mp hc').2⟩
  have hdisj : Disjoint ((neighborsWithin L Finset.univ x).image Sum.inl)
      ((Finset.univ.filter (fun c : Fin h => x ∈ Dc C c)).image (Sum.inr : Fin h → V ⊕ Fin h)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
    exact Sum.inr_ne_inl he
  rw [e, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  unfold Graph.degree
  omega

end ColourPSTS

/-! ## Square data from the colouring and the equitable PSTS -/

section Data

variable {V : Type u} [Fintype V] [DecidableEq V] {h : ℕ}

/-- Blocked cells: pairs covered by `P` (both below `h`). -/
noncomputable def blN (P : PSTS (Fin h)) (i j : ℕ) : Bool := by
  classical
  exact if hi : i < h then
    (if hj : j < h then decide (i ≠ j ∧ P.Covered ⟨i, hi⟩ ⟨j, hj⟩) else false) else false

theorem blN_true {P : PSTS (Fin h)} {i j : ℕ} :
    blN P i j = true ↔ ∃ (hi : i < h) (hj : j < h), i ≠ j ∧ P.Covered ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  unfold blN
  constructor
  · intro hb
    by_cases hi : i < h
    · by_cases hj : j < h
      · rw [dif_pos hi, dif_pos hj] at hb
        exact ⟨hi, hj, of_decide_eq_true hb⟩
      · rw [dif_pos hi, dif_neg hj] at hb
        exact absurd hb (by decide)
    · rw [dif_neg hi] at hb
      exact absurd hb (by decide)
  · rintro ⟨hi, hj, hh⟩
    rw [dif_pos hi, dif_pos hj]
    exact decide_eq_true hh

theorem blN_symm (P : PSTS (Fin h)) (i j : ℕ) : blN P i j = blN P j i := by
  rw [Bool.eq_iff_iff, blN_true, blN_true]
  constructor
  · rintro ⟨hi, hj, hne, hc⟩
    exact ⟨hj, hi, hne.symm, (P.covered_comm _ _).mp hc⟩
  · rintro ⟨hj, hi, hne, hc⟩
    exact ⟨hi, hj, hne.symm, (P.covered_comm _ _).mp hc⟩

theorem blN_irrefl (P : PSTS (Fin h)) (i : ℕ) : blN P i i = false := by
  cases hb : blN P i i
  · rfl
  · obtain ⟨_, _, hne, _⟩ := blN_true.mp hb
    exact absurd rfl hne

theorem blN_lt {P : PSTS (Fin h)} {i j : ℕ} (hb : blN P i j = true) : i < h ∧ j < h := by
  obtain ⟨hi, hj, _⟩ := blN_true.mp hb
  exact ⟨hi, hj⟩

/-- Diagonal sets: `Dc` below `h`, empty above. -/
noncomputable def DN (C : PSTS (V ⊕ Fin h)) (i : ℕ) : Finset V :=
  if hi : i < h then Dc C ⟨i, hi⟩ else ∅

theorem mem_DN {C : PSTS (V ⊕ Fin h)} {i : ℕ} {x : V} :
    x ∈ DN C i ↔ ∃ hi : i < h, x ∈ Dc C ⟨i, hi⟩ := by
  unfold DN
  by_cases hi : i < h
  · rw [dif_pos hi]
    exact ⟨fun hx => ⟨hi, hx⟩, fun ⟨_, hx⟩ => hx⟩
  · rw [dif_neg hi]
    exact ⟨fun hx => absurd hx (Finset.notMem_empty x), fun ⟨hi', _⟩ => absurd hi' hi⟩

theorem DN_out {C : PSTS (V ⊕ Fin h)} {i : ℕ} (hi : h ≤ i) : DN C i = ∅ := by
  unfold DN
  rw [dif_neg (by omega)]

theorem card_blN (P : PSTS (Fin h)) (C : PSTS (V ⊕ Fin h))
    (hthr : ∀ c, (P.through c).card = (C.through (Sum.inr c)).card)
    (hD : ∀ c, (Dc C c).card = 2 * (C.through (Sum.inr c)).card) (i : ℕ) (hi : i < h) :
    ((Finset.range h).filter (fun j => blN P i j = true)).card = (DN C i).card := by
  have e : (Finset.range h).filter (fun j => blN P i j = true) =
      (neighborsWithin P.used Finset.univ ⟨i, hi⟩).image Fin.val := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image, blN_true]
    constructor
    · rintro ⟨_, hi', hj', hne, hc⟩
      exact ⟨⟨j, hj'⟩, mem_neighborsWithin.mpr ⟨Finset.mem_univ _,
        (PSTS.used_adj _ _ _).mpr ⟨fun e => hne (congrArg Fin.val e), hc⟩⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, hmem, rfl⟩
      have hadj := (PSTS.used_adj _ _ _).mp (mem_neighborsWithin.mp hmem).2
      exact ⟨hk, hi, hk, fun e => hadj.1 (Fin.ext e), hadj.2⟩
  rw [e, Finset.card_image_of_injective _ Fin.val_injective, card_used_eq, hthr, ← hD]
  unfold DN
  rw [dif_pos hi]

theorem parity_DN (C : PSTS (V ⊕ Fin h)) (L : SimpleGraph V)
    (hcols : ∀ x, (Finset.univ.filter (fun c : Fin h => x ∈ Dc C c)).card + degree L x =
      2 * (C.through (Sum.inl x)).card)
    (hpar : ∀ x, degree L x % 2 = (Fintype.card V - 1) % 2) (hn : 1 ≤ Fintype.card V) (x : V) :
    ((Finset.range h).filter (fun i => x ∈ DN C i)).card % 2 = (Fintype.card V + 1) % 2 := by
  have e : (Finset.range h).filter (fun i => x ∈ DN C i) =
      (Finset.univ.filter (fun c : Fin h => x ∈ Dc C c)).image Fin.val := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image, mem_DN]
    constructor
    · rintro ⟨_, hi', hx⟩
      exact ⟨⟨i, hi'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, hmem, rfl⟩
      exact ⟨hk, hk, (Finset.mem_filter.mp hmem).2⟩
  rw [e, Finset.card_image_of_injective _ Fin.val_injective]
  have h1 := hcols x
  have h2 := hpar x
  omega

end Data

/-! ## Mixed triples `{i, j, φ i j}` -/

section Mixed

variable {V : Type u} [DecidableEq V] {m : ℕ}

/-- The block of cell `(i, j)`. -/
def mblk (φ : Fin m → Fin m → V) (i j : Fin m) : Finset (V ⊕ Fin m) :=
  {Sum.inr i, Sum.inr j, Sum.inl (φ i j)}

theorem mem_mblk {φ : Fin m → Fin m → V} {i j : Fin m} {y : V ⊕ Fin m} :
    y ∈ mblk φ i j ↔ y = Sum.inr i ∨ y = Sum.inr j ∨ y = Sum.inl (φ i j) := by
  simp [mblk]

/-- A symmetric proper filling of the cells. -/
structure MixedHyp (cell : Fin m → Fin m → Prop) (φ : Fin m → Fin m → V) : Prop where
  ne : ∀ i j, cell i j → i ≠ j
  symm : ∀ i j, cell i j → cell j i
  φsymm : ∀ i j, cell i j → φ i j = φ j i
  proper : ∀ i j k, cell i j → cell i k → φ i j = φ i k → j = k

variable {cell : Fin m → Fin m → Prop} [DecidableRel cell] {φ : Fin m → Fin m → V}

def mixedBlocks (cell : Fin m → Fin m → Prop) [DecidableRel cell] (φ : Fin m → Fin m → V) :
    Finset (Finset (V ⊕ Fin m)) :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => cell p.1 p.2)).image
    (fun p => mblk φ p.1 p.2)

theorem mem_mixedBlocks {t : Finset (V ⊕ Fin m)} :
    t ∈ mixedBlocks cell φ ↔ ∃ i j, cell i j ∧ t = mblk φ i j := by
  unfold mixedBlocks
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    exact ⟨i, j, (Finset.mem_filter.mp hp).2, rfl⟩
  · rintro ⟨i, j, hc, rfl⟩
    exact ⟨⟨i, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩

theorem mblk_comm (H : MixedHyp cell φ) {i j : Fin m} (hc : cell i j) :
    mblk φ j i = mblk φ i j := by
  unfold mblk
  rw [H.φsymm j i (H.symm i j hc), Finset.insert_comm]

theorem mixed_normal (H : MixedHyp cell φ) {t : Finset (V ⊕ Fin m)} (ht : t ∈ mixedBlocks cell φ)
    {i : Fin m} (hi : Sum.inr i ∈ t) : ∃ j, cell i j ∧ t = mblk φ i j := by
  obtain ⟨a, b, hc, rfl⟩ := mem_mixedBlocks.mp ht
  rcases mem_mblk.mp hi with h | h | h
  · obtain rfl := Sum.inr_injective h
    exact ⟨b, hc, rfl⟩
  · obtain rfl := Sum.inr_injective h
    exact ⟨a, H.symm _ _ hc, (mblk_comm H hc).symm⟩
  · exact absurd h Sum.inr_ne_inl

/-- The mixed triples form a PSTS. -/
def mixed (H : MixedHyp cell φ) : PSTS (V ⊕ Fin m) where
  blocks := mixedBlocks cell φ
  triple := by
    intro t ht
    obtain ⟨i, j, hc, rfl⟩ := mem_mixedBlocks.mp ht
    have hne := H.ne i j hc
    simp [mblk, hne]
  pair_unique := by
    intro s t x y hs ht hxy hxs hys hxt hyt
    have key : ∀ (i : Fin m) (z : V ⊕ Fin m), z ≠ Sum.inr i → Sum.inr i ∈ s → z ∈ s →
        Sum.inr i ∈ t → z ∈ t → s = t := by
      intro i z hz his hzs hit hzt
      obtain ⟨j1, hc1, rfl⟩ := mixed_normal H hs his
      obtain ⟨j2, hc2, rfl⟩ := mixed_normal H ht hit
      rw [mem_mblk] at hzs hzt
      have hj : j1 = j2 := by
        rcases hzs with h1 | h1 | h1
        · exact absurd h1 hz
        · rcases hzt with h2 | h2 | h2
          · exact absurd h2 hz
          · exact Sum.inr_injective (h1.symm.trans h2)
          · exact absurd (h1.symm.trans h2) Sum.inr_ne_inl
        · rcases hzt with h2 | h2 | h2
          · exact absurd h2 hz
          · exact absurd (h1.symm.trans h2) Sum.inl_ne_inr
          · exact H.proper i j1 j2 hc1 hc2 (Sum.inl_injective (h1.symm.trans h2))
      rw [hj]
    cases x with
    | inr i => exact key i y (fun e => hxy e.symm) hxs hys hxt hyt
    | inl a =>
      cases y with
      | inr i => exact key i (Sum.inl a) Sum.inl_ne_inr hys hxs hyt hxt
      | inl b =>
        exfalso
        obtain ⟨i, j, -, rfl⟩ := mem_mixedBlocks.mp hs
        rw [mem_mblk] at hxs hys
        have ha : a = φ i j := by
          rcases hxs with e | e | e
          · exact absurd e Sum.inl_ne_inr
          · exact absurd e Sum.inl_ne_inr
          · exact Sum.inl_injective e
        have hb : b = φ i j := by
          rcases hys with e | e | e
          · exact absurd e Sum.inl_ne_inr
          · exact absurd e Sum.inl_ne_inr
          · exact Sum.inl_injective e
        exact hxy (by rw [ha, hb])

theorem mixed_cov_inr (H : MixedHyp cell φ) {i j : Fin m} (hij : i ≠ j) :
    (mixed H).Covered (Sum.inr i) (Sum.inr j) ↔ cell i j := by
  constructor
  · rintro ⟨t, ht, hi, hj⟩
    obtain ⟨k, hc, rfl⟩ := mixed_normal H ht hi
    rcases mem_mblk.mp hj with h | h | h
    · exact absurd (Sum.inr_injective h).symm hij
    · rw [Sum.inr_injective h]
      exact hc
    · exact absurd h Sum.inr_ne_inl
  · intro hc
    exact ⟨mblk φ i j, mem_mixedBlocks.mpr ⟨i, j, hc, rfl⟩, mem_mblk.mpr (Or.inl rfl),
      mem_mblk.mpr (Or.inr (Or.inl rfl))⟩

theorem mixed_cov_inl_inr (H : MixedHyp cell φ) {a : V} {i : Fin m} :
    (mixed H).Covered (Sum.inl a) (Sum.inr i) ↔ ∃ j, cell i j ∧ φ i j = a := by
  constructor
  · rintro ⟨t, ht, ha, hi⟩
    obtain ⟨j, hc, rfl⟩ := mixed_normal H ht hi
    rcases mem_mblk.mp ha with h | h | h
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨j, hc, (Sum.inl_injective h).symm⟩
  · rintro ⟨j, hc, rfl⟩
    exact ⟨mblk φ i j, mem_mixedBlocks.mpr ⟨i, j, hc, rfl⟩,
      mem_mblk.mpr (Or.inr (Or.inr rfl)), mem_mblk.mpr (Or.inl rfl)⟩

theorem mixed_not_cov_inl (H : MixedHyp cell φ) {a b : V} (hab : a ≠ b) :
    ¬ (mixed H).Covered (Sum.inl a) (Sum.inl b) := by
  rintro ⟨t, ht, ha, hb⟩
  obtain ⟨i, j, -, rfl⟩ := mem_mixedBlocks.mp ht
  rcases mem_mblk.mp ha with e | e | e
  · exact Sum.inl_ne_inr e
  · exact Sum.inl_ne_inr e
  rcases mem_mblk.mp hb with f | f | f
  · exact Sum.inl_ne_inr f
  · exact Sum.inl_ne_inr f
  exact hab ((Sum.inl_injective e).trans (Sum.inl_injective f).symm)

end Mixed

/-! ## Assembly (AHM Lemma 1, sufficiency) -/

section Assembly

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem assemble (A : PSTS V) {h : ℕ} (hhm : h ≤ Fintype.card V + 1)
    (C : PSTS (V ⊕ Fin h)) (P : PSTS (Fin h)) (d : SquareData V)
    (hdD : ∀ i, d.D i = DN C i) (hdbl : ∀ i j, d.bl i j = blN P i j)
    (hCinl : ∀ a b, a ≠ b → (C.Covered (Sum.inl a) (Sum.inl b) ↔ A.leave.Adj a b))
    (hCinr : ∀ c c' : Fin h, c ≠ c' → ¬ C.Covered (Sum.inr c) (Sum.inr c'))
    (φ : ℕ → ℕ → V)
    (hsym : ∀ i < Fintype.card V + 1, ∀ j < Fintype.card V + 1, d.cell i j → φ i j = φ j i)
    (hprop : ∀ i < Fintype.card V + 1, ∀ j < Fintype.card V + 1, ∀ k < Fintype.card V + 1,
      d.cell i j → d.cell i k → φ i j = φ i k → j = k)
    (havoid : ∀ i < Fintype.card V + 1, ∀ j < Fintype.card V + 1, d.cell i j → φ i j ∉ d.D i)
    (hcomp : ∀ i < Fintype.card V + 1, ∀ x, x ∉ d.D i →
      ∃ j < Fintype.card V + 1, d.cell i j ∧ φ i j = x) :
    A.EmbedsCompletelyAt (Fintype.card V + 1) := by
  classical
  set n := Fintype.card V with hn
  let cellF : Fin (n + 1) → Fin (n + 1) → Prop := fun i j => d.cell i.val j.val
  let φF : Fin (n + 1) → Fin (n + 1) → V := fun i j => φ i.val j.val
  have H : MixedHyp cellF φF :=
    { ne := fun i j hc e => hc.1 (congrArg Fin.val e)
      symm := fun i j hc => d.cell_symm hc
      φsymm := fun i j hc => hsym i.val i.isLt j.val j.isLt hc
      proper := fun i j k hj hk e => Fin.ext (hprop i.val i.isLt j.val j.isLt k.val k.isLt hj hk e) }
  let M := mixed H
  let eA : V ↪ V ⊕ Fin (n + 1) := Function.Embedding.inl
  let eC : V ⊕ Fin h ↪ V ⊕ Fin (n + 1) :=
    Function.Embedding.sumMap (Function.Embedding.refl V) (Fin.castLEEmb hhm)
  let eP : Fin h ↪ V ⊕ Fin (n + 1) := (Fin.castLEEmb hhm).trans Function.Embedding.inr
  have eA_app : ∀ a, eA a = Sum.inl a := fun _ => rfl
  have eC_inl : ∀ a, eC (Sum.inl a) = Sum.inl a := fun _ => rfl
  have eC_inr : ∀ c, eC (Sum.inr c) = Sum.inr (Fin.castLE hhm c) := fun _ => rfl
  have eP_app : ∀ c, eP c = Sum.inr (Fin.castLE hhm c) := fun _ => rfl
  let A' := mapPSTS A eA
  let C' := mapPSTS C eC
  let P' := mapPSTS P eP
  -- shapes of the coverings
  have hA'form : ∀ p q, A'.Covered p q → ∃ a b, p = Sum.inl a ∧ q = Sum.inl b ∧ A.Covered a b := by
    intro p q hpq
    obtain ⟨a, b, hp, hq, hab⟩ := covered_map_range hpq
    exact ⟨a, b, hp.trans (eA_app a), hq.trans (eA_app b), hab⟩
  have hC'inl : ∀ a b, C'.Covered (Sum.inl a) (Sum.inl b) ↔ C.Covered (Sum.inl a) (Sum.inl b) := by
    intro a b
    have := covered_mapPSTS_iff (B := C) (f := eC) (x := Sum.inl a) (y := Sum.inl b)
    rw [eC_inl, eC_inl] at this
    exact this
  have hC'inr : ∀ i j : Fin (n + 1), i ≠ j → ¬ C'.Covered (Sum.inr i) (Sum.inr j) := by
    intro i j hij hcov
    obtain ⟨p, q, hp, hq, hpq⟩ := covered_map_range hcov
    cases p with
    | inl a => rw [eC_inl] at hp; exact Sum.inr_ne_inl hp
    | inr c =>
      cases q with
      | inl b => rw [eC_inl] at hq; exact Sum.inr_ne_inl hq
      | inr c' =>
        rw [eC_inr] at hp hq
        have hcc : c ≠ c' := by
          intro e
          apply hij
          rw [Sum.inr_injective hp, Sum.inr_injective hq, e]
        exact hCinr c c' hcc hpq
  have hC'mix : ∀ a (i : Fin (n + 1)), C'.Covered (Sum.inl a) (Sum.inr i) →
      ∃ c : Fin h, i.val = c.val ∧ C.Covered (Sum.inl a) (Sum.inr c) := by
    intro a i hcov
    obtain ⟨p, q, hp, hq, hpq⟩ := covered_map_range hcov
    cases p with
    | inr c => rw [eC_inr] at hp; exact absurd hp Sum.inl_ne_inr
    | inl a' =>
      rw [eC_inl] at hp
      obtain rfl := Sum.inl_injective hp
      cases q with
      | inl b => rw [eC_inl] at hq; exact absurd hq Sum.inr_ne_inl
      | inr c =>
        rw [eC_inr] at hq
        refine ⟨c, ?_, hpq⟩
        rw [Sum.inr_injective hq]
        rfl
  have hP'form : ∀ p q, P'.Covered p q → ∃ c c' : Fin h,
      p = Sum.inr (Fin.castLE hhm c) ∧ q = Sum.inr (Fin.castLE hhm c') ∧ P.Covered c c' := by
    intro p q hpq
    obtain ⟨c, c', hp, hq, hcc⟩ := covered_map_range hpq
    exact ⟨c, c', hp.trans (eP_app c), hq.trans (eP_app c'), hcc⟩
  have hP'cov : ∀ c c' : Fin h, P.Covered c c' →
      P'.Covered (Sum.inr (Fin.castLE hhm c)) (Sum.inr (Fin.castLE hhm c')) := by
    intro c c' hcc
    have := (covered_mapPSTS_iff (B := P) (f := eP) (x := c) (y := c')).mpr hcc
    rw [eP_app, eP_app] at this
    exact this
  -- the unions
  have h1 : ∀ x y, x ≠ y → A'.Covered x y → C'.Covered x y → False := by
    intro x y hxy hA hC
    obtain ⟨a, b, rfl, rfl, hab⟩ := hA'form x y hA
    have hne : a ≠ b := fun e => hxy (by rw [e])
    have hL := (hCinl a b hne).mp ((hC'inl a b).mp hC)
    exact ((PSTS.leave_adj _ _ _).mp hL).2 hab
  let T1 := unionPSTS A' C' h1
  have h2 : ∀ x y, x ≠ y → T1.Covered x y → P'.Covered x y → False := by
    intro x y hxy hT hP
    obtain ⟨c, c', rfl, rfl, -⟩ := hP'form x y hP
    rcases covered_unionPSTS.mp hT with hA | hC
    · obtain ⟨a, b, he, -, -⟩ := hA'form _ _ hA
      exact Sum.inr_ne_inl he
    · exact hC'inr _ _ (fun e => hxy (by rw [e])) hC
  let T2 := unionPSTS T1 P' h2
  have hT2 : ∀ {x y}, T2.Covered x y → A'.Covered x y ∨ C'.Covered x y ∨ P'.Covered x y := by
    intro x y hT
    rcases covered_unionPSTS.mp hT with hT1 | hP
    · rcases covered_unionPSTS.mp hT1 with hA | hC
      · exact Or.inl hA
      · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr hP)
  have hmix : ∀ a (i : Fin (n + 1)), T2.Covered (Sum.inl a) (Sum.inr i) →
      M.Covered (Sum.inl a) (Sum.inr i) → False := by
    intro a i hT hM
    obtain ⟨j, hc, hφ⟩ := (mixed_cov_inl_inr H).mp hM
    rcases hT2 hT with hA | hC | hP
    · obtain ⟨_, _, _, he, _⟩ := hA'form _ _ hA
      exact Sum.inr_ne_inl he
    · obtain ⟨c, hic, hcov⟩ := hC'mix a i hC
      have hk : i.val < h := hic ▸ c.isLt
      have hcc : (⟨i.val, hk⟩ : Fin h) = c := Fin.ext hic
      have hD : a ∈ d.D i.val := by
        rw [hdD]
        exact mem_DN.mpr ⟨hk, by rw [hcc]; exact mem_Dc.mpr hcov⟩
      have hφ' : φ i.val j.val = a := hφ
      exact havoid i.val i.isLt j.val j.isLt hc (by rw [hφ']; exact hD)
    · obtain ⟨_, _, he, _, _⟩ := hP'form _ _ hP
      exact Sum.inl_ne_inr he
  have h3 : ∀ x y, x ≠ y → T2.Covered x y → M.Covered x y → False := by
    intro x y hxy hT hM
    cases x with
    | inl a =>
      cases y with
      | inl b => exact mixed_not_cov_inl H (fun e => hxy (by rw [e])) hM
      | inr i => exact hmix a i hT hM
    | inr i =>
      cases y with
      | inl a => exact hmix a i ((T2.covered_comm _ _).mp hT) ((M.covered_comm _ _).mp hM)
      | inr j =>
        have hij : i ≠ j := fun e => hxy (by rw [e])
        have hc := (mixed_cov_inr H hij).mp hM
        rcases hT2 hT with hA | hC | hP
        · obtain ⟨_, _, he, _, _⟩ := hA'form _ _ hA
          exact Sum.inr_ne_inl he
        · exact hC'inr i j hij hC
        · obtain ⟨c, c', hi, hj, hcov⟩ := hP'form _ _ hP
          have hiv : i.val = c.val := by rw [Sum.inr_injective hi]; rfl
          have hjv : j.val = c'.val := by rw [Sum.inr_injective hj]; rfl
          have hcc : c ≠ c' := by
            intro e
            apply hij
            apply Fin.ext
            rw [hiv, hjv, e]
          have hb : d.bl i.val j.val = true := by
            rw [hdbl, blN_true]
            refine ⟨hiv ▸ c.isLt, hjv ▸ c'.isLt, fun e => hcc (Fin.ext (hiv ▸ hjv ▸ e)), ?_⟩
            have e1 : (⟨i.val, hiv ▸ c.isLt⟩ : Fin h) = c := Fin.ext hiv
            have e2 : (⟨j.val, hjv ▸ c'.isLt⟩ : Fin h) = c' := Fin.ext hjv
            rw [e1, e2]
            exact hcov
          rw [hc.2] at hb
          exact absurd hb (by decide)
  let T := unionPSTS T2 M h3
  -- completeness
  have fromT2 : ∀ {x y}, T2.Covered x y → T.Covered x y :=
    fun hh => covered_unionPSTS.mpr (Or.inl hh)
  have fromT1 : ∀ {x y}, T1.Covered x y → T.Covered x y :=
    fun hh => fromT2 (covered_unionPSTS.mpr (Or.inl hh))
  have fromA : ∀ {x y}, A'.Covered x y → T.Covered x y :=
    fun hh => fromT1 (covered_unionPSTS.mpr (Or.inl hh))
  have fromC : ∀ {x y}, C'.Covered x y → T.Covered x y :=
    fun hh => fromT1 (covered_unionPSTS.mpr (Or.inr hh))
  have fromP : ∀ {x y}, P'.Covered x y → T.Covered x y :=
    fun hh => fromT2 (covered_unionPSTS.mpr (Or.inr hh))
  have fromM : ∀ {x y}, M.Covered x y → T.Covered x y :=
    fun hh => covered_unionPSTS.mpr (Or.inr hh)
  have hai : ∀ a (i : Fin (n + 1)), T.Covered (Sum.inl a) (Sum.inr i) := by
    intro a i
    by_cases ha : a ∈ d.D i.val
    · rw [hdD] at ha
      obtain ⟨hk, hk'⟩ := mem_DN.mp ha
      apply fromC
      have := (covered_mapPSTS_iff (B := C) (f := eC) (x := Sum.inl a)
        (y := Sum.inr ⟨i.val, hk⟩)).mpr (mem_Dc.mp hk')
      rw [eC_inl, eC_inr] at this
      have hi : Fin.castLE hhm ⟨i.val, hk⟩ = i := Fin.ext rfl
      rw [hi] at this
      exact this
    · obtain ⟨j, hj, hc, hφ⟩ := hcomp i.val i.isLt a ha
      exact fromM ((mixed_cov_inl_inr H).mpr ⟨⟨j, hj⟩, hc, hφ⟩)
  have hcompl : T.Complete := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a ≠ b := fun e => hxy (by rw [e])
        by_cases hA : A.Covered a b
        · apply fromA
          have := (covered_mapPSTS_iff (B := A) (f := eA) (x := a) (y := b)).mpr hA
          rw [eA_app, eA_app] at this
          exact this
        · exact fromC ((hC'inl a b).mpr ((hCinl a b hab).mpr ((PSTS.leave_adj _ _ _).mpr ⟨hab, hA⟩)))
      | inr i => exact hai a i
    | inr i =>
      cases y with
      | inl a => exact (T.covered_comm _ _).mp (hai a i)
      | inr j =>
        have hij : i ≠ j := fun e => hxy (by rw [e])
        by_cases hb : d.bl i.val j.val = true
        · rw [hdbl] at hb
          obtain ⟨hi, hj, _, hcov⟩ := blN_true.mp hb
          have := hP'cov _ _ hcov
          have ei : Fin.castLE hhm ⟨i.val, hi⟩ = i := Fin.ext rfl
          have ej : Fin.castLE hhm ⟨j.val, hj⟩ = j := Fin.ext rfl
          rw [ei, ej] at this
          exact fromP this
        · have hc : d.cell i.val j.val := ⟨fun e => hij (Fin.ext e), by simpa using hb⟩
          exact fromM ((mixed_cov_inr H hij).mpr hc)
  -- transport to `Fin (n + (n + 1))`
  have hcard : Fintype.card (V ⊕ Fin (n + 1)) = n + (n + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin]
  let e : V ⊕ Fin (n + 1) ≃ Fin (n + (n + 1)) := Fintype.equivFinOfCardEq hcard
  refine ⟨mapPSTS T e.toEmbedding, ?_, ⟨⟨eA.trans e.toEmbedding, ?_⟩⟩⟩
  · intro x y hxy
    have hx : e.toEmbedding (e.symm x) = x := by simp
    have hy : e.toEmbedding (e.symm y) = y := by simp
    have hne : e.symm x ≠ e.symm y := fun hh => hxy (by rw [← hx, ← hy, hh])
    have := (covered_mapPSTS_iff (B := T) (f := e.toEmbedding) (x := e.symm x)
      (y := e.symm y)).mpr (hcompl hne)
    rw [hx, hy] at this
    exact this
  · intro t ht
    refine mem_mapPSTS.mpr ⟨t.map eA, ?_, Finset.map_map _ _ _⟩
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact mem_mapPSTS.mpr ⟨t, ht, rfl⟩

end Assembly

/-! ## Theorem 6.9 -/

section Main

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem theorem_6_9_aux [Nonempty V] (A : PSTS V)
    (hΔ : maxDegree A.leave < (Fintype.card V + 2) / 2)
    (hP : ∃ P : PSTS (Fin ((Fintype.card V + 2) / 2)), 3 * P.blocks.card = edgeCount A.leave) :
    A.EmbedsCompletelyAt (Fintype.card V + 1) := by
  classical
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  set h := (Fintype.card V + 2) / 2 with hh
  have hh2 : 2 * h ≤ Fintype.card V + 2 := by omega
  have hhm : h ≤ Fintype.card V + 1 := by omega
  have hh1 : 1 ≤ h := by omega
  set L := A.leave with hL
  obtain ⟨P0, hP0⟩ := hP
  -- Vizing
  have hmax : L.maxDegree < h := by
    have hle : L.maxDegree ≤ h - 1 := by
      apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro v
      have h1 : degree L v ≤ maxDegree L := Finset.le_sup (f := degree L) (Finset.mem_univ v)
      have h2 : L.degree v = degree L v := by
        unfold Graph.degree SimpleGraph.degree
        congr 1
        ext w
        simp [mem_neighborsWithin]
      omega
    omega
  obtain ⟨κ⟩ := Colouring.vizing_aux L h hmax
  -- equalized colouring and equitable PSTS, both from Lemma 3.3
  obtain ⟨C, hrep, hbal⟩ := PSTS.exists_balanced_repacking (Ucol V h) (C0 L κ)
  obtain ⟨P1, hrepP, hbalP⟩ := PSTS.exists_balanced_repacking (∅ : Finset (Fin h)) P0
  have hsumC := C_sum hrep
  have hsumP : ∑ i, (P1.through i).card = edgeCount L := by
    rw [PSTS.sum_through, hrepP.card_blocks]
    exact hP0
  obtain ⟨σ, hσ⟩ := exists_perm_of_balanced (fun c : Fin h => (C.through (Sum.inr c)).card)
    (fun i => (P1.through i).card)
    (fun a b => through_bal hbal inr_not_mem_Ucol inr_not_mem_Ucol)
    (fun a b => through_bal hbalP (Finset.notMem_empty a) (Finset.notMem_empty b))
    (hsumC.trans hsumP.symm)
  let P := mapPSTS P1 σ.symm.toEmbedding
  have hthrP : ∀ c, (P.through c).card = (C.through (Sum.inr c)).card := by
    intro c
    have := card_through_mapPSTS P1 σ.symm.toEmbedding (σ c)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at this
    rw [this]
    exact hσ c
  let d : SquareData V :=
    { r := h
      D := DN C
      bl := blN P
      two_r := hh2
      bl_symm := blN_symm P
      bl_irrefl := blN_irrefl P
      bl_lt := fun _ _ hb => blN_lt hb
      D_out := fun _ hi => DN_out hi
      card_bl := fun i hi => card_blN P C hthrP (C_Dc_card hrep) i hi
      parity := fun x => parity_DN C L (C_cols hrep) (fun x => A.leave_degree_parity x) hn1 x }
  obtain ⟨φ, hsym, hprop, havoid, hcomp⟩ := d.complete_square
  exact assemble A hhm C P d (fun _ => rfl) (fun _ _ => rfl)
    (fun a b hab => C_cov_inl hrep hab) (fun c c' hcc => C_not_cov_inr hrep hcc)
    φ hsym hprop havoid hcomp

end Main

end AHM

open AHM

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Theorem 6.9** with `3 |P| = ε(L)`; the congruence on `u` is not needed. -/
theorem theorem_6_9' (A : PSTS V)
    (hΔ : Graph.maxDegree A.leave < (Fintype.card V + 2) / 2)
    (hP : ∃ P : PSTS (Fin ((Fintype.card V + 2) / 2)), 3 * P.blocks.card = Graph.edgeCount A.leave) :
    A.EmbedsCompletelyAt (Fintype.card V + 1) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hc : Fintype.card V = 0 := Fintype.card_eq_zero
    refine ⟨⟨∅, ?_, ?_⟩, ?_, ⟨⟨Function.Embedding.ofIsEmpty, ?_⟩⟩⟩
    · intro t ht
      exact absurd ht (Finset.notMem_empty t)
    · intro s t x y hs
      exact absurd hs (Finset.notMem_empty s)
    · intro x y hxy
      exfalso
      apply hxy
      apply Fin.ext
      have := x.isLt
      have := y.isLt
      omega
    · intro t ht
      exfalso
      have h3 := A.triple ht
      rw [Finset.eq_empty_of_isEmpty t, Finset.card_empty] at h3
      omega
  · exact theorem_6_9_aux A hΔ hP

theorem choose_two_dvd {n : ℕ} (hu : n % 3 = 0 ∨ n % 3 = 1) : 3 ∣ n.choose 2 := by
  have h2 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h3 : 3 ∣ n * (n - 1) := by
    rcases hu with h | h
    · exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) _
    · exact Dvd.dvd.mul_left (by omega : 3 ∣ n - 1) _
  have hc : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel h2]
  rw [← hc] at h3
  exact Nat.Coprime.dvd_of_dvd_mul_right (by norm_num) h3

/-- **Theorem 6.9** (Bryant–Horsley 2009, citing Andersen–Hilton–Mendelsohn 1980, Lemma 4).
Let `u ≡ 0, 1 (mod 3)` and let `(U, A)` be a PSTS of order `u` with leave `L`. If
`Δ(L) < ⌈(u+1)/2⌉` and there is a PSTS of order `⌈(u+1)/2⌉` with `ε(L)/3` triples, then
`(U, A)` embeds in a Steiner triple system of order `2u + 1`. -/
theorem theorem_6_9 (A : PSTS V)
    (hu : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1)
    (hΔ : Graph.maxDegree A.leave < (Fintype.card V + 2) / 2)
    (hP : ∃ P : PSTS (Fin ((Fintype.card V + 2) / 2)),
      P.blocks.card = Graph.edgeCount A.leave / 3) :
    A.EmbedsCompletelyAt (Fintype.card V + 1) := by
  obtain ⟨P, hPc⟩ := hP
  have he := A.leave_edge_add
  have hc := choose_two_dvd hu
  have h3 : 3 ∣ Graph.edgeCount A.leave := by omega
  exact theorem_6_9' A hΔ ⟨P, by rw [hPc]; omega⟩

end BryantHorsley
