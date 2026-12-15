module

public import Mathlib
public import OddReg.Growth

@[expose] public section

/-!
# Odd regular graphs: a long parity seed from minimum degree

In a nonempty graph of minimum degree `d ≥ 2`, a prefix of a longest path closes to a flexible
cycle (`Seed`) with at least `d + 1` edges.
Main result: `OddReg.long_seed`. Closure step: `OddReg.seed_of_cycle`.
-/

namespace OddReg

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ite_t {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

/-- `f 0, …, f j` is an injective adjacent sequence. -/
def IsPath (G : SimpleGraph V) (f : ℕ → V) (j : ℕ) : Prop :=
  (∀ i ≤ j, ∀ i' ≤ j, f i = f i' → i = i') ∧ ∀ i < j, G.Adj (f i) (f (i + 1))

/-- Vertices `f 0, …, f j`. -/
def pathV (f : ℕ → V) (j : ℕ) : Finset V := (Finset.range (j + 1)).image f

/-- Consecutive edges `f i f (i+1)` for `i < j`. -/
def pathE (f : ℕ → V) (j : ℕ) : Finset (Sym2 V) :=
  (Finset.range j).image fun i => s(f i, f (i + 1))

omit [Fintype V] in
theorem mem_pathV {f : ℕ → V} {j : ℕ} {x : V} : x ∈ pathV f j ↔ ∃ i ≤ j, f i = x := by
  simp only [pathV, Finset.mem_image, Finset.mem_range]
  constructor <;> rintro ⟨i, hi, h⟩ <;> exact ⟨i, by omega, h⟩

omit [Fintype V] [DecidableEq V] in
theorem IsPath.mono {G : SimpleGraph V} {f : ℕ → V} {j m : ℕ} (h : IsPath G f j) (hm : m ≤ j) :
    IsPath G f m :=
  ⟨fun i hi i' hi' e => h.1 i (by omega) i' (by omega) e, fun i hi => h.2 i (by omega)⟩

/-- **Path data**: `Flex`, exact counts, and incidence plus endpoint
indicators. Includes the one-vertex base `j = 0`, where both endpoints are `f 0`. -/
theorem path_data {G : SimpleGraph V} {f : ℕ → V} :
    ∀ j, IsPath G f j →
      Flex G (pathV f j) (pathE f j) ∧ (pathV f j).card = j + 1 ∧ (pathE f j).card = j ∧
      ∀ x, inc (pathE f j) x + (if x = f 0 then 1 else 0) + (if x = f j then 1 else 0) =
        if x ∈ pathV f j then 2 else 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    have hV : pathV f 0 = {f 0} := by simp [pathV]
    have hE : pathE f 0 = ∅ := by simp [pathE]
    rw [hV, hE]
    refine ⟨flex_singleton G (f 0), Finset.card_singleton _, Finset.card_empty, fun x => ?_⟩
    have h0 : inc (∅ : Finset (Sym2 V)) x = 0 := by simp [inc]
    rw [h0]
    by_cases hx : x = f 0
    · rw [ite_t hx, ite_t (Finset.mem_singleton.mpr hx)]
    · rw [ite_f hx, ite_f (fun h => hx (Finset.mem_singleton.mp h))]
  | succ j ih =>
    intro hp
    obtain ⟨hflex, hcV, hcE, hinc⟩ := ih (hp.mono (by omega))
    have hV : pathV f (j + 1) = insert (f (j + 1)) (pathV f j) := by
      simp only [pathV]; rw [Finset.range_add_one, Finset.image_insert]
    have hE : pathE f (j + 1) = insert s(f j, f (j + 1)) (pathE f j) := by
      simp only [pathE]; rw [Finset.range_add_one, Finset.image_insert]
    have hu : f j ∈ pathV f j := mem_pathV.2 ⟨j, le_rfl, rfl⟩
    have ha : f 0 ∈ pathV f j := mem_pathV.2 ⟨0, by omega, rfl⟩
    have hz : f (j + 1) ∉ pathV f j := by
      rw [mem_pathV]; rintro ⟨i, hi, h⟩
      have := hp.1 i (by omega) (j + 1) le_rfl h; omega
    obtain ⟨hfresh, hflex'⟩ := flex_insert hflex hu hz (hp.2 j (by omega))
    rw [hV, hE]
    refine ⟨hflex', ?_, ?_, fun x => ?_⟩
    · rw [Finset.card_insert_of_notMem hz, hcV]
    · rw [Finset.card_insert_of_notMem hfresh, hcE]
    · have h1 := hinc x
      rw [inc_insert hfresh]
      by_cases hxc : x = f (j + 1)
      · have hxS : x ∉ pathV f j := hxc ▸ hz
        have hxa : x ≠ f 0 := fun h => hxS (h ▸ ha)
        have hxb : x ≠ f j := fun h => hxS (h ▸ hu)
        rw [ite_t (Sym2.mem_iff.mpr (Or.inr hxc)), ite_f hxa, ite_t hxc,
          ite_t (Finset.mem_insert.mpr (Or.inl hxc))]
        rw [ite_f hxa, ite_f hxb, ite_f hxS] at h1
        omega
      · by_cases hxb : x = f j
        · have hxS : x ∈ pathV f j := hxb ▸ hu
          rw [ite_t (Sym2.mem_iff.mpr (Or.inl hxb)), ite_f hxc,
            ite_t (Finset.mem_insert.mpr (Or.inr hxS))]
          rw [ite_t hxb, ite_t hxS] at h1
          omega
        · rw [ite_f (fun h => (Sym2.mem_iff.mp h).elim hxb hxc), ite_f hxc]
          rw [ite_f hxb] at h1
          by_cases hxS : x ∈ pathV f j
          · rw [ite_t (Finset.mem_insert.mpr (Or.inr hxS))]; rw [ite_t hxS] at h1; omega
          · rw [ite_f (fun h => (Finset.mem_insert.mp h).elim hxc hxS)]; rw [ite_f hxS] at h1; omega

/-- **Closure**: an injective adjacent sequence
`f 0, …, f j` with `2 ≤ j` and `f j ~ f 0` closes to a seed with exactly `j + 1` edges
and `j + 1` vertices. The closing edge is fresh by injectivity. -/
theorem seed_of_cycle {G : SimpleGraph V} {f : ℕ → V} {j : ℕ} (hp : IsPath G f j) (hj : 2 ≤ j)
    (hc : G.Adj (f j) (f 0)) :
    s(f j, f 0) ∉ pathE f j ∧ Seed G (pathV f j) (insert s(f j, f 0) (pathE f j)) ∧
      (insert s(f j, f 0) (pathE f j)).card = j + 1 ∧ (pathV f j).card = j + 1 := by
  obtain ⟨hflex, hcV, hcE, hinc⟩ := path_data j hp
  have hfresh : s(f j, f 0) ∉ pathE f j := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hi
    rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := hp.1 i (by omega) j le_rfl h1; omega
    · have := hp.1 i (by omega) 0 (by omega) h1
      have := hp.1 (i + 1) (by omega) j le_rfl h2; omega
  have hne : f j ≠ f 0 := fun h => by have := hp.1 j le_rfl 0 (by omega) h; omega
  have hu : f j ∈ pathV f j := mem_pathV.2 ⟨j, le_rfl, rfl⟩
  have ha : f 0 ∈ pathV f j := mem_pathV.2 ⟨0, by omega, rfl⟩
  have hOn : On G (pathV f j) (insert s(f j, f 0) (pathE f j)) := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · refine ⟨(SimpleGraph.mem_edgeSet G).mpr hc, fun x hx => ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · exact ha
    · exact hflex.1 e he
  have hcard : (insert s(f j, f 0) (pathE f j)).card = j + 1 := by
    rw [Finset.card_insert_of_notMem hfresh, hcE]
  refine ⟨hfresh, ⟨flex_mono hflex (Finset.subset_insert _ _) hOn, by rw [hcard, hcV],
    fun x => ?_⟩, hcard, hcV⟩
  have h1 := hinc x
  rw [inc_insert hfresh]
  by_cases hxa : x = f 0
  · have hxb : x ≠ f j := fun h => hne (h ▸ hxa)
    rw [ite_t (Sym2.mem_iff.mpr (Or.inr hxa))]
    rw [ite_t hxa, ite_f hxb] at h1
    omega
  · by_cases hxb : x = f j
    · rw [ite_t (Sym2.mem_iff.mpr (Or.inl hxb))]
      rw [ite_f hxa, ite_t hxb] at h1
      omega
    · rw [ite_f (fun h => (Sym2.mem_iff.mp h).elim hxb hxa)]
      rw [ite_f hxa, ite_f hxb] at h1
      omega

/-- Prepend `y` to `f`. -/
def pcons (y : V) (f : ℕ → V) : ℕ → V := fun i => if i = 0 then y else f (i - 1)

omit [Fintype V] [DecidableEq V] in
/-- A path whose first vertex has a neighbour off the path extends at that end. -/
theorem IsPath.cons {G : SimpleGraph V} {f : ℕ → V} {j : ℕ} (hp : IsPath G f j) {y : V}
    (hy : G.Adj y (f 0)) (hoff : ∀ i ≤ j, f i ≠ y) : IsPath G (pcons y f) (j + 1) := by
  refine ⟨fun i hi i' hi' h => ?_, fun i hi => ?_⟩
  · simp only [pcons] at h
    by_cases h0 : i = 0 <;> by_cases h0' : i' = 0
    · omega
    · rw [ite_t h0, ite_f h0'] at h
      exact absurd h.symm (hoff (i' - 1) (by omega))
    · rw [ite_f h0, ite_t h0'] at h
      exact absurd h (hoff (i - 1) (by omega))
    · rw [ite_f h0, ite_f h0'] at h
      have := hp.1 (i - 1) (by omega) (i' - 1) (by omega) h
      omega
  · simp only [pcons]
    rw [ite_f (Nat.add_one_ne_zero i), Nat.add_sub_cancel]
    by_cases h0 : i = 0
    · rw [ite_t h0, h0]; exact hy
    · rw [ite_f h0]
      have := hp.2 (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at this

/-- **Long seed**. Minimum degree `d ≥ 2` gives a seed cycle with at
least `d + 1` edges. No connectivity or regularity is assumed. -/
theorem long_seed {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ x, d ≤ G.degree x) :
    ∃ S : Finset V, ∃ C : Finset (Sym2 V),
      S.Nonempty ∧ OddReg.Seed G S C ∧ d + 1 ≤ C.card := by
  classical
  let Q : ℕ → Prop := fun j => ∃ f : ℕ → V, IsPath G f j
  have hQ0 : Q 0 :=
    ⟨fun _ => Classical.arbitrary V, fun i hi i' hi' _ => by omega, fun i hi => by omega⟩
  have hQle : ∀ j, Q j → j ≤ Fintype.card V := by
    rintro j ⟨f, hf⟩
    have h1 := (path_data j hf).2.1
    have h2 := Finset.card_le_univ (pathV f j)
    omega
  -- a longest path
  obtain ⟨f, hf⟩ : Q (Nat.findGreatest Q (Fintype.card V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hQ0
  set J := Nat.findGreatest Q (Fintype.card V) with hJ
  have hmax : ¬ Q (J + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self J) (hQle _ h) h
  -- every neighbour of `f 0` lies on the path
  have hon : ∀ y, G.Adj (f 0) y → ∃ i ≤ J, f i = y := by
    intro y hy
    by_contra hno
    exact hmax ⟨pcons y f, hf.cons hy.symm fun i hi h => hno ⟨i, hi, h⟩⟩
  -- the neighbour indices
  let I := (Finset.range (J + 1)).filter fun i => G.Adj (f 0) (f i)
  have hdI : d ≤ I.card := by
    have hsub : G.neighborFinset (f 0) ⊆ I.image f := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      obtain ⟨i, hi, rfl⟩ := hon y hy
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy⟩, rfl⟩
    have := Finset.card_le_card hsub
    have := Finset.card_image_le (s := I) (f := f)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at *
    have := hdeg (f 0)
    omega
  -- some neighbour index is at least `d`
  obtain ⟨m, hmI, hdm⟩ : ∃ m ∈ I, d ≤ m := by
    by_contra hno
    have hsub : I ⊆ (Finset.range d).erase 0 := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_range.mpr ?_⟩
      · rw [h0] at hi'; exact G.irrefl hi'.2
      · by_contra hge; exact hno ⟨i, hi, by omega⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at this
    omega
  obtain ⟨hmJ, hadj⟩ := Finset.mem_filter.mp hmI
  rw [Finset.mem_range] at hmJ
  obtain ⟨-, hseed, hcard, hcV⟩ :=
    seed_of_cycle (hf.mono (show m ≤ J by omega)) (by omega) hadj.symm
  refine ⟨_, _, Finset.card_pos.mp (by rw [hcV]; omega), hseed, by rw [hcard]; omega⟩

end OddReg
