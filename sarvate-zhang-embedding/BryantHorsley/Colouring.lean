module

public import BryantHorsley.Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# Bryant–Horsley (2009), Sections 2–4: edge colourings, switches, Lemmas 4.2 and 4.3, Vizing

* `IsPSTS B` says `B` is the block family of a `PSTS` from `Basic`; `Used` and `Leave`
  are views of that module's pair coverage and leave adjacency.
* The point set is split as `U` (a finset) and its complement `W`.
* `profile U B` is the multiset of the `U`-parts `t ∩ U` of the blocks. Equal profiles imply
  every condition of a repacking (Definition 3.1): same number of blocks, the same `U`-only
  blocks, the same used pairs inside `U`, the same number of blocks through each point of `U`.
* Definition 3.2 (switching) is generalised to a Kempe switch on any closed set `S`
  (`KClosed`); the alternating path of the paper is the component `kComp` of its first point.
* `chain42` is Lemma 4.2 in indexed form; `lemma_4_3` is Lemma 4.3; `vizing` is Vizing's theorem
  derived from Lemma 4.3 as in the paper.

## Paper settlement of the proof of Lemma 4.3

Black edges are leave edges, red edges are pairs `xy` with `{x, y, c}` a block (a matching).

1. Termination and distinctness. The chain is an invariant (`Inv`), extended one step at a
   time: `a 0 = a₀`; `a 0, ..., a (m-1)` distinct in `W`; `b 1, ..., b m` distinct in `U`; red
   `a i b (i+1)`, black `a i b i` (`1 ≤ i < m`). Pick a black `W`-neighbour `w` of `b m`. If
   `w = a 0`, or `w` is new with `cw` black, apply Lemma 4.2. If `w = a l` with `l ≥ 1` then
   `l ≤ m - 2` (`b m a (m-1)` is red). Otherwise `w` is new with a red partner `b'` in `U`
   (condition 2), and `b'` differs from every `b j` (`b 1 c` is black; `b j` for `j ≥ 2` has red
   partner `a (j-1) ≠ w`). The `a i` are distinct, so the construction stops (`rec43`, induction
   on `|V| - m`).
2. Disjointness of `P_k` and `P_l`. The `(a₀, a_l)`-subgraph has maximum degree 2; in a
   connected component with `n` points and at least `n - 1` edges, at most two points have
   degree at most 1. `c` (misses `a₀`), `b_l`, `b_k` (miss `a_l`) are distinct, so they never
   share a component (`no_three_low`, `kComp_no_three`). Hence if `P_l` ends at `c`, the
   component of `b_k` contains neither `c` nor `b_l`, and the red block `{c, a_l, b_{l+1}}` is
   untouched by the switch (a block through the component and a colour lies inside it).
3. Printed error for `l = 1`. The paper adds `{b1, c, a0}` to `B`. It must be `B*` (in `B` the
   pair `b1 a0` may be used), and the added block is not the required `{a1, b1, c}`. Fix: add
   `{a0, b1, c}` to `B*`, then swap the names of the points `a0` and `a1` (both in `W`); a
   permutation fixing `U` pointwise preserves the profile (`relabel`, `profile_relabel`).
   For `l ≥ 2` the printed argument is correct.
4. Definition 3.2 with a block `{a, b, z}` is not a path switch; the Kempe graph here excludes
   `a` and `b`, and such a `z` never lies in the component of a point missing a colour.
-/

namespace BryantHorsley
namespace Colouring

open Finset

section Basic

variable {V : Type*} [DecidableEq V]

/-- An unbundled view of `PSTS` for arguments that change the block family. -/
def IsPSTS (B : Finset (Finset V)) : Prop := ∃ P : PSTS V, P.blocks = B

lemma IsPSTS.card_eq {B : Finset (Finset V)} (hB : IsPSTS B) (t : Finset V)
    (ht : t ∈ B) : t.card = 3 := by
  obtain ⟨P, rfl⟩ := hB
  exact P.triple ht

lemma IsPSTS.eq_of_pair {B : Finset (Finset V)} (hB : IsPSTS B)
    (t : Finset V) (ht : t ∈ B) (s : Finset V) (hs : s ∈ B) (x y : V)
    (hxy : x ≠ y) (hxt : x ∈ t) (hyt : y ∈ t) (hxs : x ∈ s) (hys : y ∈ s) : t = s := by
  obtain ⟨P, rfl⟩ := hB
  exact P.pair_unique ht hs hxy hxt hyt hxs hys

def Used (B : Finset (Finset V)) (x y : V) : Prop := PSTS.coveredBy B x y

abbrev Leave (B : Finset (Finset V)) (x y : V) : Prop := (PSTS.leaveOf B).Adj x y

/-- The multiset of `U`-parts of the blocks. -/
def profile (U : Finset V) (B : Finset (Finset V)) : Multiset (Finset V) := B.val.map (· ∩ U)

/-- `B` has a repacking `B'` (same profile) such that the block `T` can be added to `B'`. -/
def Extends (U : Finset V) (B : Finset (Finset V)) (T : Finset V) : Prop :=
  ∃ B' : Finset (Finset V), IsPSTS (insert T B') ∧ T ∉ B' ∧ profile U B' = profile U B

lemma used_comm {B : Finset (Finset V)} {x y : V} : Used B x y ↔ Used B y x :=
  PSTS.coveredBy_comm B x y

lemma Leave.symm {B : Finset (Finset V)} {x y : V} (h : Leave B x y) : Leave B y x :=
  SimpleGraph.Adj.symm h

lemma card_profile (U : Finset V) (B : Finset (Finset V)) :
    Multiset.card (profile U B) = B.card := Multiset.card_map _ _

/-! Equal profiles give the conditions of a repacking (Definition 3.1). -/

/-- A pair inside `U` is used iff it lies in some `U`-part. -/
lemma used_iff_profile {U : Finset V} {B : Finset (Finset V)} {x y : V} (hx : x ∈ U)
    (hy : y ∈ U) : Used B x y ↔ ∃ s ∈ profile U B, x ∈ s ∧ y ∈ s := by
  unfold profile
  constructor
  · rintro ⟨t, ht, hxt, hyt⟩
    exact ⟨t ∩ U, Multiset.mem_map_of_mem _ (mem_val.mpr ht), mem_inter.mpr ⟨hxt, hx⟩,
      mem_inter.mpr ⟨hyt, hy⟩⟩
  · rintro ⟨s, hs, hxs, hys⟩
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hs
    exact ⟨t, mem_val.mp ht, (mem_inter.mp hxs).1, (mem_inter.mp hys).1⟩

/-- Same used pairs inside `U` (so `G′(U) = G(U)`). -/
lemma used_eq_of_profile {U : Finset V} {B B' : Finset (Finset V)}
    (hp : profile U B' = profile U B) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    Used B' x y ↔ Used B x y := by
  rw [used_iff_profile hx hy, used_iff_profile hx hy, hp]

/-- The number of blocks through a point of `U` is read off the profile. -/
lemma card_filter_mem_eq {U : Finset V} {B : Finset (Finset V)} {x : V} (hx : x ∈ U) :
    (B.filter (fun t => x ∈ t)).card =
      Multiset.card ((profile U B).filter (fun s => x ∈ s)) := by
  unfold profile
  rw [Multiset.filter_map, Multiset.card_map, card_def, filter_val]
  congr 1
  apply Multiset.filter_congr
  intro t _
  show x ∈ t ↔ x ∈ t ∩ U
  rw [mem_inter]
  exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩

/-- Same number of blocks through each point of `U` (so the same leave degrees on `U`). -/
lemma card_filter_mem_eq_of_profile {U : Finset V} {B B' : Finset (Finset V)}
    (hp : profile U B' = profile U B) {x : V} (hx : x ∈ U) :
    (B'.filter (fun t => x ∈ t)).card = (B.filter (fun t => x ∈ t)).card := by
  rw [card_filter_mem_eq hx, card_filter_mem_eq hx, hp]

/-- Same number of blocks. -/
lemma card_eq_of_profile {U : Finset V} {B B' : Finset (Finset V)}
    (hp : profile U B' = profile U B) : B'.card = B.card := by
  rw [← card_profile U B', hp, card_profile]

/-- Same blocks inside `U`. -/
lemma mem_iff_of_profile {U : Finset V} {B B' : Finset (Finset V)} (hB : IsPSTS B)
    (hB' : IsPSTS B') (hp : profile U B' = profile U B) {t : Finset V} (ht : t ⊆ U) :
    t ∈ B' ↔ t ∈ B := by
  have key : ∀ {C D : Finset (Finset V)}, IsPSTS C → IsPSTS D → profile U C = profile U D →
      t ∈ C → t ∈ D := by
    intro C D hC hD hCD htC
    have htU : t ∩ U = t := inter_eq_left.mpr ht
    have hmem : t ∩ U ∈ profile U D := by
      rw [← hCD]; exact Multiset.mem_map_of_mem _ (mem_val.mpr htC)
    unfold profile at hmem
    obtain ⟨s, hs, hst⟩ := Multiset.mem_map.mp hmem
    rw [mem_val] at hs
    have hts : t ⊆ s := by
      intro x hx
      have : x ∈ s ∩ U := by rw [hst, htU]; exact hx
      exact (mem_inter.mp this).1
    have hcard : s.card ≤ t.card := by rw [hD.card_eq s hs, hC.card_eq t htC]
    rw [eq_of_subset_of_card_le hts hcard]
    exact hs
  exact ⟨key hB' hB hp, key hB hB' hp.symm⟩

lemma Extends.of_profile {U : Finset V} {B B' : Finset (Finset V)} {T : Finset V}
    (hp : profile U B' = profile U B) (h : Extends U B' T) : Extends U B T := by
  obtain ⟨B'', h1, h2, h3⟩ := h
  exact ⟨B'', h1, h2, h3.trans hp⟩

lemma ne_of_card_triple {x y z : V} (h : ({x, y, z} : Finset V).card = 3) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have key : ∀ p q : V, (∀ w ∈ ({x, y, z} : Finset V), w = p ∨ w = q) → False := by
    intro p q hw
    have hsub : ({x, y, z} : Finset V) ⊆ {p, q} := by
      intro w hw'
      rcases hw w hw' with h' | h'
      · rw [h']; exact mem_insert_self _ _
      · rw [h']; exact mem_insert_of_mem (mem_singleton_self _)
    have h1 := card_le_card hsub
    have h2 : ({p, q} : Finset V).card ≤ 2 := card_le_two
    omega
  refine ⟨fun hxy => key x z ?_, fun hxz => key x y ?_, fun hyz => key x y ?_⟩
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inl (h'.trans hxy.symm)
    · exact Or.inr h'
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact Or.inl (h'.trans hxz.symm)
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact Or.inr (h'.trans hyz.symm)

lemma exists_third {t : Finset V} (ht : t.card = 3) {x y : V} (hx : x ∈ t) (hy : y ∈ t)
    (hxy : x ≠ y) : ∃ z, z ≠ x ∧ z ≠ y ∧ t = {x, y, z} := by
  have h1 : (t.erase x).card = 2 := by rw [card_erase_of_mem hx]; omega
  have hy' : y ∈ t.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have h2 : ((t.erase x).erase y).card = 1 := by rw [card_erase_of_mem hy']; omega
  obtain ⟨z, hz⟩ := card_eq_one.mp h2
  have hz' : z ∈ (t.erase x).erase y := by rw [hz]; exact mem_singleton_self z
  simp only [mem_erase] at hz'
  refine ⟨z, hz'.2.1, hz'.1, ?_⟩
  ext w
  constructor
  · intro hw
    by_cases hwx : w = x
    · rw [hwx]; exact mem_insert_self _ _
    by_cases hwy : w = y
    · rw [hwy]; exact mem_insert_of_mem (mem_insert_self _ _)
    have hw' : w ∈ (t.erase x).erase y := mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, hw⟩⟩
    rw [hz, mem_singleton] at hw'
    rw [hw']
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  · intro hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with h' | h' | h'
    · rw [h']; exact hx
    · rw [h']; exact hy
    · rw [h']; exact hz'.2.2

lemma four_false {t : Finset V} (ht : t.card = 3) {p q r s : V} (hp : p ∈ t) (hq : q ∈ t)
    (hr : r ∈ t) (hs : s ∈ t) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) : False := by
  obtain ⟨w, -, -, rfl⟩ := exists_third ht hp hq hpq
  simp only [mem_insert, mem_singleton] at hr hs
  rcases hr with h | h | h
  · exact hpr h.symm
  · exact hqr h.symm
  rcases hs with h' | h' | h'
  · exact hps h'.symm
  · exact hqs h'.symm
  exact hrs (h.trans h'.symm)

lemma IsPSTS.eq_third {B : Finset (Finset V)} (hB : IsPSTS B) {t s : Finset V} (ht : t ∈ B)
    (hs : s ∈ B) {v c w w' : V} (hvc : v ≠ c) (hvt : v ∈ t) (hct : c ∈ t) (hvs : v ∈ s)
    (hcs : c ∈ s) (hwt : w ∈ t) (hws : w' ∈ s) (hwv : w ≠ v) (hwc : w ≠ c) (hwv' : w' ≠ v)
    (hwc' : w' ≠ c) : w = w' := by
  have hts := hB.eq_of_pair t ht s hs v c hvc hvt hct hvs hcs
  rw [← hts] at hws
  obtain ⟨z, -, -, rfl⟩ := exists_third (hB.card_eq t ht) hvt hct hvc
  simp only [mem_insert, mem_singleton] at hwt hws
  rcases hwt with h | h | h
  · exact absurd h hwv
  · exact absurd h hwc
  rcases hws with h' | h' | h'
  · exact absurd h' hwv'
  · exact absurd h' hwc'
  rw [h, h']

lemma IsPSTS.insert_block {B : Finset (Finset V)} (hB : IsPSTS B) {T : Finset V} (hT : T.card = 3)
    (hfree : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Used B x y) : IsPSTS (insert T B) := by
  obtain ⟨P, rfl⟩ := hB
  refine ⟨P.insertBlock T hT (by
    intro x y hx hy hxy
    exact ⟨hxy, hfree x hx y hy hxy⟩), ?_⟩
  ext t
  simp only [PSTS.insertBlock, mem_insert]

lemma not_mem_of_free {B : Finset (Finset V)} {T : Finset V} (hT : T.card = 3)
    (hfree : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Used B x y) : T ∉ B := by
  intro hTB
  obtain ⟨x, y, z, hxy, -, -, rfl⟩ := card_eq_three.mp hT
  exact hfree x (mem_insert_self _ _) y (mem_insert_of_mem (mem_insert_self _ _)) hxy
    ⟨_, hTB, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩

lemma triple_free {B : Finset (Finset V)} {x y z : V} (h1 : ¬ Used B x y) (h2 : ¬ Used B x z)
    (h3 : ¬ Used B y z) :
    ∀ p ∈ ({x, y, z} : Finset V), ∀ q ∈ ({x, y, z} : Finset V), p ≠ q → ¬ Used B p q := by
  intro p hp q hq hpq
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | assumption
    | (rw [used_comm]; assumption)

/-- Adding a block whose three pairs are unused. -/
lemma extends_self {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : ¬ Used B x y) (h2 : ¬ Used B x z)
    (h3 : ¬ Used B y z) : Extends U B ({x, y, z} : Finset V) := by
  have hT : ({x, y, z} : Finset V).card = 3 := card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  exact ⟨B, hB.insert_block hT (triple_free h1 h2 h3), not_mem_of_free hT (triple_free h1 h2 h3), rfl⟩

end Basic

/-! ## Kempe switches (Definition 3.2, generalised to closed sets) -/

section Switch

variable {V : Type*} [DecidableEq V]

/-- Interchange `a` and `b` inside a block. -/
def swapBlock (a b : V) (t : Finset V) : Finset V := t.map (Equiv.swap a b).toEmbedding

lemma mem_swapBlock {a b x : V} {t : Finset V} :
    x ∈ swapBlock a b t ↔ Equiv.swap a b x ∈ t := by
  rw [swapBlock, mem_map_equiv, Equiv.symm_swap]

lemma card_swapBlock (a b : V) (t : Finset V) : (swapBlock a b t).card = t.card := card_map _

lemma swapBlock_swapBlock (a b : V) (t : Finset V) : swapBlock a b (swapBlock a b t) = t := by
  ext x
  rw [mem_swapBlock, mem_swapBlock, Equiv.swap_apply_self]

lemma swapBlock_eq_self {a b : V} {t : Finset V} (ha : a ∉ t) (hb : b ∉ t) :
    swapBlock a b t = t := by
  ext x
  rw [mem_swapBlock]
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left]; exact ⟨fun h => absurd h hb, fun h => absurd h ha⟩
  by_cases hxb : x = b
  · rw [hxb, Equiv.swap_apply_right]; exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma swap_of_mem {S : Finset V} {a b x : V} (ha : a ∉ S) (hb : b ∉ S) (hx : x ∈ S) :
    Equiv.swap a b x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))

lemma swap_mem_iff {S : Finset V} {a b x : V} (ha : a ∉ S) (hb : b ∉ S) :
    Equiv.swap a b x ∈ S ↔ x ∈ S := by
  constructor
  · intro h
    have h' := swap_of_mem ha hb h
    rw [Equiv.swap_apply_self] at h'
    rw [h']; exact h
  · intro h; rw [swap_of_mem ha hb h]; exact h

lemma nonempty_swapBlock_inter {S t : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) :
    (swapBlock a b t ∩ S).Nonempty ↔ (t ∩ S).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    rw [mem_swapBlock, swap_of_mem ha hb h2] at h1
    exact ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    refine ⟨x, mem_inter.mpr ⟨?_, h2⟩⟩
    rw [mem_swapBlock, swap_of_mem ha hb h2]; exact h1

/-- Swap `a` and `b` in every block meeting `S`. -/
def switchFun (S : Finset V) (a b : V) (t : Finset V) : Finset V :=
  if (t ∩ S).Nonempty then swapBlock a b t else t

/-- The Kempe switch of `B` on the set `S` with colours `a` and `b`. -/
def switch (B : Finset (Finset V)) (S : Finset V) (a b : V) : Finset (Finset V) :=
  B.image (switchFun S a b)

lemma switchFun_switchFun {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (t : Finset V) :
    switchFun S a b (switchFun S a b t) = t := by
  unfold switchFun
  by_cases h : (t ∩ S).Nonempty
  · rw [if_pos h, if_pos ((nonempty_swapBlock_inter ha hb).mpr h), swapBlock_swapBlock]
  · rw [if_neg h, if_neg h]

lemma mem_switch {B : Finset (Finset V)} {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S)
    {t : Finset V} : t ∈ switch B S a b ↔ switchFun S a b t ∈ B := by
  unfold switch
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rwa [switchFun_switchFun ha hb]
  · intro h
    exact ⟨_, h, switchFun_switchFun ha hb t⟩

/-- `S` is a union of Kempe components for the colours `a`, `b`: no block through a point of
`S` contains both colours, and a block through a point of `S` and one colour lies in
`S ∪ {a, b}`. -/
structure KClosed (B : Finset (Finset V)) (S : Finset V) (a b : V) : Prop where
  ne : a ≠ b
  a_nmem : a ∉ S
  b_nmem : b ∉ S
  closed : ∀ t ∈ B, (t ∩ S).Nonempty → (a ∈ t ∨ b ∈ t) →
    ¬ (a ∈ t ∧ b ∈ t) ∧ ∀ y ∈ t, y = a ∨ y = b ∨ y ∈ S

variable {B : Finset (Finset V)} {S : Finset V} {a b : V}

lemma KClosed.ab_nmem (hK : KClosed B S a b) {t : Finset V} (ht : t ∈ B)
    (hn : (t ∩ S).Nonempty) {x y : V} (hxy : x ≠ y) (hx : x ∈ t) (hy : y ∈ t) (hxS : x ∉ S)
    (hyS : y ∉ S) : a ∉ t ∧ b ∉ t := by
  by_contra hab
  have hab' : a ∈ t ∨ b ∈ t := by
    by_cases ha : a ∈ t
    · exact Or.inl ha
    by_cases hb : b ∈ t
    · exact Or.inr hb
    exact absurd ⟨ha, hb⟩ hab
  obtain ⟨hnot, hall⟩ := hK.closed t ht hn hab'
  rcases hall x hx with h1 | h1 | h1
  · rcases hall y hy with h2 | h2 | h2
    · exact hxy (h1.trans h2.symm)
    · exact hnot ⟨h1 ▸ hx, h2 ▸ hy⟩
    · exact hyS h2
  · rcases hall y hy with h2 | h2 | h2
    · exact hnot ⟨h2 ▸ hy, h1 ▸ hx⟩
    · exact hxy (h1.trans h2.symm)
    · exact hyS h2
  · exact hxS h1

theorem KClosed.isPSTS_switch (hB : IsPSTS B) (hK : KClosed B S a b) :
    IsPSTS (switch B S a b) := by
  have ha := hK.a_nmem
  have hb := hK.b_nmem
  have key : ∀ t ∈ switch B S a b, ∀ s ∈ switch B S a b, (t ∩ S).Nonempty →
      ¬ (s ∩ S).Nonempty → ∀ x y : V, x ≠ y → x ∈ t → y ∈ t → x ∈ s → y ∈ s → t = s := by
    intro t ht s hs hnt hns x y hxy hxt hyt hxs hys
    have ht' := (mem_switch ha hb).mp ht
    have hs' := (mem_switch ha hb).mp hs
    unfold switchFun at ht' hs'
    rw [if_pos hnt] at ht'
    rw [if_neg hns] at hs'
    have hxS : x ∉ S := fun h => hns ⟨x, mem_inter.mpr ⟨hxs, h⟩⟩
    have hyS : y ∉ S := fun h => hns ⟨y, mem_inter.mpr ⟨hys, h⟩⟩
    have hn0 : (swapBlock a b t ∩ S).Nonempty := (nonempty_swapBlock_inter ha hb).mpr hnt
    obtain ⟨ha0, hb0⟩ := hK.ab_nmem ht' hn0 ((Equiv.swap a b).injective.ne hxy)
      (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hxt)
      (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hyt)
      (by rwa [swap_mem_iff ha hb]) (by rwa [swap_mem_iff ha hb])
    have hat : a ∉ t := fun h => hb0 (by rw [mem_swapBlock, Equiv.swap_apply_right]; exact h)
    have hbt : b ∉ t := fun h => ha0 (by rw [mem_swapBlock, Equiv.swap_apply_left]; exact h)
    rw [swapBlock_eq_self hat hbt] at ht'
    exact hB.eq_of_pair t ht' s hs' x y hxy hxt hyt hxs hys
  refine ⟨⟨_, ?_, ?_⟩, rfl⟩
  · intro t ht
    have h := hB.card_eq _ ((mem_switch ha hb).mp ht)
    unfold switchFun at h
    split_ifs at h
    · rwa [card_swapBlock] at h
    · exact h
  · intro t s x y ht hs hxy hxt hyt hxs hys
    by_cases hnt : (t ∩ S).Nonempty <;> by_cases hns : (s ∩ S).Nonempty
    · have ht' := (mem_switch ha hb).mp ht
      have hs' := (mem_switch ha hb).mp hs
      unfold switchFun at ht' hs'
      rw [if_pos hnt] at ht'
      rw [if_pos hns] at hs'
      have h := hB.eq_of_pair _ ht' _ hs' (Equiv.swap a b x) (Equiv.swap a b y)
        ((Equiv.swap a b).injective.ne hxy)
        (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hxt)
        (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hyt)
        (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hxs)
        (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hys)
      rw [← swapBlock_swapBlock a b t, h, swapBlock_swapBlock]
    · exact key t ht s hs hnt hns x y hxy hxt hyt hxs hys
    · exact (key s hs t ht hns hnt x y hxy hxs hys hxt hyt).symm
    · have ht' := (mem_switch ha hb).mp ht
      have hs' := (mem_switch ha hb).mp hs
      unfold switchFun at ht' hs'
      rw [if_neg hnt] at ht'
      rw [if_neg hns] at hs'
      exact hB.eq_of_pair t ht' s hs' x y hxy hxt hyt hxs hys

/-- At a point of `S` the pairs with `a` and with `b` are exchanged. -/
lemma KClosed.used_switch_of_mem (hK : KClosed B S a b) {p q : V} (hp : p ∈ S) :
    Used (switch B S a b) p q ↔ Used B p (Equiv.swap a b q) := by
  have ha := hK.a_nmem
  have hb := hK.b_nmem
  constructor
  · rintro ⟨t, ht, hpt, hqt⟩
    have ht' := (mem_switch ha hb).mp ht
    have hn : (t ∩ S).Nonempty := ⟨p, mem_inter.mpr ⟨hpt, hp⟩⟩
    unfold switchFun at ht'
    rw [if_pos hn] at ht'
    refine ⟨_, ht', ?_, ?_⟩
    · rw [mem_swapBlock, swap_of_mem ha hb hp]; exact hpt
    · rw [mem_swapBlock, Equiv.swap_apply_self]; exact hqt
  · rintro ⟨t, ht, hpt, hqt⟩
    have hn : (t ∩ S).Nonempty := ⟨p, mem_inter.mpr ⟨hpt, hp⟩⟩
    refine ⟨swapBlock a b t, ?_, ?_, ?_⟩
    · rw [mem_switch ha hb]
      unfold switchFun
      rw [if_pos ((nonempty_swapBlock_inter ha hb).mpr hn), swapBlock_swapBlock]
      exact ht
    · rw [mem_swapBlock, swap_of_mem ha hb hp]; exact hpt
    · rw [mem_swapBlock]; exact hqt

/-- Pairs with no point in `S` keep their status. -/
lemma KClosed.used_switch_of_not_mem (hK : KClosed B S a b) {p q : V} (hp : p ∉ S)
    (hq : q ∉ S) (hpq : p ≠ q) : Used (switch B S a b) p q ↔ Used B p q := by
  have ha := hK.a_nmem
  have hb := hK.b_nmem
  constructor
  · rintro ⟨t, ht, hpt, hqt⟩
    have ht' := (mem_switch ha hb).mp ht
    unfold switchFun at ht'
    by_cases hn : (t ∩ S).Nonempty
    · rw [if_pos hn] at ht'
      have hn0 := (nonempty_swapBlock_inter (t := t) ha hb).mpr hn
      obtain ⟨ha0, hb0⟩ := hK.ab_nmem ht' hn0 ((Equiv.swap a b).injective.ne hpq)
        (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hpt)
        (by rw [mem_swapBlock, Equiv.swap_apply_self]; exact hqt)
        (by rwa [swap_mem_iff ha hb]) (by rwa [swap_mem_iff ha hb])
      have hat : a ∉ t := fun h => hb0 (by rw [mem_swapBlock, Equiv.swap_apply_right]; exact h)
      have hbt : b ∉ t := fun h => ha0 (by rw [mem_swapBlock, Equiv.swap_apply_left]; exact h)
      rw [swapBlock_eq_self hat hbt] at ht'
      exact ⟨t, ht', hpt, hqt⟩
    · rw [if_neg hn] at ht'
      exact ⟨t, ht', hpt, hqt⟩
  · rintro ⟨t, ht, hpt, hqt⟩
    refine ⟨t, ?_, hpt, hqt⟩
    rw [mem_switch ha hb]
    unfold switchFun
    by_cases hn : (t ∩ S).Nonempty
    · rw [if_pos hn]
      obtain ⟨hat, hbt⟩ := hK.ab_nmem ht hn hpq hpt hqt hp hq
      rw [swapBlock_eq_self hat hbt]
      exact ht
    · rw [if_neg hn]
      exact ht

/-- Pairs avoiding both colours keep their status. -/
lemma KClosed.used_switch_of_ne (hK : KClosed B S a b) {p q : V} (hpa : p ≠ a) (hpb : p ≠ b)
    (hqa : q ≠ a) (hqb : q ≠ b) (hpq : p ≠ q) : Used (switch B S a b) p q ↔ Used B p q := by
  by_cases hp : p ∈ S
  · rw [hK.used_switch_of_mem hp, Equiv.swap_apply_of_ne_of_ne hqa hqb]
  by_cases hq : q ∈ S
  · rw [used_comm, hK.used_switch_of_mem hq, Equiv.swap_apply_of_ne_of_ne hpa hpb, used_comm]
  exact hK.used_switch_of_not_mem hp hq hpq

lemma KClosed.leave_switch_of_ne (hK : KClosed B S a b) {p q : V} (hpa : p ≠ a) (hpb : p ≠ b)
    (hqa : q ≠ a) (hqb : q ≠ b) (h : Leave B p q) : Leave (switch B S a b) p q :=
  ⟨h.1, fun hu => h.2 ((hK.used_switch_of_ne hpa hpb hqa hqb h.1).mp hu)⟩

lemma KClosed.leave_switch_of_not_mem (hK : KClosed B S a b) {p q : V} (hp : p ∉ S)
    (hq : q ∉ S) (h : Leave B p q) : Leave (switch B S a b) p q :=
  ⟨h.1, fun hu => h.2 ((hK.used_switch_of_not_mem hp hq h.1).mp hu)⟩

lemma KClosed.mem_switch_of_not_mem (hK : KClosed B S a b) {t : Finset V} (ht : t ∈ B)
    (hat : a ∉ t) (hbt : b ∉ t) : t ∈ switch B S a b := by
  rw [mem_switch hK.a_nmem hK.b_nmem]
  unfold switchFun
  split_ifs
  · rw [swapBlock_eq_self hat hbt]; exact ht
  · exact ht

lemma KClosed.mem_switch_of_disjoint (hK : KClosed B S a b) {t : Finset V} (ht : t ∈ B)
    (hd : ∀ x ∈ t, x ∉ S) : t ∈ switch B S a b := by
  rw [mem_switch hK.a_nmem hK.b_nmem]
  unfold switchFun
  have hn : ¬ (t ∩ S).Nonempty := by
    rintro ⟨x, hx⟩
    exact hd x (mem_inter.mp hx).1 (mem_inter.mp hx).2
  rw [if_neg hn]
  exact ht

/-- A switch with both colours outside `U` is a repacking. -/
lemma KClosed.profile_switch (hK : KClosed B S a b) {U : Finset V} (haU : a ∉ U)
    (hbU : b ∉ U) : profile U (switch B S a b) = profile U B := by
  have ha := hK.a_nmem
  have hb := hK.b_nmem
  have hinj : Set.InjOn (switchFun S a b) (B : Set (Finset V)) := by
    intro t _ s _ h
    have h' := congrArg (switchFun S a b) h
    rwa [switchFun_switchFun ha hb, switchFun_switchFun ha hb] at h'
  unfold profile switch
  rw [image_val_of_injOn hinj, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro t _
  show switchFun S a b t ∩ U = t ∩ U
  unfold switchFun
  split_ifs
  · ext x
    rw [mem_inter, mem_inter, mem_swapBlock]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Equiv.swap_apply_of_ne_of_ne (fun h : x = a => haU (h ▸ h2))
        (fun h : x = b => hbU (h ▸ h2))] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [Equiv.swap_apply_of_ne_of_ne (fun h : x = a => haU (h ▸ h2))
        (fun h : x = b => hbU (h ▸ h2))]
      exact ⟨h1, h2⟩
  · rfl

end Switch

/-! ## Kempe graph and components -/

section Kempe

variable {V : Type*} [DecidableEq V]

/-- The `(a, b)`-Kempe graph: points other than `a`, `b` joined when a block contains both and
one of the colours. Its components are the alternating `(a, b)`-paths of the paper. -/
def kGraph (B : Finset (Finset V)) (a b : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ ∃ t ∈ B, x ∈ t ∧ y ∈ t ∧ (a ∈ t ∨ b ∈ t)
  symm := ⟨by
    intro x y h
    obtain ⟨h1, h2, h3, h4, h5, t, ht, hx, hy, hab⟩ := h
    exact ⟨h1.symm, h4, h5, h2, h3, t, ht, hy, hx, hab⟩⟩
  loopless := ⟨by
    intro x h
    exact h.1 rfl⟩

lemma kGraph_reach_prop {B : Finset (Finset V)} (hB : IsPSTS B) {a b x : V} (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hx : ∀ t ∈ B, x ∈ t → a ∈ t → b ∉ t) {y : V}
    (hy : (kGraph B a b).Reachable x y) :
    y ≠ a ∧ y ≠ b ∧ ∀ t ∈ B, y ∈ t → a ∈ t → b ∉ t := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hy
  induction hy with
  | refl => exact ⟨hxa, hxb, hx⟩
  | @tail y' z _ hadj _ =>
    obtain ⟨hne, hya, hyb, hza, hzb, t, ht, hyt, hzt, habt⟩ := hadj
    refine ⟨hza, hzb, fun s hs hzs has hbs => ?_⟩
    rcases habt with hat | hbt
    · have hts := hB.eq_of_pair t ht s hs z a hza hzt hat hzs has
      rw [← hts] at hbs
      exact four_false (hB.card_eq t ht) hyt hzt hat hbs hne hya hyb hza hzb hab
    · have hts := hB.eq_of_pair t ht s hs z b hzb hzt hbt hzs hbs
      rw [← hts] at has
      exact four_false (hB.card_eq t ht) hyt hzt has hbt hne hya hyb hza hzb hab

/-- A vertex of the Kempe graph has at most one neighbour per colour it does not miss. -/
lemma kGraph_card_nbrs {B : Finset (Finset V)} (hB : IsPSTS B) {a b v : V} (s : Finset V)
    (hs : ∀ w ∈ s, (kGraph B a b).Adj v w) (T : Finset V)
    (hT : ∀ e, (e = a ∨ e = b) → Used B v e → e ∈ T) : s.card ≤ T.card := by
  classical
  let f : V → V := fun w => if ∃ t ∈ B, v ∈ t ∧ w ∈ t ∧ a ∈ t then a else b
  have hf : ∀ w ∈ s, ∃ t ∈ B, v ∈ t ∧ w ∈ t ∧ f w ∈ t ∧ (f w = a ∨ f w = b) := by
    intro w hw
    obtain ⟨-, -, -, -, -, t, ht, hvt, hwt, habt⟩ := hs w hw
    by_cases h : ∃ t ∈ B, v ∈ t ∧ w ∈ t ∧ a ∈ t
    · obtain ⟨t', ht', h1, h2, h3⟩ := id h
      have hfa : f w = a := if_pos h
      rw [hfa]
      exact ⟨t', ht', h1, h2, h3, Or.inl rfl⟩
    · have hfb : f w = b := if_neg h
      rw [hfb]
      rcases habt with hat | hbt
      · exact absurd ⟨t, ht, hvt, hwt, hat⟩ h
      · exact ⟨t, ht, hvt, hwt, hbt, Or.inr rfl⟩
  apply card_le_card_of_injOn f
  · intro w hw
    obtain ⟨t, ht, hvt, -, hft, hfab⟩ := hf w hw
    exact hT (f w) hfab ⟨t, ht, hvt, hft⟩
  · intro w1 hw1 w2 hw2 hfw
    obtain ⟨t1, ht1, hv1, hw1t, hf1, hfab⟩ := hf w1 hw1
    obtain ⟨t2, ht2, hv2, hw2t, hf2, -⟩ := hf w2 hw2
    obtain ⟨hne1, hva, hvb, hw1a, hw1b, -⟩ := hs w1 hw1
    obtain ⟨hne2, -, -, hw2a, hw2b, -⟩ := hs w2 hw2
    rw [← hfw] at hf2
    have hvf : v ≠ f w1 := by rcases hfab with h | h <;> rw [h] <;> assumption
    have hw1f : w1 ≠ f w1 := by rcases hfab with h | h <;> rw [h] <;> assumption
    have hw2f : w2 ≠ f w1 := by rcases hfab with h | h <;> rw [h] <;> assumption
    exact hB.eq_third ht1 ht2 hvf hv1 hf1 hv2 hf2 hw1t hw2t hne1.symm hw1f hne2.symm hw2f

lemma kGraph_card_bounds {B : Finset (Finset V)} (hB : IsPSTS B) {a b v : V} (s : Finset V)
    (hs : ∀ w ∈ s, (kGraph B a b).Adj v w) :
    s.card ≤ 2 ∧ (¬ Used B v a → s.card ≤ 1) ∧ (¬ Used B v b → s.card ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := kGraph_card_nbrs hB s hs {a, b} (fun e he _ => by
      rcases he with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _))
    exact h.trans card_le_two
  · intro hva
    have h := kGraph_card_nbrs hB s hs {b} (fun e he hu => by
      rcases he with rfl | rfl
      · exact absurd hu hva
      · exact mem_singleton_self _)
    rwa [card_singleton] at h
  · intro hvb
    have h := kGraph_card_nbrs hB s hs {a} (fun e he hu => by
      rcases he with rfl | rfl
      · exact mem_singleton_self _
      · exact absurd hu hvb)
    rwa [card_singleton] at h

/-- In a finite graph of maximum degree at most two, a connected component has at most two
vertices of degree at most one (the endpoints of a path). -/
lemma no_three_low {α : Type*} [Fintype α] (Γ : SimpleGraph α)
    (hdeg : ∀ v (s : Finset α), (∀ w ∈ s, Γ.Adj v w) → s.card ≤ 2)
    {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq : Γ.Reachable p q) (hr : Γ.Reachable p r)
    (lp : ∀ s : Finset α, (∀ w ∈ s, Γ.Adj p w) → s.card ≤ 1)
    (lq : ∀ s : Finset α, (∀ w ∈ s, Γ.Adj q w) → s.card ≤ 1)
    (lr : ∀ s : Finset α, (∀ w ∈ s, Γ.Adj r w) → s.card ≤ 1) : False := by
  classical
  obtain ⟨C, hC⟩ : ∃ C, C = Γ.connectedComponentMk p := ⟨_, rfl⟩
  have hpC : p ∈ C.supp := (C.mem_supp_iff p).mpr hC.symm
  have hqC : q ∈ C.supp :=
    (C.mem_supp_iff q).mpr ((SimpleGraph.ConnectedComponent.sound hq.symm).trans hC.symm)
  have hrC : r ∈ C.supp :=
    (C.mem_supp_iff r).mpr ((SimpleGraph.ConnectedComponent.sound hr.symm).trans hC.symm)
  have hconn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
  have h2 := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have transfer : ∀ (v : C) (n : ℕ),
      (∀ s : Finset α, (∀ w ∈ s, Γ.Adj v.1 w) → s.card ≤ n) →
        C.toSimpleGraph.degree v ≤ n := by
    intro v n hn
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h := hn ((C.toSimpleGraph.neighborFinset v).map (Function.Embedding.subtype _)) (by
      intro w hw
      rw [mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      rw [SimpleGraph.mem_neighborFinset] at hw'
      exact C.toSimpleGraph_hom.map_adj hw')
    rwa [card_map] at h
  have hsum : ∑ v : C, (C.toSimpleGraph.degree v + if (v.1 = p ∨ v.1 = q ∨ v.1 = r) then 1 else 0)
      ≤ ∑ _v : C, 2 := by
    apply sum_le_sum
    intro v _
    split_ifs with h
    · rcases h with h | h | h
      · have h' := transfer v 1 (by rw [h]; exact lp)
        omega
      · have h' := transfer v 1 (by rw [h]; exact lq)
        omega
      · have h' := transfer v 1 (by rw [h]; exact lr)
        omega
    · have h' := transfer v 2 (hdeg v.1)
      omega
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hsum
  have h3 : 3 ≤ ∑ v : C, (if (v.1 = p ∨ v.1 = q ∨ v.1 = r) then 1 else 0) := by
    have hT : ({⟨p, hpC⟩, ⟨q, hqC⟩, ⟨r, hrC⟩} : Finset C).card = 3 :=
      card_eq_three.mpr ⟨⟨p, hpC⟩, ⟨q, hqC⟩, ⟨r, hrC⟩,
        fun h => hpq (congrArg Subtype.val h), fun h => hpr (congrArg Subtype.val h),
        fun h => hqr (congrArg Subtype.val h), rfl⟩
    calc 3 = ∑ v ∈ ({⟨p, hpC⟩, ⟨q, hqC⟩, ⟨r, hrC⟩} : Finset C),
          (if (v.1 = p ∨ v.1 = q ∨ v.1 = r) then 1 else 0) := by
            rw [sum_congr rfl (g := fun _ => 1)]
            · rw [sum_const, smul_eq_mul, mul_one, hT]
            · intro v hv
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with h | h | h <;> rw [h] <;> simp
      _ ≤ ∑ v : C, (if (v.1 = p ∨ v.1 = q ∨ v.1 = r) then 1 else 0) :=
            sum_le_sum_of_subset (subset_univ _)
  omega

variable [Fintype V]

open Classical in
/-- The Kempe component of `x` for the colours `a`, `b`. -/
noncomputable def kComp (B : Finset (Finset V)) (a b x : V) : Finset V :=
  Finset.univ.filter (fun y => (kGraph B a b).Reachable x y)

lemma mem_kComp {B : Finset (Finset V)} {a b x y : V} :
    y ∈ kComp B a b x ↔ (kGraph B a b).Reachable x y := by
  unfold kComp
  simp

lemma kComp_closed {B : Finset (Finset V)} (hB : IsPSTS B) {a b x : V} (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hx : ∀ t ∈ B, x ∈ t → a ∈ t → b ∉ t) :
    KClosed B (kComp B a b x) a b := by
  have P : ∀ y, y ∈ kComp B a b x → y ≠ a ∧ y ≠ b ∧ ∀ t ∈ B, y ∈ t → a ∈ t → b ∉ t :=
    fun y hy => kGraph_reach_prop hB hab hxa hxb hx (mem_kComp.mp hy)
  refine ⟨hab, fun h => (P a h).1 rfl, fun h => (P b h).2.1 rfl, ?_⟩
  rintro t ht ⟨y0, hy0⟩ habt
  obtain ⟨hy0t, hy0S⟩ := mem_inter.mp hy0
  obtain ⟨hy0a, hy0b, hy0ab⟩ := P y0 hy0S
  refine ⟨fun h => hy0ab t ht hy0t h.1 h.2, fun y hy => ?_⟩
  by_cases hya : y = a
  · exact Or.inl hya
  by_cases hyb : y = b
  · exact Or.inr (Or.inl hyb)
  by_cases hyy0 : y = y0
  · exact Or.inr (Or.inr (hyy0 ▸ hy0S))
  right; right
  rw [mem_kComp] at hy0S ⊢
  have hadj : (kGraph B a b).Adj y0 y := ⟨Ne.symm hyy0, hy0a, hy0b, hya, hyb, t, ht, hy0t, hy, habt⟩
  exact hy0S.trans hadj.reachable

lemma self_mem_kComp {B : Finset (Finset V)} {a b x : V} : x ∈ kComp B a b x :=
  mem_kComp.mpr (SimpleGraph.Reachable.refl _)

/-- Three distinct points each missing one of the colours never share a Kempe component
(the alternating path of the paper has only two ends). -/
lemma kComp_no_three {B : Finset (Finset V)} (hB : IsPSTS B) {a b p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq : q ∈ kComp B a b p) (hr : r ∈ kComp B a b p)
    (lp : ¬ Used B p a ∨ ¬ Used B p b) (lq : ¬ Used B q a ∨ ¬ Used B q b)
    (lr : ¬ Used B r a ∨ ¬ Used B r b) : False := by
  have low : ∀ v, (¬ Used B v a ∨ ¬ Used B v b) →
      ∀ s : Finset V, (∀ w ∈ s, (kGraph B a b).Adj v w) → s.card ≤ 1 := by
    intro v hv s hs
    rcases hv with h | h
    · exact (kGraph_card_bounds hB s hs).2.1 h
    · exact (kGraph_card_bounds hB s hs).2.2 h
  exact no_three_low (kGraph B a b) (fun v s hs => (kGraph_card_bounds hB s hs).1)
    hpq hpr hqr (mem_kComp.mp hq) (mem_kComp.mp hr) (low p lp) (low q lq) (low r lr)

end Kempe

/-! ## Relabelling -/

section Relabel

variable {V : Type*} [DecidableEq V]

/-- Apply a permutation of the points to every block. -/
def relabel (σ : Equiv.Perm V) (B : Finset (Finset V)) : Finset (Finset V) :=
  B.map ⟨Finset.map σ.toEmbedding, Finset.map_injective _⟩

lemma map_mem_relabel {σ : Equiv.Perm V} {B : Finset (Finset V)} {t : Finset V} :
    t.map σ.toEmbedding ∈ relabel σ B ↔ t ∈ B := by
  unfold relabel
  rw [mem_map]
  constructor
  · rintro ⟨s, hs, hst⟩
    have hst' : s.map σ.toEmbedding = t.map σ.toEmbedding := hst
    rw [Finset.map_inj] at hst'
    rwa [← hst']
  · intro ht
    exact ⟨t, ht, rfl⟩

lemma IsPSTS.relabel_isPSTS {B : Finset (Finset V)} (hB : IsPSTS B) (σ : Equiv.Perm V) :
    IsPSTS (relabel σ B) := by
  refine ⟨⟨_, ?_, ?_⟩, rfl⟩
  · intro t ht
    change t ∈ B.map ⟨Finset.map σ.toEmbedding, Finset.map_injective _⟩ at ht
    rw [mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    show (s.map σ.toEmbedding).card = 3
    rw [card_map]
    exact hB.card_eq s hs
  · intro t s x y ht hs hxy hxt hyt hxs hys
    change t ∈ B.map ⟨Finset.map σ.toEmbedding, Finset.map_injective _⟩ at ht
    change s ∈ B.map ⟨Finset.map σ.toEmbedding, Finset.map_injective _⟩ at hs
    rw [mem_map] at ht hs
    obtain ⟨t0, ht0, rfl⟩ := ht
    obtain ⟨s0, hs0, rfl⟩ := hs
    have hxt' : x ∈ t0.map σ.toEmbedding := hxt
    have hyt' : y ∈ t0.map σ.toEmbedding := hyt
    have hxs' : x ∈ s0.map σ.toEmbedding := hxs
    have hys' : y ∈ s0.map σ.toEmbedding := hys
    rw [mem_map_equiv] at hxt' hyt' hxs' hys'
    show t0.map σ.toEmbedding = s0.map σ.toEmbedding
    rw [hB.eq_of_pair t0 ht0 s0 hs0 _ _ (σ.symm.injective.ne hxy) hxt' hyt' hxs' hys']

lemma profile_relabel {U : Finset V} (σ : Equiv.Perm V) (hσ : ∀ x ∈ U, σ x = x)
    (B : Finset (Finset V)) : profile U (relabel σ B) = profile U B := by
  unfold profile relabel
  rw [map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro t _
  show t.map σ.toEmbedding ∩ U = t ∩ U
  ext x
  rw [mem_inter, mem_inter, mem_map_equiv]
  constructor
  · rintro ⟨h1, h2⟩
    have h : σ.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hσ x h2).symm
    rw [h] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h : σ.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hσ x h2).symm
    rw [h]
    exact ⟨h1, h2⟩

lemma relabel_insert (σ : Equiv.Perm V) (T : Finset V) (B : Finset (Finset V)) :
    relabel σ (insert T B) = insert (T.map σ.toEmbedding) (relabel σ B) := by
  unfold relabel
  rw [map_insert]
  rfl

end Relabel

/-! ## Lemma 4.2 (indexed form) -/

section Lemma42

variable {V : Type*} [DecidableEq V]

/-- Removing blocks `O` through `c` and adding blocks `N` through `c`: a PSTS again when the
new pairs are unused, new blocks meet only in `c`, and every old block through `c` meeting a
new point is removed. -/
theorem rematch {B : Finset (Finset V)} (hB : IsPSTS B) {c : V} {O N : Finset (Finset V)}
    (hN3 : ∀ s ∈ N, s.card = 3)
    (hNfree : ∀ s ∈ N, ∀ x ∈ s, ∀ y ∈ s, x ≠ c → y ≠ c → x ≠ y → ¬ Used B x y)
    (hNdisj : ∀ s ∈ N, ∀ s' ∈ N, ∀ x, x ∈ s → x ∈ s' → x ≠ c → s = s')
    (hNO : ∀ s ∈ N, ∀ x ∈ s, x ≠ c → ∀ t ∈ B, c ∈ t → x ∈ t → t ∈ O) :
    IsPSTS ((B \ O) ∪ N) := by
  have cross : ∀ t ∈ B \ O, ∀ s ∈ N, ∀ x y : V, x ≠ y → x ∈ t → y ∈ t → x ∈ s → y ∈ s →
      False := by
    intro t ht s hs x y hxy hxt hyt hxs hys
    obtain ⟨htB, htO⟩ := mem_sdiff.mp ht
    by_cases hxc : x = c
    · rw [hxc] at hxt hxy
      exact htO (hNO s hs y hys (Ne.symm hxy) t htB hxt hyt)
    by_cases hyc : y = c
    · rw [hyc] at hyt hxy
      exact htO (hNO s hs x hxs hxy t htB hyt hxt)
    exact hNfree s hs x hxs y hys hxc hyc hxy ⟨t, htB, hxt, hyt⟩
  refine ⟨⟨_, ?_, ?_⟩, rfl⟩
  · intro t ht
    rcases mem_union.mp ht with h | h
    · exact hB.card_eq t (mem_sdiff.mp h).1
    · exact hN3 t h
  · intro t s x y ht hs hxy hxt hyt hxs hys
    rcases mem_union.mp ht with h1 | h1 <;> rcases mem_union.mp hs with h2 | h2
    · exact hB.eq_of_pair t (mem_sdiff.mp h1).1 s (mem_sdiff.mp h2).1 x y hxy hxt hyt hxs hys
    · exact (cross t h1 s h2 x y hxy hxt hyt hxs hys).elim
    · exact (cross s h2 t h1 x y hxy hxs hys hxt hyt).elim
    · by_cases hxc : x = c
      · have hyc : y ≠ c := fun h => hxy (hxc.trans h.symm)
        exact hNdisj t h1 s h2 y hyt hys hyc
      · exact hNdisj t h1 s h2 x hxt hxs hxc

/-- Data of Lemma 4.2 in indexed form. The cycle of the paper is
`(a 1, b 1, c, d, b m, a (m-1), b (m-1), ..., a 2, b 2)`: the red edges are
`a i b (i+1)` (blocks `{c, a i, b (i+1)}`), the black edges `a i b i` and `d b m`. -/
structure ChainData (U : Finset V) (B : Finset (Finset V)) (c : V) (m : ℕ) (a b : ℕ → V)
    (d : V) : Prop where
  two_le : 2 ≤ m
  red : ∀ i, 1 ≤ i → i < m → ({c, a i, b (i + 1)} : Finset V) ∈ B
  black : ∀ i, 1 ≤ i → i < m → Leave B (a i) (b i)
  last : Leave B d (b m)
  b1c : Leave B (b 1) c
  cd : Leave B c d
  aU : ∀ i, 1 ≤ i → i < m → a i ∉ U
  dU : d ∉ U
  bU : ∀ i, 1 ≤ i → i ≤ m → b i ∈ U
  a_inj : ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j < m → a i = a j → i = j
  d_ne : ∀ i, 1 ≤ i → i < m → a i ≠ d
  b_inj : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → b i = b j → i = j

/-- **Lemma 4.2** (indexed form): replace the blocks `{c, a i, b (i+1)}` by
`{c, a (i+1), b (i+1)}` (with `d` for `a m`) and add `{a 1, b 1, c}`. -/
theorem chain42 {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B) {c d : V} {m : ℕ}
    {a b : ℕ → V} (h : ChainData U B c m a b d) : Extends U B ({a 1, b 1, c} : Finset V) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → V, ∀ j, e j = if j = m then d else a j := ⟨_, fun _ => rfl⟩
  have he_lt : ∀ j, j < m → e j = a j := fun j hj => by rw [he, if_neg (by omega)]
  have he_m : e m = d := by rw [he, if_pos rfl]
  have hm := h.two_le
  -- distinctness facts
  have tri : ∀ i, 1 ≤ i → i < m → c ≠ a i ∧ c ≠ b (i + 1) ∧ a i ≠ b (i + 1) := fun i h1 h2 =>
    ne_of_card_triple (hB.card_eq _ (h.red i h1 h2))
  have eU : ∀ j, 2 ≤ j → j ≤ m → e j ∉ U := by
    intro j h1 h2
    rcases Nat.lt_or_ge j m with hj | hj
    · rw [he_lt j hj]; exact h.aU j (by omega) hj
    · rw [show j = m by omega, he_m]; exact h.dU
  have ce : ∀ j, 2 ≤ j → j ≤ m → c ≠ e j := by
    intro j h1 h2
    rcases Nat.lt_or_ge j m with hj | hj
    · rw [he_lt j hj]; exact (tri j (by omega) hj).1
    · rw [show j = m by omega, he_m]; exact h.cd.1
  have e_inj : ∀ i j, 2 ≤ i → i ≤ m → 2 ≤ j → j ≤ m → e i = e j → i = j := by
    intro i j hi1 hi2 hj1 hj2 hij
    rcases Nat.lt_or_ge i m with hi | hi <;> rcases Nat.lt_or_ge j m with hj | hj
    · rw [he_lt i hi, he_lt j hj] at hij
      exact h.a_inj i j (by omega) hi (by omega) hj hij
    · rw [he_lt i hi, show j = m by omega, he_m] at hij
      exact absurd hij (h.d_ne i (by omega) hi)
    · rw [he_lt j hj, show i = m by omega, he_m] at hij
      exact absurd hij.symm (h.d_ne j (by omega) hj)
    · omega
  have blackE : ∀ j, 2 ≤ j → j ≤ m → Leave B (e j) (b j) := by
    intro j h1 h2
    rcases Nat.lt_or_ge j m with hj | hj
    · rw [he_lt j hj]; exact h.black j (by omega) hj
    · rw [show j = m by omega, he_m]; exact h.last
  have eb : ∀ i j, 2 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → e i ≠ b j := by
    intro i j h1 h2 h3 h4 hij
    exact eU i h1 h2 (hij ▸ h.bU j h3 h4)
  have ab : ∀ i j, 1 ≤ i → i < m → 1 ≤ j → j ≤ m → a i ≠ b j := by
    intro i j h1 h2 h3 h4 hij
    exact h.aU i h1 h2 (hij ▸ h.bU j h3 h4)
  have cb : ∀ j, 1 ≤ j → j ≤ m → c ≠ b j := by
    intro j h1 h2
    rcases Nat.eq_or_lt_of_le h1 with hj | hj
    · rw [← hj]; exact h.b1c.1.symm
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact (tri i (by omega) (by omega)).2.1
  -- the old and new blocks
  let O : Finset (Finset V) := (Ico 1 m).image (fun i => ({c, a i, b (i + 1)} : Finset V))
  let N : Finset (Finset V) := (Ico 1 m).image (fun i => ({c, e (i + 1), b (i + 1)} : Finset V))
  have hOsub : O ⊆ B := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    rw [mem_Ico] at hi
    exact h.red i hi.1 hi.2
  have redO : ∀ i, 1 ≤ i → i < m → ({c, a i, b (i + 1)} : Finset V) ∈ O := fun i h1 h2 =>
    mem_image.mpr ⟨i, mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
  have hN : IsPSTS ((B \ O) ∪ N) := by
    apply rematch hB (c := c)
    · intro s hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      rw [mem_Ico] at hi
      exact card_eq_three.mpr ⟨c, e (i + 1), b (i + 1), ce (i + 1) (by omega) (by omega),
        cb (i + 1) (by omega) (by omega), eb (i + 1) (i + 1) (by omega) (by omega) (by omega)
        (by omega), rfl⟩
    · intro s hs x hx y hy hxc hyc hxy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      rw [mem_Ico] at hi
      have hl := blackE (i + 1) (by omega) (by omega)
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with hx | hx | hx
      · exact absurd hx hxc
      · rcases hy with hy | hy | hy
        · exact absurd hy hyc
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx, hy]; exact hl.2
      · rcases hy with hy | hy | hy
        · exact absurd hy hyc
        · rw [hx, hy, used_comm]; exact hl.2
        · exact absurd (hx.trans hy.symm) hxy
    · intro s hs s' hs' x hx hx' hxc
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hs'
      rw [mem_Ico] at hi hj
      have hij : i = j := by
        simp only [mem_insert, mem_singleton] at hx hx'
        rcases hx with hx | hx | hx
        · exact absurd hx hxc
        · rcases hx' with hx' | hx' | hx'
          · exact absurd hx' hxc
          · have := e_inj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
              (hx.symm.trans hx')
            omega
          · exact absurd (hx.symm.trans hx') (eb (i + 1) (j + 1) (by omega) (by omega)
              (by omega) (by omega))
        · rcases hx' with hx' | hx' | hx'
          · exact absurd hx' hxc
          · exact absurd (hx'.symm.trans hx) (eb (j + 1) (i + 1) (by omega) (by omega)
              (by omega) (by omega))
          · have := h.b_inj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
              (hx.symm.trans hx')
            omega
      rw [hij]
    · intro s hs x hx hxc t ht hct hxt
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      rw [mem_Ico] at hi
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · exact absurd hx hxc
      · rcases Nat.lt_or_ge (i + 1) m with him | him
        · rw [hx, he_lt (i + 1) him] at hxt
          have hr := h.red (i + 1) (by omega) him
          have := hB.eq_of_pair t ht _ hr c (a (i + 1)) (tri (i + 1) (by omega) him).1 hct hxt
            (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
          rw [this]
          exact redO (i + 1) (by omega) him
        · rw [hx, show i + 1 = m by omega, he_m] at hxt
          exact absurd ⟨t, ht, hct, hxt⟩ h.cd.2
      · rw [hx] at hxt
        have hr := h.red i hi.1 hi.2
        have := hB.eq_of_pair t ht _ hr c (b (i + 1)) (tri i hi.1 hi.2).2.1 hct hxt
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        rw [this]
        exact redO i hi.1 hi.2
  -- the pairs of the new block {a 1, b 1, c} are unused
  have usedN : ∀ p q, Used ((B \ O) ∪ N) p q →
      (∃ t ∈ B, t ∉ O ∧ p ∈ t ∧ q ∈ t) ∨
      (∃ i, 1 ≤ i ∧ i < m ∧ p ∈ ({c, e (i + 1), b (i + 1)} : Finset V) ∧
        q ∈ ({c, e (i + 1), b (i + 1)} : Finset V)) := by
    rintro p q ⟨t, ht, hp, hq⟩
    rcases mem_union.mp ht with h1 | h1
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp h1
      exact Or.inl ⟨t, h1, h2, hp, hq⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
      rw [mem_Ico] at hi
      exact Or.inr ⟨i, hi.1, hi.2, hp, hq⟩
  have hca1 : c ≠ a 1 := (tri 1 le_rfl (by omega)).1
  have ha1U := h.aU 1 le_rfl (by omega)
  have hb1U := h.bU 1 le_rfl (by omega)
  have f1 : ¬ Used ((B \ O) ∪ N) (a 1) (b 1) := by
    intro hu
    rcases usedN _ _ hu with ⟨t, ht, -, h1, h2⟩ | ⟨i, hi1, hi2, h1, h2⟩
    · exact (h.black 1 le_rfl (by omega)).2 ⟨t, ht, h1, h2⟩
    · simp only [mem_insert, mem_singleton] at h2
      rcases h2 with h2 | h2 | h2
      · exact cb 1 le_rfl (by omega) h2.symm
      · exact eb (i + 1) 1 (by omega) (by omega) le_rfl (by omega) h2.symm
      · have := h.b_inj 1 (i + 1) le_rfl (by omega) (by omega) (by omega) h2
        omega
  have f2 : ¬ Used ((B \ O) ∪ N) (a 1) c := by
    intro hu
    rcases usedN _ _ hu with ⟨t, ht, htO, h1, h2⟩ | ⟨i, hi1, hi2, h1, h2⟩
    · have hr := h.red 1 le_rfl (by omega)
      have := hB.eq_of_pair t ht _ hr c (a 1) hca1 h2 h1 (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _))
      rw [this] at htO
      exact htO (redO 1 le_rfl (by omega))
    · simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1 | h1
      · exact hca1 h1.symm
      · rcases Nat.lt_or_ge (i + 1) m with him | him
        · rw [he_lt (i + 1) him] at h1
          have := h.a_inj 1 (i + 1) le_rfl (by omega) (by omega) him h1
          omega
        · rw [show i + 1 = m by omega, he_m] at h1
          exact h.d_ne 1 le_rfl (by omega) h1
      · exact ab 1 (i + 1) le_rfl (by omega) (by omega) (by omega) h1
  have f3 : ¬ Used ((B \ O) ∪ N) (b 1) c := by
    intro hu
    rcases usedN _ _ hu with ⟨t, ht, -, h1, h2⟩ | ⟨i, hi1, hi2, h1, h2⟩
    · exact h.b1c.2 ⟨t, ht, h1, h2⟩
    · simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1 | h1
      · exact cb 1 le_rfl (by omega) h1.symm
      · exact eb (i + 1) 1 (by omega) (by omega) le_rfl (by omega) h1.symm
      · have := h.b_inj 1 (i + 1) le_rfl (by omega) (by omega) (by omega) h1
        omega
  have hT : ({a 1, b 1, c} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨a 1, b 1, c, ab 1 1 le_rfl (by omega) le_rfl (by omega), hca1.symm,
      (cb 1 le_rfl (by omega)).symm, rfl⟩
  refine ⟨(B \ O) ∪ N, hN.insert_block hT (triple_free f1 f2 f3),
    not_mem_of_free hT (triple_free f1 f2 f3), ?_⟩
  -- profile
  have hdisj : Disjoint (B \ O) N := by
    rw [disjoint_left]
    intro t ht htN
    obtain ⟨i, hi, rfl⟩ := mem_image.mp htN
    rw [mem_Ico] at hi
    exact (blackE (i + 1) (by omega) (by omega)).2 ⟨_, (mem_sdiff.mp ht).1,
      mem_insert_of_mem (mem_insert_self _ _),
      mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  have hφ : Set.InjOn (fun i => ({c, a i, b (i + 1)} : Finset V)) (Ico 1 m : Set ℕ) := by
    intro i hi j hj hij
    rw [mem_coe, mem_Ico] at hi hj
    have hij' : ({c, a i, b (i + 1)} : Finset V) = {c, a j, b (j + 1)} := hij
    have hb : b (i + 1) ∈ ({c, a j, b (j + 1)} : Finset V) := by
      rw [← hij']; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with h1 | h1 | h1
    · exact absurd h1.symm (cb (i + 1) (by omega) (by omega))
    · exact absurd h1.symm (ab j (i + 1) hj.1 hj.2 (by omega) (by omega))
    · have := h.b_inj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) h1
      omega
  have hψ : Set.InjOn (fun i => ({c, e (i + 1), b (i + 1)} : Finset V)) (Ico 1 m : Set ℕ) := by
    intro i hi j hj hij
    rw [mem_coe, mem_Ico] at hi hj
    have hij' : ({c, e (i + 1), b (i + 1)} : Finset V) = {c, e (j + 1), b (j + 1)} := hij
    have hb : b (i + 1) ∈ ({c, e (j + 1), b (j + 1)} : Finset V) := by
      rw [← hij']; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with h1 | h1 | h1
    · exact absurd h1.symm (cb (i + 1) (by omega) (by omega))
    · exact absurd h1.symm (eb (j + 1) (i + 1) (by omega) (by omega) (by omega) (by omega))
    · have := h.b_inj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) h1
      omega
  have hprof : O.val.map (· ∩ U) = N.val.map (· ∩ U) := by
    show ((Ico 1 m).image _).val.map (· ∩ U) = ((Ico 1 m).image _).val.map (· ∩ U)
    rw [image_val_of_injOn hφ, image_val_of_injOn hψ, Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    have hi' : 1 ≤ i ∧ i < m := by rw [mem_val, mem_Ico] at hi; exact hi
    show ({c, a i, b (i + 1)} : Finset V) ∩ U = ({c, e (i + 1), b (i + 1)} : Finset V) ∩ U
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx | hx | hx, hxU⟩
      · exact ⟨Or.inl hx, hxU⟩
      · exact absurd (hx ▸ hxU) (h.aU i hi'.1 hi'.2)
      · exact ⟨Or.inr (Or.inr hx), hxU⟩
    · rintro ⟨hx | hx | hx, hxU⟩
      · exact ⟨Or.inl hx, hxU⟩
      · exact absurd (hx ▸ hxU) (eU (i + 1) (by omega) (by omega))
      · exact ⟨Or.inr (Or.inr hx), hxU⟩
  have hB' : B = (B \ O).disjUnion O sdiff_disjoint := by
    rw [disjUnion_eq_union, sdiff_union_of_subset hOsub]
  unfold profile
  rw [← disjUnion_eq_union _ _ hdisj]
  conv_rhs => rw [hB']
  show Multiset.map _ ((B \ O).val + N.val) = Multiset.map _ ((B \ O).val + O.val)
  rw [Multiset.map_add, Multiset.map_add, hprof]

end Lemma42

/-! ## Lemma 4.3 -/

section Lemma43

variable {V : Type*} [DecidableEq V]

/-- The state of the chain construction in the proof of Lemma 4.3 after reaching `b m`:
`a 0 = a₀`, the points `a 0, ..., a (m-1)` are distinct points of `W`, the points
`b 1, ..., b m` are distinct points of `U`, the red edges are `a i b (i+1)` and the black
edges `a i b i`. -/
structure Inv (U : Finset V) (B : Finset (Finset V)) (c : V) (m : ℕ) (a b : ℕ → V) : Prop where
  two_le : 2 ≤ m
  red : ∀ i, 1 ≤ i → i < m → ({c, a i, b (i + 1)} : Finset V) ∈ B
  black : ∀ i, 1 ≤ i → i < m → Leave B (a i) (b i)
  b1c : Leave B (b 1) c
  ca0 : Leave B c (a 0)
  aU : ∀ i, i < m → a i ∉ U
  bU : ∀ i, 1 ≤ i → i ≤ m → b i ∈ U
  a_inj : ∀ i j, i < m → j < m → a i = a j → i = j
  b_inj : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → b i = b j → i = j

lemma Inv.toChain {U : Finset V} {B : Finset (Finset V)} {c : V} {m : ℕ} {a b : ℕ → V}
    (hI : Inv U B c m a b) (d : V) (hlast : Leave B d (b m)) (hcd : Leave B c d) (hdU : d ∉ U)
    (hd : ∀ i, 1 ≤ i → i < m → a i ≠ d) : ChainData U B c m a b d where
  two_le := hI.two_le
  red := hI.red
  black := hI.black
  last := hlast
  b1c := hI.b1c
  cd := hcd
  aU := fun i _ h2 => hI.aU i h2
  dU := hdU
  bU := hI.bU
  a_inj := fun i j _ h2 _ h4 h => hI.a_inj i j h2 h4 h
  d_ne := hd
  b_inj := hI.b_inj

lemma Inv.cb {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B) {c : V} {m : ℕ}
    {a b : ℕ → V} (hI : Inv U B c m a b) : ∀ j, 1 ≤ j → j ≤ m → c ≠ b j := by
  intro j h1 h2
  rcases Nat.eq_or_lt_of_le h1 with hj | hj
  · rw [← hj]; exact hI.b1c.1.symm
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (ne_of_card_triple (hB.card_eq _ (hI.red i (by omega) (by omega)))).2.1

lemma Inv.ca {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B) {c : V} {m : ℕ}
    {a b : ℕ → V} (hI : Inv U B c m a b) : ∀ i, i < m → c ≠ a i := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · rw [h0]; exact hI.ca0.1
  · exact (ne_of_card_triple (hB.card_eq _ (hI.red i h0 hi))).1

lemma Inv.le_card [Fintype V] {U : Finset V} {B : Finset (Finset V)} {c : V} {m : ℕ}
    {a b : ℕ → V} (hI : Inv U B c m a b) : m ≤ Fintype.card V := by
  have h := card_le_card_of_injOn a (s := range m) (t := univ)
    (fun i _ => mem_coe.mpr (mem_univ _))
    (fun i hi j hj hij => hI.a_inj i j (by simpa using hi) (by simpa using hj) hij)
  simpa using h

variable [Fintype V]

/-- The repeat case of the proof of Lemma 4.3: `a m = a l` with `1 ≤ l ≤ m - 2`. -/
lemma switch_case {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B) {c : V} {m : ℕ}
    {a b : ℕ → V} (hI : Inv U B c m a b) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l + 1 < m)
    (hbm : Leave B (b m) (a l)) : Extends U B ({a 1, b 1, c} : Finset V) := by
  have hm := hI.two_le
  have ha0l : a 0 ≠ a l := fun h => by
    have := hI.a_inj 0 l (by omega) (by omega) h
    omega
  have hcl : ({c, a l, b (l + 1)} : Finset V) ∈ B := hI.red l hl1 (by omega)
  have hc_al : c ≠ a l := hI.ca hB l (by omega)
  have hc_a0 : c ≠ a 0 := hI.ca0.1
  have hbl : Leave B (a l) (b l) := hI.black l hl1 (by omega)
  have haU : ∀ i, i < m → a i ∉ U := hI.aU
  have hbU : ∀ i, 1 ≤ i → i ≤ m → b i ∈ U := hI.bU
  have hba : ∀ i j, 1 ≤ i → i ≤ m → j < m → b i ≠ a j := fun i j h1 h2 h3 h =>
    haU j h3 (h ▸ hbU i h1 h2)
  have hcb := hI.cb hB
  have hca := hI.ca hB
  have hai : ∀ i j, i < m → j < m → i ≠ j → a i ≠ a j := fun i j h1 h2 h3 h =>
    h3 (hI.a_inj i j h1 h2 h)
  have hU0 : a 0 ∉ U := haU 0 (by omega)
  have hUl : a l ∉ U := haU l (by omega)
  -- the Kempe component of b l for the colours a 0, a l
  have hKl : KClosed B (kComp B (a 0) (a l) (b l)) (a 0) (a l) :=
    kComp_closed hB ha0l (hba l 0 hl1 (by omega) (by omega)) (hba l l hl1 (by omega) (by omega))
      (fun t ht h1 _ h3 => hbl.2 ⟨t, ht, h3, h1⟩)
  have hblS : b l ∈ kComp B (a 0) (a l) (b l) := self_mem_kComp
  by_cases hcS : c ∈ kComp B (a 0) (a l) (b l)
  · -- the path from b l ends at c: switch the path from b m instead
    have hbmS : b m ∉ kComp B (a 0) (a l) (b l) := by
      intro hbmS
      exact kComp_no_three hB (p := b l) (q := c) (r := b m) (hcb l hl1 (by omega)).symm
        (fun h => by have := hI.b_inj l m hl1 (by omega) (by omega) le_rfl h; omega)
        (hcb m (by omega) le_rfl) hcS hbmS (Or.inr (fun hu => hbl.2 (used_comm.mp hu)))
        (Or.inl hI.ca0.2) (Or.inr hbm.2)
    have hKk : KClosed B (kComp B (a 0) (a l) (b m)) (a 0) (a l) :=
      kComp_closed hB ha0l (hba m 0 (by omega) le_rfl (by omega))
        (hba m l (by omega) le_rfl (by omega)) (fun t ht h1 _ h3 => hbm.2 ⟨t, ht, h1, h3⟩)
    have hcSk : c ∉ kComp B (a 0) (a l) (b m) := by
      intro h
      apply hbmS
      rw [mem_kComp] at h hcS ⊢
      exact hcS.trans h.symm
    have hblSk : b l ∉ kComp B (a 0) (a l) (b m) := by
      intro h
      apply hbmS
      rw [mem_kComp] at h ⊢
      exact h.symm
    have hbmSk : b m ∈ kComp B (a 0) (a l) (b m) := self_mem_kComp
    have hblp1 : b (l + 1) ∉ kComp B (a 0) (a l) (b m) := by
      intro h
      obtain ⟨-, hall⟩ := hKk.closed _ hcl ⟨b (l + 1), mem_inter.mpr
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), h⟩⟩
        (Or.inr (mem_insert_of_mem (mem_insert_self _ _)))
      rcases hall c (mem_insert_self _ _) with h' | h' | h'
      · exact hc_a0 h'
      · exact hc_al h'
      · exact hcSk h'
    refine Extends.of_profile (hKk.profile_switch hU0 hUl)
      (chain42 (m := m) (d := a 0) (hKk.isPSTS_switch hB) ?_)
    exact
      { two_le := hm
        red := by
          intro i h1 h2
          by_cases hil : i = l
          · rw [hil]
            apply hKk.mem_switch_of_disjoint hcl
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hcSk
            · exact hKk.b_nmem
            · exact hblp1
          · apply hKk.mem_switch_of_not_mem (hI.red i h1 h2)
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hc_a0.symm, hai 0 i (by omega) h2 (by omega),
                (hba (i + 1) 0 (by omega) (by omega) (by omega)).symm⟩
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hc_al.symm, hai l i (by omega) h2 (Ne.symm hil),
                (hba (i + 1) l (by omega) (by omega) (by omega)).symm⟩
        black := by
          intro i h1 h2
          by_cases hil : i = l
          · rw [hil]
            exact hKk.leave_switch_of_not_mem hKk.b_nmem hblSk hbl
          · exact hKk.leave_switch_of_ne (hai i 0 h2 (by omega) (by omega))
              (hai i l h2 (by omega) hil) (hba i 0 h1 (by omega) (by omega))
              (hba i l h1 (by omega) (by omega)) (hI.black i h1 h2)
        last := by
          refine ⟨(hba m 0 (by omega) le_rfl (by omega)).symm, fun hu => ?_⟩
          change Used _ (a 0) (b m) at hu
          rw [used_comm, hKk.used_switch_of_mem hbmSk, Equiv.swap_apply_left] at hu
          exact hbm.2 hu
        b1c := hKk.leave_switch_of_ne (hba 1 0 le_rfl (by omega) (by omega))
          (hba 1 l le_rfl (by omega) (by omega)) hc_a0 hc_al hI.b1c
        cd := hKk.leave_switch_of_not_mem hcSk hKk.a_nmem hI.ca0
        aU := fun i _ h2 => haU i h2
        dU := hU0
        bU := hbU
        a_inj := fun i j _ h2 _ h4 h => hI.a_inj i j h2 h4 h
        d_ne := fun i h1 h2 => hai i 0 h2 (by omega) (by omega)
        b_inj := hI.b_inj }
  · -- the path from b l does not end at c: switch it
    have hK := hKl
    rcases Nat.eq_or_lt_of_le hl1 with hl | hl
    · -- l = 1: the printed proof adds {b 1, c, a 0}; relabel a 0 and a 1 afterwards
      subst hl
      have hB1 : IsPSTS (switch B (kComp B (a 0) (a 1) (b 1)) (a 0) (a 1)) :=
        hK.isPSTS_switch hB
      have g1 : ¬ Used (switch B (kComp B (a 0) (a 1) (b 1)) (a 0) (a 1)) (a 0) (b 1) := by
        intro hu
        rw [used_comm, hK.used_switch_of_mem hblS, Equiv.swap_apply_left] at hu
        exact hbl.2 (used_comm.mp hu)
      have g2 : ¬ Used (switch B (kComp B (a 0) (a 1) (b 1)) (a 0) (a 1)) (a 0) c := by
        intro hu
        rw [hK.used_switch_of_not_mem hK.a_nmem hcS hc_a0.symm] at hu
        exact hI.ca0.2 (used_comm.mp hu)
      have g3 : ¬ Used (switch B (kComp B (a 0) (a 1) (b 1)) (a 0) (a 1)) (b 1) c :=
        (hK.leave_switch_of_ne (hba 1 0 le_rfl (by omega) (by omega))
          (hba 1 1 le_rfl (by omega) (by omega)) hc_a0 hc_al hI.b1c).2
      have h01 : a 0 ≠ b 1 := (hba 1 0 le_rfl (by omega) (by omega)).symm
      have hT : ({a 0, b 1, c} : Finset V).card = 3 :=
        card_eq_three.mpr ⟨a 0, b 1, c, h01, hc_a0.symm, (hcb 1 le_rfl (by omega)).symm, rfl⟩
      have hσU : ∀ x ∈ U, Equiv.swap (a 0) (a 1) x = x := fun x hx =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hU0 (h ▸ hx)) (fun h => hUl (h ▸ hx))
      have hσT : ({a 0, b 1, c} : Finset V).map (Equiv.swap (a 0) (a 1)).toEmbedding =
          {a 1, b 1, c} := by
        simp only [map_insert, map_singleton, Equiv.coe_toEmbedding]
        rw [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h01.symm (hba 1 1 le_rfl (by omega) (by omega)),
          Equiv.swap_apply_of_ne_of_ne hc_a0 hc_al]
      refine ⟨relabel (Equiv.swap (a 0) (a 1))
        (switch B (kComp B (a 0) (a 1) (b 1)) (a 0) (a 1)), ?_, ?_, ?_⟩
      · rw [← hσT, ← relabel_insert]
        exact (hB1.insert_block hT (triple_free g1 g2 g3)).relabel_isPSTS _
      · rw [← hσT, map_mem_relabel]
        exact not_mem_of_free hT (triple_free g1 g2 g3)
      · rw [profile_relabel _ hσU, hK.profile_switch hU0 hUl]
    · -- l ≥ 2: apply Lemma 4.2 with the cycle (a 1, b 1, c, a 0, b l, ..., a 2, b 2)
      refine Extends.of_profile (hK.profile_switch hU0 hUl)
        (chain42 (m := l) (d := a 0) (hK.isPSTS_switch hB) ?_)
      exact
        { two_le := hl
          red := by
            intro i h1 h2
            apply hK.mem_switch_of_not_mem (hI.red i h1 (by omega))
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hc_a0.symm, hai 0 i (by omega) (by omega) (by omega),
                (hba (i + 1) 0 (by omega) (by omega) (by omega)).symm⟩
            · simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hc_al.symm, hai l i (by omega) (by omega) (by omega),
                (hba (i + 1) l (by omega) (by omega) (by omega)).symm⟩
          black := by
            intro i h1 h2
            exact hK.leave_switch_of_ne (hai i 0 (by omega) (by omega) (by omega))
              (hai i l (by omega) (by omega) (by omega)) (hba i 0 h1 (by omega) (by omega))
              (hba i l h1 (by omega) (by omega)) (hI.black i h1 (by omega))
          last := by
            refine ⟨(hba l 0 hl1 (by omega) (by omega)).symm, fun hu => ?_⟩
            change Used _ (a 0) (b l) at hu
            rw [used_comm, hK.used_switch_of_mem hblS, Equiv.swap_apply_left] at hu
            exact hbl.2 (used_comm.mp hu)
          b1c := hK.leave_switch_of_ne (hba 1 0 le_rfl (by omega) (by omega))
            (hba 1 l le_rfl (by omega) (by omega)) hc_a0 hc_al hI.b1c
          cd := hK.leave_switch_of_not_mem hcS hK.a_nmem hI.ca0
          aU := fun i _ h2 => haU i (by omega)
          dU := hU0
          bU := fun i h1 h2 => hbU i h1 (by omega)
          a_inj := fun i j _ h2 _ h4 h => hI.a_inj i j (by omega) (by omega) h
          d_ne := fun i h1 h2 => hai i 0 (by omega) (by omega) (by omega)
          b_inj := fun i j h1 h2 h3 h4 h => hI.b_inj i j h1 (by omega) h3 (by omega) h }

/-- One step of the chain construction. -/
lemma step43 {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B) {c : V}
    (h2 : ∀ t ∈ B, c ∈ t → ∃ x ∈ t, x ≠ c ∧ x ∈ U)
    (h3 : ∀ x ∈ U, ∃ w, w ∉ U ∧ Leave B x w) {m : ℕ} {a b : ℕ → V}
    (hI : Inv U B c m a b)
    (IH : ∀ a' b' : ℕ → V, Inv U B c (m + 1) a' b' → a' 1 = a 1 → b' 1 = b 1 →
      Extends U B ({a 1, b 1, c} : Finset V)) :
    Extends U B ({a 1, b 1, c} : Finset V) := by
  have hm := hI.two_le
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨w, hwU, hbw⟩ := h3 (b (n + 1)) (hI.bU (n + 1) (by omega) le_rfl)
  have hbc : Used B (b (n + 1)) c :=
    ⟨_, hI.red n (by omega) (by omega), mem_insert_of_mem (mem_insert_of_mem
      (mem_singleton_self _)), mem_insert_self _ _⟩
  have hcw : c ≠ w := fun h => hbw.2 (h ▸ hbc)
  by_cases hrep : ∃ l, l < n + 1 ∧ a l = w
  · obtain ⟨l, hlm, hlw⟩ := hrep
    rw [← hlw] at hbw hwU hcw
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · rw [hl0] at hbw hwU hcw
      exact chain42 hB (hI.toChain (a 0) hbw.symm hI.ca0 hwU (fun i h1 h2 h => by
        have := hI.a_inj i 0 h2 (by omega) h
        omega))
    · have hlm1 : l + 1 < n + 1 := by
        by_contra hcon
        have hl : l = n := by omega
        rw [hl] at hbw
        exact hbw.2 ⟨_, hI.red n (by omega) (by omega),
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
          mem_insert_of_mem (mem_insert_self _ _)⟩
      exact switch_case hB hI hl0 hlm1 hbw
  · push_neg at hrep
    by_cases hcwu : Used B c w
    · obtain ⟨t, ht, hct, hwt⟩ := hcwu
      obtain ⟨z, hzc, hzw, rfl⟩ := exists_third (hB.card_eq t ht) hct hwt hcw
      have hzU : z ∈ U := by
        obtain ⟨x, hx, hxc, hxU⟩ := h2 _ ht (mem_insert_self _ _)
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx | hx
        · exact absurd hx hxc
        · exact absurd (hx ▸ hxU) hwU
        · exact hx ▸ hxU
      have hzb : ∀ j, 1 ≤ j → j ≤ n + 1 → z ≠ b j := by
        intro j h1 h2' hzj
        rcases Nat.eq_or_lt_of_le h1 with hj | hj
        · rw [← hj] at hzj
          refine hI.b1c.2 ⟨_, ht, ?_, mem_insert_self _ _⟩
          rw [← hzj]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          have hr := hI.red i (by omega) (by omega)
          have hzc' : c ≠ z := hzc.symm
          have hzr : z ∈ ({c, a i, b (i + 1)} : Finset V) := by
            rw [hzj]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          have := hB.eq_of_pair _ ht _ hr c z hzc' (mem_insert_self _ _)
            (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
            (mem_insert_self _ _) hzr
          have hw' : w ∈ ({c, a i, b (i + 1)} : Finset V) := by
            rw [← this]; exact mem_insert_of_mem (mem_insert_self _ _)
          simp only [mem_insert, mem_singleton] at hw'
          rcases hw' with hw' | hw' | hw'
          · exact hcw hw'.symm
          · exact hrep i (by omega) hw'.symm
          · exact hwU (hw' ▸ hI.bU (i + 1) (by omega) (by omega))
      obtain ⟨a', ha'1, ha'2⟩ : ∃ a' : ℕ → V, a' (n + 1) = w ∧ ∀ i, i ≠ n + 1 → a' i = a i :=
        ⟨fun i => if i = n + 1 then w else a i, if_pos rfl, fun i hi => if_neg hi⟩
      obtain ⟨b', hb'1, hb'2⟩ : ∃ b' : ℕ → V, b' (n + 2) = z ∧ ∀ i, i ≠ n + 2 → b' i = b i :=
        ⟨fun i => if i = n + 2 then z else b i, if_pos rfl, fun i hi => if_neg hi⟩
      refine IH a' b' ?_ (ha'2 1 (by omega)) (hb'2 1 (by omega))
      exact
        { two_le := by omega
          red := by
            intro i h1 h2'
            by_cases hi : i = n + 1
            · rw [hi, ha'1, show n + 1 + 1 = n + 2 from rfl, hb'1]
              exact ht
            · rw [ha'2 i hi, hb'2 (i + 1) (by omega)]
              exact hI.red i h1 (by omega)
          black := by
            intro i h1 h2'
            by_cases hi : i = n + 1
            · rw [hi, ha'1, hb'2 (n + 1) (by omega)]
              exact hbw.symm
            · rw [ha'2 i hi, hb'2 i (by omega)]
              exact hI.black i h1 (by omega)
          b1c := by rw [hb'2 1 (by omega)]; exact hI.b1c
          ca0 := by rw [ha'2 0 (by omega)]; exact hI.ca0
          aU := by
            intro i h1
            by_cases hi : i = n + 1
            · rw [hi, ha'1]; exact hwU
            · rw [ha'2 i hi]; exact hI.aU i (by omega)
          bU := by
            intro i h1 h2'
            by_cases hi : i = n + 2
            · rw [hi, hb'1]; exact hzU
            · rw [hb'2 i hi]; exact hI.bU i h1 (by omega)
          a_inj := by
            intro i j h1 h2' hij
            by_cases hi : i = n + 1 <;> by_cases hj : j = n + 1
            · rw [hi, hj]
            · rw [hi, ha'1, ha'2 j hj] at hij
              exact absurd hij.symm (hrep j (by omega))
            · rw [hj, ha'1, ha'2 i hi] at hij
              exact absurd hij (hrep i (by omega))
            · rw [ha'2 i hi, ha'2 j hj] at hij
              exact hI.a_inj i j (by omega) (by omega) hij
          b_inj := by
            intro i j h1 h2' h3' h4 hij
            by_cases hi : i = n + 2 <;> by_cases hj : j = n + 2
            · rw [hi, hj]
            · rw [hi, hb'1, hb'2 j hj] at hij
              exact absurd hij (hzb j h3' (by omega))
            · rw [hj, hb'1, hb'2 i hi] at hij
              exact absurd hij.symm (hzb i h1 (by omega))
            · rw [hb'2 i hi, hb'2 j hj] at hij
              exact hI.b_inj i j h1 (by omega) h3' (by omega) hij }
    · exact chain42 hB (hI.toChain w hbw.symm ⟨hcw, hcwu⟩ hwU (fun i _ h2' h =>
        hrep i h2' h))

lemma rec43 {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B) {c : V}
    (h2 : ∀ t ∈ B, c ∈ t → ∃ x ∈ t, x ≠ c ∧ x ∈ U)
    (h3 : ∀ x ∈ U, ∃ w, w ∉ U ∧ Leave B x w) :
    ∀ n m (a b : ℕ → V), Fintype.card V - m ≤ n → Inv U B c m a b →
      Extends U B ({a 1, b 1, c} : Finset V) := by
  intro n
  induction n with
  | zero =>
    intro m a b hn hI
    apply step43 hB h2 h3 hI
    intro a' b' hI' _ _
    have := hI'.le_card
    omega
  | succ n ih =>
    intro m a b hn hI
    apply step43 hB h2 h3 hI
    intro a' b' hI' h1 h1'
    rw [← h1, ← h1']
    exact ih (m + 1) a' b' (by omega) hI'

/-- **Lemma 4.3.** Let `(U ∪ W, B)` be a PSTS with leave `G` such that
(1) `a₁, b₁, c` is a path in `G` with `a₁ ∈ W`, `b₁ ∈ U`;
(2) every block through `c` has another point in `U`;
(3) every point of `U` has a leave neighbour in `W`;
(4) `c` has a leave neighbour `a₀ ∈ W`.
Then some repacking of `B` (same profile) admits the new block `{a₁, b₁, c}`. -/
theorem lemma_4_3 {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B)
    {a₁ b₁ c a₀ : V} (ha₁ : a₁ ∉ U) (hb₁ : b₁ ∈ U) (h_a₁b₁ : Leave B a₁ b₁)
    (h_b₁c : Leave B b₁ c) (h_a₁c : a₁ ≠ c)
    (h2 : ∀ t ∈ B, c ∈ t → ∃ x ∈ t, x ≠ c ∧ x ∈ U)
    (h3 : ∀ x ∈ U, ∃ w, w ∉ U ∧ Leave B x w)
    (ha₀ : a₀ ∉ U) (h_ca₀ : Leave B c a₀) :
    Extends U B ({a₁, b₁, c} : Finset V) := by
  by_cases hca : Used B c a₁
  · obtain ⟨t, ht, hct, hat⟩ := hca
    obtain ⟨z, hzc, hza, rfl⟩ := exists_third (hB.card_eq t ht) hct hat h_a₁c.symm
    have hzU : z ∈ U := by
      obtain ⟨x, hx, hxc, hxU⟩ := h2 _ ht (mem_insert_self _ _)
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · exact absurd hx hxc
      · exact absurd (hx ▸ hxU) ha₁
      · exact hx ▸ hxU
    have ha01 : a₀ ≠ a₁ := fun h => h_ca₀.2 ⟨_, ht, mem_insert_self _ _, by
      rw [h]; exact mem_insert_of_mem (mem_insert_self _ _)⟩
    have hb1z : b₁ ≠ z := fun h => h_b₁c.2 ⟨_, ht, by
      rw [h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),
      mem_insert_self _ _⟩
    obtain ⟨a, ha0, ha1⟩ : ∃ a : ℕ → V, a 0 = a₀ ∧ ∀ i, i ≠ 0 → a i = a₁ :=
      ⟨fun i => if i = 0 then a₀ else a₁, if_pos rfl, fun i hi => if_neg hi⟩
    obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ → V, b 1 = b₁ ∧ ∀ i, i ≠ 1 → b i = z :=
      ⟨fun i => if i = 1 then b₁ else z, if_pos rfl, fun i hi => if_neg hi⟩
    have hI : Inv U B c 2 a b :=
      { two_le := le_rfl
        red := by
          intro i h1 h2'
          obtain rfl : i = 1 := by omega
          rw [ha1 1 (by omega), hb2 (1 + 1) (by omega)]
          exact ht
        black := by
          intro i h1 h2'
          obtain rfl : i = 1 := by omega
          rw [ha1 1 (by omega), hb1]
          exact h_a₁b₁
        b1c := by rw [hb1]; exact h_b₁c
        ca0 := by rw [ha0]; exact h_ca₀
        aU := by
          intro i h1
          by_cases hi : i = 0
          · rw [hi, ha0]; exact ha₀
          · rw [ha1 i hi]; exact ha₁
        bU := by
          intro i h1 h2'
          by_cases hi : i = 1
          · rw [hi, hb1]; exact hb₁
          · rw [hb2 i hi]; exact hzU
        a_inj := by
          intro i j h1 h2' hij
          by_cases hi : i = 0 <;> by_cases hj : j = 0
          · rw [hi, hj]
          · rw [hi, ha0, ha1 j hj] at hij; exact absurd hij ha01
          · rw [hj, ha0, ha1 i hi] at hij; exact absurd hij.symm ha01
          · omega
        b_inj := by
          intro i j h1 h2' h3' h4 hij
          by_cases hi : i = 1 <;> by_cases hj : j = 1
          · rw [hi, hj]
          · rw [hi, hb1, hb2 j hj] at hij; exact absurd hij hb1z
          · rw [hj, hb1, hb2 i hi] at hij; exact absurd hij.symm hb1z
          · omega }
    have := rec43 hB h2 h3 _ 2 a b le_rfl hI
    rwa [ha1 1 (by omega), hb1] at this
  · exact extends_self hB h_a₁b₁.1 h_a₁c h_b₁c.1 h_a₁b₁.2
      (fun hu => hca (used_comm.mp hu)) h_b₁c.2

end Lemma43

/-! ## Proper edge colourings and Vizing's theorem -/

section Vizing

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A proper edge colouring of `G` with colours in `β`: adjacent edges get distinct colours
(a vertex colouring of the line graph). -/
abbrev EdgeColouring (G : SimpleGraph α) (β : Type*) := G.lineGraph.Coloring β

/-- The chromatic index `χ′(G)`. -/
noncomputable def chromaticIndex (G : SimpleGraph α) : ℕ∞ := G.lineGraph.chromaticNumber

/-- Families of blocks `{x, y, w}` with `xy` an edge of `G` and `w` a colour. -/
def Good (G : SimpleGraph α) (k : ℕ) (B : Finset (Finset (α ⊕ Fin k))) : Prop :=
  IsPSTS B ∧ ∀ t ∈ B, ∃ x y w, G.Adj x y ∧ t = {Sum.inl x, Sum.inl y, Sum.inr w}

/-- The point set `U` of the Vizing construction: the vertices of `G`. -/
def vtx (k : ℕ) : Finset (α ⊕ Fin k) := univ.filter (fun v => v.isLeft)

lemma inl_mem_vtx {k : ℕ} (x : α) : (Sum.inl x : α ⊕ Fin k) ∈ vtx k := by simp [vtx]

lemma inr_not_mem_vtx {k : ℕ} (w : Fin k) : (Sum.inr w : α ⊕ Fin k) ∉ vtx k := by simp [vtx]

lemma free_colour (G : SimpleGraph α) {k : ℕ} {B : Finset (Finset (α ⊕ Fin k))}
    (hG : Good G k B) (x : α) (S : Finset α)
    (hS : ∀ z, G.Adj x z → Used B (Sum.inl x) (Sum.inl z) → z ∈ S) (hk : S.card < k) :
    ∃ w, ¬ Used B (Sum.inl x) (Sum.inr w) := by
  by_contra hall
  push_neg at hall
  have hz : ∀ w : Fin k, ∃ z, z ∈ S ∧ ∃ t ∈ B, Sum.inl x ∈ t ∧ Sum.inl z ∈ t ∧ Sum.inr w ∈ t ∧
      x ≠ z := by
    intro w
    obtain ⟨t, ht, hxt, hwt⟩ := hall w
    obtain ⟨p, q, w', hpq, rfl⟩ := hG.2 t ht
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, false_or,
      or_false] at hxt
    rcases hxt with rfl | rfl
    · exact ⟨q, hS q hpq ⟨_, ht, by simp, by simp⟩, _, ht, by simp, by simp, hwt, G.ne_of_adj hpq⟩
    · exact ⟨p, hS p hpq.symm ⟨_, ht, by simp, by simp⟩, _, ht, by simp, by simp, hwt,
        (G.ne_of_adj hpq).symm⟩
  choose f hfS hf using hz
  have hcard := card_le_card_of_injOn f (s := (univ : Finset (Fin k))) (t := S)
    (fun w _ => hfS w) (by
      intro w1 _ w2 _ hw
      obtain ⟨t1, ht1, hx1, hz1, hw1, hne1⟩ := hf w1
      obtain ⟨t2, ht2, hx2, hz2, hw2, -⟩ := hf w2
      rw [← hw] at hz2
      have := hG.1.eq_third ht1 ht2 (v := Sum.inl x) (c := Sum.inl (f w1))
        (fun h => hne1 (Sum.inl_injective h)) hx1 hz1 hx2 hz2 hw1 hw2 Sum.inr_ne_inl
        Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl
      exact Sum.inr_injective this)
  rw [card_univ, Fintype.card_fin] at hcard
  omega

lemma sym2_eq_of_mem {e : Sym2 α} (he : ¬ e.IsDiag) {p q : α} (h : ∀ v ∈ e, v = p ∨ v = q) :
    e = s(p, q) := by
  induction e using Sym2.ind with
  | h x y =>
    rw [Sym2.mk_isDiag_iff] at he
    rcases h x (Sym2.mem_mk_left x y) with hx | hx <;>
      rcases h y (Sym2.mem_mk_right x y) with hy | hy
    · exact absurd (hx.trans hy.symm) he
    · rw [hx, hy]
    · rw [hx, hy, Sym2.eq_swap]
    · exact absurd (hx.trans hy.symm) he

/-- **Vizing's theorem** (`χ′(G) ≤ Δ(G) + 1`), derived from Lemma 4.3 as in the paper. -/
theorem vizing_aux (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (hk : G.maxDegree < k) :
    G.lineGraph.Colorable k := by
  classical
  obtain ⟨B, hBmem, hBmax⟩ := exists_max_image
    ((univ : Finset (Finset (Finset (α ⊕ Fin k)))).filter (Good G k)) Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, ⟨⟨⟨∅, fun t ht => absurd ht (notMem_empty t),
      fun t _ _ _ ht => absurd ht (notMem_empty t)⟩, rfl⟩, fun t ht => absurd ht (notMem_empty t)⟩⟩⟩
  have hB : Good G k B := (mem_filter.mp hBmem).2
  have hall : ∀ x y, G.Adj x y → Used B (Sum.inl x) (Sum.inl y) := by
    by_contra hne
    push_neg at hne
    obtain ⟨x, y, hxy, hnu⟩ := hne
    have hfree : ∀ z : α, ∃ w, ¬ Used B (Sum.inl z) (Sum.inr w) := fun z =>
      free_colour G hB z (G.neighborFinset z)
        (fun z' hz' _ => (G.mem_neighborFinset z z').mpr hz')
        (by rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree z).trans_lt hk)
    obtain ⟨w1, hw1⟩ := free_colour G hB x ((G.neighborFinset x).erase y)
      (fun z hz hu => mem_erase.mpr ⟨fun h => hnu (h ▸ hu), (G.mem_neighborFinset x z).mpr hz⟩)
      (by
        rw [card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
          G.card_neighborFinset_eq_degree]
        have := G.degree_le_maxDegree x
        omega)
    obtain ⟨w0, hw0⟩ := hfree y
    have h2 : ∀ t ∈ B, (Sum.inl y : α ⊕ Fin k) ∈ t →
        ∃ v ∈ t, v ≠ Sum.inl y ∧ v ∈ vtx k := by
      intro t ht hyt
      obtain ⟨p, q, w, hpq, rfl⟩ := hB.2 t ht
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, false_or,
        or_false] at hyt
      rcases hyt with rfl | rfl
      · exact ⟨Sum.inl q, by simp, fun h => G.ne_of_adj hpq (Sum.inl_injective h).symm,
          inl_mem_vtx q⟩
      · exact ⟨Sum.inl p, by simp, fun h => G.ne_of_adj hpq (Sum.inl_injective h),
          inl_mem_vtx p⟩
    have h3 : ∀ v ∈ vtx k, ∃ w, w ∉ vtx k ∧ Leave B v w := by
      intro v hv
      cases v with
      | inl z =>
        obtain ⟨w, hw⟩ := hfree z
        exact ⟨Sum.inr w, inr_not_mem_vtx w, Sum.inl_ne_inr, hw⟩
      | inr w => exact absurd hv (inr_not_mem_vtx w)
    obtain ⟨B', hB'1, hB'2, hB'3⟩ := lemma_4_3 (U := vtx k) hB.1
      (a₁ := Sum.inr w1) (b₁ := Sum.inl x) (c := Sum.inl y) (a₀ := Sum.inr w0)
      (inr_not_mem_vtx w1) (inl_mem_vtx x)
      ⟨Sum.inr_ne_inl, fun hu => hw1 (used_comm.mp hu)⟩
      ⟨fun h => G.ne_of_adj hxy (Sum.inl_injective h), hnu⟩ Sum.inr_ne_inl h2 h3
      (inr_not_mem_vtx w0) ⟨Sum.inl_ne_inr, hw0⟩
    have hgood : Good G k (insert {Sum.inr w1, Sum.inl x, Sum.inl y} B') := by
      refine ⟨hB'1, fun t ht => ?_⟩
      rcases mem_insert.mp ht with rfl | ht'
      · refine ⟨x, y, w1, hxy, ?_⟩
        ext v
        simp only [mem_insert, mem_singleton]
        tauto
      · have hmem : t ∩ vtx k ∈ profile (vtx k) B := by
          rw [← hB'3]
          exact Multiset.mem_map_of_mem _ (mem_val.mpr ht')
        unfold profile at hmem
        obtain ⟨s, hs, hst⟩ := Multiset.mem_map.mp hmem
        rw [mem_val] at hs
        obtain ⟨p, q, w, hpq, rfl⟩ := hB.2 s hs
        have hp : Sum.inl p ∈ t := by
          have : (Sum.inl p : α ⊕ Fin k) ∈ ({Sum.inl p, Sum.inl q, Sum.inr w} : Finset _) ∩
              vtx k := mem_inter.mpr ⟨by simp, inl_mem_vtx p⟩
          rw [hst] at this
          exact (mem_inter.mp this).1
        have hq : Sum.inl q ∈ t := by
          have : (Sum.inl q : α ⊕ Fin k) ∈ ({Sum.inl p, Sum.inl q, Sum.inr w} : Finset _) ∩
              vtx k := mem_inter.mpr ⟨by simp, inl_mem_vtx q⟩
          rw [hst] at this
          exact (mem_inter.mp this).1
        have htc : t.card = 3 := hB'1.card_eq t (mem_insert_of_mem ht')
        obtain ⟨r, hrp, hrq, rfl⟩ := exists_third htc hp hq
          (fun h => G.ne_of_adj hpq (Sum.inl_injective h))
        cases r with
        | inl z =>
          exfalso
          have : (Sum.inl z : α ⊕ Fin k) ∈
              ({Sum.inl p, Sum.inl q, Sum.inl z} : Finset (α ⊕ Fin k)) ∩ vtx k :=
            mem_inter.mpr ⟨by simp, inl_mem_vtx z⟩
          rw [← hst] at this
          simp only [mem_inter, mem_insert, mem_singleton, reduceCtorEq, or_false] at this
          rcases this.1 with h | h
          · exact hrp h
          · exact hrq h
        | inr w' => exact ⟨p, q, w', hpq, rfl⟩
    have hcard : (insert ({Sum.inr w1, Sum.inl x, Sum.inl y} : Finset (α ⊕ Fin k)) B').card =
        B.card + 1 := by
      rw [card_insert_of_notMem hB'2, ← card_profile (vtx k) B', hB'3, card_profile]
    have := hBmax _ (mem_filter.mpr ⟨mem_univ _, hgood⟩)
    omega
  have hcol : ∀ e : Sym2 α, e ∈ G.edgeSet →
      ∃ w : Fin k, ∃ t ∈ B, Sum.inr w ∈ t ∧ ∀ v ∈ e, Sum.inl v ∈ t := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      obtain ⟨t, ht, hxt, hyt⟩ := hall x y ((G.mem_edgeSet).mp he)
      obtain ⟨p, q, w, hpq, rfl⟩ := hB.2 t ht
      refine ⟨w, _, ht, by simp, fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hxt
      · exact hyt
  refine ⟨SimpleGraph.Coloring.mk (fun e => (hcol e.1 e.2).choose) ?_⟩
  intro e1 e2 hadj hc
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨t1, ht1, hw1, hall1⟩ := (hcol e1.1 e1.2).choose_spec
  obtain ⟨t2, ht2, hw2, hall2⟩ := (hcol e2.1 e2.2).choose_spec
  have hc' : (hcol e1.1 e1.2).choose = (hcol e2.1 e2.2).choose := hc
  rw [← hc'] at hw2
  have h12 : t1 = t2 := hB.1.eq_of_pair t1 ht1 t2 ht2 (Sum.inl v) _ Sum.inl_ne_inr
    (hall1 v hv1) hw1 (hall2 v hv2) hw2
  rw [← h12] at hall2
  apply hne
  obtain ⟨p, q, w, hpq, rfl⟩ := hB.2 t1 ht1
  have key : ∀ e : G.edgeSet, (∀ u ∈ (e : Sym2 α),
      (Sum.inl u : α ⊕ Fin k) ∈ ({Sum.inl p, Sum.inl q, Sum.inr w} : Finset (α ⊕ Fin k))) →
      (e : Sym2 α) = s(p, q) := by
    intro e he
    apply sym2_eq_of_mem (G.not_isDiag_of_mem_edgeSet e.2)
    intro u hu
    have := he u hu
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at this
    exact this
  exact Subtype.ext ((key e1 hall1).trans (key e2 hall2).symm)

/-- **Vizing's theorem**: every finite simple graph has a proper edge colouring with
`Δ(G) + 1` colours. -/
theorem vizing (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.lineGraph.Colorable (G.maxDegree + 1) :=
  vizing_aux G _ (Nat.lt_succ_self _)

theorem chromaticIndex_le (G : SimpleGraph α) [DecidableRel G.Adj] :
    chromaticIndex G ≤ G.maxDegree + 1 := by
  have h := (vizing G).chromaticNumber_le
  unfold chromaticIndex
  exact_mod_cast h

end Vizing

end Colouring
end BryantHorsley
