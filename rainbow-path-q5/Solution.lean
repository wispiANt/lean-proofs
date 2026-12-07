module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

open Finset BigOperators

namespace RainbowQ5

abbrev Vertex := Fin 32

abbrev bits (v : Vertex) : BitVec 5 := BitVec.ofFin v

/-- Edges are stored once, with their smaller endpoint first. -/
abbrev Edge := Vertex × Vertex

def edge (x y : Vertex) : Edge := (min x y, max x y)

/-- Bitwise XOR is cube translation; the weight counts the set bits. -/
def translate (r x : Vertex) : Vertex := (bits r ^^^ bits x).toFin

def weight (x : Vertex) : ℕ := ((univ : Finset (Fin 5)).filter fun i => x.val.testBit i.val).card

def layer (r x : Vertex) : ℕ := weight (translate r x)

def Adj (x y : Vertex) : Prop := layer x y = 1

instance (x y : Vertex) : Decidable (Adj x y) := inferInstanceAs (Decidable (layer x y = 1))

def IsCubeSubgraph (H : Finset Edge) : Prop :=
  ∀ e ∈ H, e.1 < e.2 ∧ Adj e.1 e.2

/-- An ambient colour function is used only on edges in `H`. -/
def Proper {C : Type*} (H : Finset Edge) (c : Edge → C) : Prop :=
  ∀ x y z, edge x y ∈ H → edge x z ∈ H → y ≠ z → c (edge x y) ≠ c (edge x z)

def RainbowPath {C : Type*} (H : Finset Edge) (c : Edge → C) (v : Fin 6 → Vertex) : Prop :=
  Function.Injective v ∧
    (∀ i : Fin 5, edge (v i.castSucc) (v i.succ) ∈ H) ∧
    Function.Injective (fun i : Fin 5 => c (edge (v i.castSucc) (v i.succ)))

private theorem edge_comm (x y : Vertex) : edge x y = edge y x := by
  simp [edge, min_comm, max_comm]

private theorem adj_comm (x y : Vertex) : Adj x y ↔ Adj y x := by
  simp [Adj, layer, translate, BitVec.xor_comm]

private theorem translate_twice (r x : Vertex) : translate r (translate r x) = x := by
  simp only [translate, bits, BitVec.ofFin_toFin, ← BitVec.xor_assoc, BitVec.xor_self,
    BitVec.zero_xor, BitVec.toFin_ofFin]

private theorem translate_zero (x : Vertex) : translate 0 x = x := by
  exact congrArg BitVec.toFin (BitVec.zero_xor (x := bits x))

private theorem translate_pair (r x y : Vertex) :
    translate (translate r x) (translate r y) = translate x y := by
  simp only [translate, bits, BitVec.ofFin_toFin]
  congr 1
  rw [← BitVec.xor_assoc (bits r ^^^ bits x),
    BitVec.xor_comm (bits r ^^^ bits x) (bits r),
    ← BitVec.xor_assoc (bits r) (bits r), BitVec.xor_self, BitVec.zero_xor]

private theorem translated_adj (r x y : Vertex) :
    Adj (translate r x) (translate r y) ↔ Adj x y := by
  simp [Adj, layer, translate_pair]

private theorem translated_layer (r x : Vertex) : layer 0 (translate r x) = layer r x := by
  simp [layer, translate_zero]

private theorem root_layer (r : Vertex) : layer r r = 0 := by
  have h : translate r r = 0 := congrArg BitVec.toFin (BitVec.xor_self (x := bits r))
  simpa only [layer, h] using (show weight 0 = 0 by decide)

set_option maxHeartbeats 4000000 in
private theorem step_zero : ∀ x y : Vertex, Adj x y →
    layer 0 x + 1 = layer 0 y ∨ layer 0 y + 1 = layer 0 x := by decide +kernel

private theorem layer_step (r : Vertex) {x y : Vertex} (h : Adj x y) :
    layer r x + 1 = layer r y ∨ layer r y + 1 = layer r x := by
  simpa only [translated_layer] using
    step_zero (translate r x) (translate r y) ((translated_adj r x y).2 h)

private theorem layer_le (r x : Vertex) : layer r x ≤ 5 := by
  rw [← translated_layer r x]
  exact (show ∀ y : Vertex, layer 0 y ≤ 5 by decide +kernel) _

private def L (r : Vertex) (k : ℕ) : Finset Vertex := univ.filter fun x => layer r x = k

private theorem mem_L {r x : Vertex} {k : ℕ} : x ∈ L r k ↔ layer r x = k := by simp [L]

private theorem card_translate (r : Vertex) (p : Vertex → Prop) [DecidablePred p] :
    (univ.filter fun x => p (translate r x)).card = (univ.filter p).card := by
  apply Finset.card_bij' (fun x _ => translate r x) (fun x _ => translate r x)
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using hx
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and, translate_twice] using hx
  · intro x _
    exact translate_twice r x
  · intro x _
    exact translate_twice r x

private theorem card_L (r : Vertex) (k : ℕ) : (L r k).card = (L 0 k).card := by
  simpa only [L, translated_layer] using card_translate r (fun x => layer 0 x = k)

private theorem layer_cards (r : Vertex) :
    (L r 1).card = 5 ∧ (L r 2).card = 10 ∧ (L r 3).card = 10 ∧ (L r 5).card = 1 := by
  simp only [card_L r]
  decide +kernel

private def cubeCount (r x : Vertex) (p : ℕ → Bool) : ℕ :=
  (univ.filter fun y => Adj x y ∧ p (layer r y) = true).card

private theorem cubeCount_translate (r x : Vertex) (p : ℕ → Bool) :
    cubeCount r x p = cubeCount 0 (translate r x) p := by
  simpa only [cubeCount, translated_adj, translated_layer] using
    card_translate r (fun y => Adj (translate r x) y ∧ p (layer 0 y) = true)

set_option maxHeartbeats 4000000 in
private theorem cube_counts_zero : ∀ x : Vertex,
    cubeCount 0 x (fun _ => true) = 5 ∧
    (layer 0 x = 1 → cubeCount 0 x (· != 2) = 1) ∧
    (layer 0 x = 2 → cubeCount 0 x (· == 1) = 2 ∧ cubeCount 0 x (· == 3) = 3) ∧
    (layer 0 x = 3 → cubeCount 0 x (· == 2) = 3 ∧ cubeCount 0 x (· != 2) = 2) := by
  decide +kernel

private theorem cube_counts (r x : Vertex) :
    cubeCount r x (fun _ => true) = 5 ∧
    (layer r x = 1 → cubeCount r x (· != 2) = 1) ∧
    (layer r x = 2 → cubeCount r x (· == 1) = 2 ∧ cubeCount r x (· == 3) = 3) ∧
    (layer r x = 3 → cubeCount r x (· == 2) = 3 ∧ cubeCount r x (· != 2) = 2) := by
  simpa only [translated_layer, ← cubeCount_translate r x] using cube_counts_zero (translate r x)

private theorem adj_of_mem {H : Finset Edge} (hH : IsCubeSubgraph H) {x y : Vertex}
    (h : edge x y ∈ H) : Adj x y := by
  rcases le_total x y with hxy | hyx
  · simpa [edge, min_eq_left hxy, max_eq_right hxy] using (hH _ h).2
  · apply (adj_comm x y).2
    simpa [edge, min_eq_right hyx, max_eq_left hyx] using (hH _ h).2

private def toSet (H : Finset Edge) (x : Vertex) (S : Finset Vertex) : Finset Vertex :=
  S.filter fun y => edge x y ∈ H

private def neighbors (H : Finset Edge) (x : Vertex) : Finset Vertex := toSet H x univ

private def degree (H : Finset Edge) (x : Vertex) : ℕ := (neighbors H x).card

private theorem mem_neighbors {H : Finset Edge} {x y : Vertex} :
    y ∈ neighbors H x ↔ edge x y ∈ H := by simp [neighbors, toSet]

private theorem fresh_neighbor {C : Type*} {H : Finset Edge} {c : Edge → C}
    (hp : Proper H c) {x : Vertex} (forbidden : List C) (hd : forbidden.length < degree H x) :
    ∃ y, edge x y ∈ H ∧ c (edge x y) ∉ forbidden := by
  classical
  let f := fun y => c (edge x y)
  have hi : Set.InjOn f (neighbors H x) := by
    intro y hy z hz he
    by_contra hn
    exact hp x y z (mem_neighbors.mp hy) (mem_neighbors.mp hz) hn he
  by_contra! h
  have hsub : (neighbors H x).image f ⊆ forbidden.toFinset := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    exact List.mem_toFinset.mpr (h y (mem_neighbors.mp hy))
  have hb := card_le_card hsub
  rw [card_image_iff.mpr hi] at hb
  exact (not_lt_of_ge (hb.trans (List.toFinset_card_le forbidden))) hd

private theorem rainbow_of_chain {C : Type*} {H : Finset Edge} {c : Edge → C}
    {w r a z x y : Vertex}
    (h₀ : edge w r ∈ H) (h₁ : edge r a ∈ H) (h₂ : edge a z ∈ H)
    (h₃ : edge z x ∈ H) (h₄ : edge x y ∈ H)
    (hv : [w,r,a,z,x,y].Nodup)
    (hc : [c (edge w r), c (edge r a), c (edge a z), c (edge z x), c (edge x y)].Nodup) :
    ∃ v, RainbowPath H c v := by
  refine ⟨![w,r,a,z,x,y], ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true, not_or] at hv
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> assumption
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true, not_or] at hc
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- A rainbow four-step path from a full root cannot avoid all later singletons. -/
private theorem root_extension {C : Type*} {H : Finset Edge} {c : Edge → C}
    (hH : IsCubeSubgraph H) (hp : Proper H c) (hn : ¬ ∃ v, RainbowPath H c v)
    {r a z x y : Vertex} (hr : 5 ≤ degree H r)
    (h₁ : edge r a ∈ H) (h₂ : edge a z ∈ H) (h₃ : edge z x ∈ H) (h₄ : edge x y ∈ H)
    (hv : [r,a,z,x,y].Nodup) (hz : layer r z ≠ 1) (hx : layer r x ≠ 1) (hy : layer r y ≠ 1)
    (hc : [c (edge r a), c (edge a z), c (edge z x), c (edge x y)].Nodup) : False := by
  obtain ⟨w, hw, hf⟩ := fresh_neighbor (x := r) hp
    [c (edge r a), c (edge a z), c (edge z x), c (edge x y)] (by simp; omega)
  have hwL : layer r w = 1 := adj_of_mem hH hw
  have hwr : w ≠ r := by intro e; rw [e, root_layer] at hwL; contradiction
  have hwa : w ≠ a := by intro e; exact hf (by rw [e]; simp)
  have hwz : w ≠ z := by intro e; exact hz (e ▸ hwL)
  have hwx : w ≠ x := by intro e; exact hx (e ▸ hwL)
  have hwy : w ≠ y := by intro e; exact hy (e ▸ hwL)
  apply hn
  rw [edge_comm r w] at hw hf
  exact rainbow_of_chain hw h₁ h₂ h₃ h₄
    (List.nodup_cons.mpr ⟨by simp [hwr, hwa, hwz, hwx, hwy], hv⟩)
    (List.nodup_cons.mpr ⟨hf, hc⟩)

/-- The first and third geodesic edges agree in colour at a high-degree triple. -/
private theorem first_third {C : Type*} {H : Finset Edge} {c : Edge → C}
    (hH : IsCubeSubgraph H) (hp : Proper H c) (hn : ¬ ∃ v, RainbowPath H c v)
    {r a z x : Vertex} (hr : 5 ≤ degree H r) (hd : 4 ≤ degree H x)
    (ha : layer r a = 1) (hz : layer r z = 2) (hx : layer r x = 3)
    (h₁ : edge r a ∈ H) (h₂ : edge a z ∈ H) (h₃ : edge z x ∈ H) :
    c (edge r a) = c (edge z x) := by
  by_contra h13
  have hra : layer r r = 0 := root_layer r
  have distinct {u v : Vertex} (h : layer r u ≠ layer r v) : u ≠ v :=
    fun e => h (congrArg (layer r) e)
  have h12 : c (edge r a) ≠ c (edge a z) := by
    rw [edge_comm r a]
    exact hp a r z (by rwa [edge_comm a r]) h₂ (distinct (by omega))
  have h23 : c (edge a z) ≠ c (edge z x) := by
    rw [edge_comm a z]
    exact hp z a x (by rwa [edge_comm z a]) h₃ (distinct (by omega))
  obtain ⟨y, hy, hf⟩ := fresh_neighbor (x := x) hp [c (edge r a), c (edge a z), c (edge z x)]
    (by simp; omega)
  have hyL := layer_step r (adj_of_mem hH hy)
  have hyz : y ≠ z := by intro e; subst y; exact hf (by simp [edge_comm x z])
  apply root_extension hH hp hn hr h₁ h₂ h₃ hy
  · simp [List.nodup_cons, distinct (by omega : layer r r ≠ layer r a),
      distinct (by omega : layer r r ≠ layer r z), distinct (by omega : layer r r ≠ layer r x),
      distinct (by omega : layer r r ≠ layer r y), distinct (by omega : layer r a ≠ layer r z),
      distinct (by omega : layer r a ≠ layer r x), distinct (by omega : layer r a ≠ layer r y),
      distinct (by omega : layer r z ≠ layer r x), Ne.symm hyz,
      distinct (by omega : layer r x ≠ layer r y)]
  · omega
  · omega
  · omega
  · simp [List.nodup_cons, h12, h23, h13, Ne.symm (show c (edge x y) ≠ c (edge r a) from fun e => hf (by simp [e])),
      Ne.symm (show c (edge x y) ≠ c (edge a z) from fun e => hf (by simp [e])),
      Ne.symm (show c (edge x y) ≠ c (edge z x) from fun e => hf (by simp [e]))]

private theorem degree_le_add (H : Finset Edge) (hH : IsCubeSubgraph H)
    (r x : Vertex) (k : ℕ) :
    degree H x ≤ (toSet H x (L r k)).card + cubeCount r x (· != k) := by
  calc
    degree H x ≤ ((toSet H x (L r k)) ∪
        (univ.filter fun y => Adj x y ∧ (layer r y != k) = true)).card := by
      apply card_le_card
      intro y hy
      have he := mem_neighbors.mp hy
      by_cases hk : layer r y = k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_L.mpr hk, he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, adj_of_mem hH he, by simp [hk]⟩)
    _ ≤ _ := card_union_le _ _

private theorem degree_le_five {H : Finset Edge} (hH : IsCubeSubgraph H) (x : Vertex) :
    degree H x ≤ 5 := by
  rw [← (cube_counts 0 x).1]
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, adj_of_mem hH (mem_neighbors.mp hy), rfl⟩

private theorem count_le_cube {H : Finset Edge} (hH : IsCubeSubgraph H)
    {r x : Vertex} {S : Finset Vertex} {k : ℕ} (hS : S ⊆ L r k) :
    (toSet H x S).card ≤ cubeCount r x (· == k) := by
  apply card_le_card
  intro y hy
  obtain ⟨hyS, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_univ _, adj_of_mem hH he, by simp [mem_L.mp (hS hyS)]⟩

private theorem full_root_edges {H : Finset Edge} (hH : IsCubeSubgraph H) {r : Vertex}
    (hr : 5 ≤ degree H r) {a : Vertex} (ha : a ∈ L r 1) : edge r a ∈ H := by
  have hs : neighbors H r ⊆ L r 1 := fun _ hy =>
    mem_L.mpr (adj_of_mem hH (mem_neighbors.mp hy))
  have hey : neighbors H r = L r 1 := eq_of_subset_of_card_le hs (by rw [(layer_cards r).1]; exact hr)
  exact mem_neighbors.mp (hey.symm ▸ ha)

/-- The pair table, written in a common linear form. -/
private theorem pair_table {C : Type*} {H : Finset Edge} {c : Edge → C}
    (hH : IsCubeSubgraph H) (hp : Proper H c) (hn : ¬ ∃ v, RainbowPath H c v)
    {r z : Vertex} (hr : 5 ≤ degree H r) (hz : z ∈ L r 2) :
    let T := toSet H z (L r 1)
    let U := toSet H z ((L r 3).filter fun x => 4 ≤ degree H x)
    2 * U.card ≤ 3 * (2 - T.card) := by
  dsimp only
  let T := toSet H z (L r 1)
  let X := (L r 3).filter fun x => 4 ≤ degree H x
  let U := toSet H z X
  change 2 * U.card ≤ 3 * (2 - T.card)
  have hcaps := (cube_counts r z).2.2.1 (mem_L.mp hz)
  have ht : T.card ≤ 2 := (count_le_cube hH (Subset.rfl : L r 1 ⊆ L r 1)).trans_eq hcaps.1
  have hu : U.card ≤ 3 := (count_le_cube hH (filter_subset _ _ : X ⊆ L r 3)).trans_eq hcaps.2
  have hc {a x} (ha : a ∈ T) (hx : x ∈ U) : c (edge r a) = c (edge z x) := by
    have ha' := mem_filter.mp ha
    have hx' := mem_filter.mp hx
    have hx'' := mem_filter.mp hx'.1
    exact first_third hH hp hn hr hx''.2 (mem_L.mp ha'.1) (mem_L.mp hz) (mem_L.mp hx''.1)
      (full_root_edges hH hr ha'.1) (edge_comm z a ▸ ha'.2) hx'.2
  by_cases ht0 : T.card = 0
  · omega
  have hu1 : U.card ≤ 1 := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
    apply card_le_one.mpr
    intro x hx y hy
    by_contra he
    exact hp z x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 he ((hc ha hx).symm.trans (hc ha hy))
  by_cases ht1 : T.card = 1
  · omega
  have hu0 : U.card = 0 := by
    by_contra hp0
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < U.card)
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < T.card)
    exact hp r a b (full_root_edges hH hr (mem_filter.mp ha).1)
      (full_root_edges hH hr (mem_filter.mp hb).1) hab ((hc ha hx).trans (hc hb hx).symm)
  omega

/-- Count a cut at either endpoint. -/
private theorem cut_swap (H : Finset Edge) (S T : Finset Vertex) :
    (∑ x ∈ S, (toSet H x T).card) = ∑ y ∈ T, (toSet H y S).card := by
  classical
  simp only [toSet, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [edge_comm x y]

private theorem edge_endpoints {x y : Vertex} {e : Edge} (he : e.1 < e.2) :
    edge x y = e ↔ (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) := by
  rcases le_total x y with h | h
  · constructor
    · intro hxy
      exact Or.inl (by simpa [edge, min_eq_left h, max_eq_right h, Prod.ext_iff] using hxy)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [edge, min_eq_left he.le, max_eq_right he.le]
      · exact (he.not_ge h).elim
  · constructor
    · intro hxy
      have hey : y = e.1 ∧ x = e.2 := by
        simpa [edge, min_eq_right h, max_eq_left h, Prod.ext_iff] using hxy
      exact Or.inr hey.symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (he.not_ge h).elim
      · simp [edge, min_eq_right he.le, max_eq_left he.le]

private theorem degree_incidence {H : Finset Edge} (hH : IsCubeSubgraph H) (x : Vertex) :
    degree H x = (H.filter fun e => x = e.1 ∨ x = e.2).card := by
  classical
  unfold degree
  apply card_bij (fun y _ => edge x y)
  · intro y hy
    have hy' := mem_neighbors.mp hy
    refine mem_filter.mpr ⟨hy', ?_⟩
    rcases le_total x y with h | h
    · exact Or.inl (by simp [edge, min_eq_left h])
    · exact Or.inr (by simp [edge, max_eq_left h])
  · intro y hy z _ hey
    have he := (hH _ (mem_neighbors.mp hy)).1
    rcases (edge_endpoints he).mp (rfl : edge x y = edge x y) with h | h <;>
      rcases (edge_endpoints he).mp hey.symm with h' | h' <;> grind
  · intro e he
    obtain ⟨heH, h | h⟩ := mem_filter.mp he
    · have hey := (edge_endpoints (hH e heH).1).mpr (Or.inl ⟨h, rfl⟩)
      exact ⟨e.2, mem_neighbors.mpr (hey.symm ▸ heH), hey⟩
    · have hey := (edge_endpoints (hH e heH).1).mpr (Or.inr ⟨h, rfl⟩)
      exact ⟨e.1, mem_neighbors.mpr (hey.symm ▸ heH), hey⟩

/-- Count incidence at a selected set of vertices, or take `S = univ` for the degree sum. -/
private theorem selected_degrees {H : Finset Edge} (hH : IsCubeSubgraph H) (S : Finset Vertex)
    (k : ℕ) (hk : ∀ e ∈ H, (S.filter fun x => x = e.1 ∨ x = e.2).card = k) :
    (∑ x ∈ S, degree H x) = H.card * k := by
  classical
  simp only [degree_incidence hH, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ H, k := sum_congr rfl (fun e he => by simpa only [card_filter] using hk e he)
    _ = _ := by simp

private theorem filter_endpoints (S : Finset Vertex) (e : Edge) :
    (S.filter fun x => x = e.1 ∨ x = e.2) = ({e.1, e.2} : Finset Vertex) ∩ S := by
  ext x
  simp [and_comm]

private theorem layer_disjoint (r : Vertex) {j k : ℕ} (h : j ≠ k) :
    Disjoint (L r j) (L r k) := by
  rw [Finset.disjoint_left]
  intro x hj hk
  exact h ((mem_L.mp hj).symm.trans (mem_L.mp hk))

/-- With a full root, the three central cuts omit at least twenty edges. -/
private theorem full_root_bound {C : Type*} {H : Finset Edge} {c : Edge → C}
    (hH : IsCubeSubgraph H) (hp : Proper H c) (hn : ¬ ∃ v, RainbowPath H c v)
    (r : Vertex) (hr : 5 ≤ degree H r) : H.card ≤ 60 := by
  classical
  let X := (L r 3).filter fun x => 4 ≤ degree H x
  let t := fun z => (toSet H z (L r 1)).card
  let b := fun x => (toSet H x (L r 2)).card
  let A := ∑ z ∈ L r 2, (2 - t z)
  let I := ∑ z ∈ L r 2, (toSet H z X).card
  obtain ⟨hL1, hL2, hL3, hL5⟩ := layer_cards r
  -- (1): count the pair–high-triple cut at the pairs.
  have hI : 2 * I ≤ 3 * A := by
    dsimp only [I, A]
    rw [mul_sum, mul_sum]
    exact sum_le_sum (fun z hz => pair_table hH hp hn hr hz)
  have hIb : I = ∑ x ∈ X, b x := cut_swap H _ _
  -- Count that same cut at the triples, bounding their total excess degree.
  have h3scale : 3 * (∑ x ∈ L r 3, degree H x) ≤ 90 + 2 * I := by
    have point : ∀ x ∈ L r 3, 3 * degree H x ≤ 9 + 2 * (if x ∈ X then b x else 0) := by
      intro x hx
      by_cases h : x ∈ X
      · have hc := (cube_counts r x).2.2.2 (mem_L.mp hx)
        have hb : b x ≤ 3 := (count_le_cube hH (Subset.rfl : L r 2 ⊆ L r 2)).trans_eq hc.1
        have hd : degree H x ≤ b x + 2 := by
          simpa only [hc.2] using degree_le_add H hH r x 2
        rw [ite_eq_left h]
        omega
      · have hd : degree H x < 4 := by
          by_contra! hh
          exact h (mem_filter.mpr ⟨hx, hh⟩)
        rw [ite_eq_right h]
        omega
    have hif : (∑ x ∈ L r 3, (if x ∈ X then b x else 0)) = I := by
      rw [hIb, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [X, mem_filter]
      tauto
    calc
      _ = ∑ x ∈ L r 3, 3 * degree H x := mul_sum ..
      _ ≤ ∑ x ∈ L r 3, (9 + 2 * (if x ∈ X then b x else 0)) := sum_le_sum point
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hif]; simp [hL3]
  -- (2): the two cuts touching layer 3 use at most 30 + A edges.
  have h3 : (∑ x ∈ L r 3, degree H x) ≤ 30 + A := by omega
  -- The L1–L2 cut loses exactly A edges out of its twenty possible edges.
  have h12 : A + (∑ z ∈ L r 2, t z) = 20 := by
    dsimp only [A]
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ L r 2, 2 := by
        apply sum_congr rfl
        intro z hz
        have hc := ((cube_counts r z).2.2.1 (mem_L.mp hz)).1
        have ht : t z ≤ 2 := (count_le_cube hH (Subset.rfl : L r 1 ⊆ L r 1)).trans_eq hc
        omega
      _ = _ := by simp [hL2]
  have h1 : (∑ x ∈ L r 1, degree H x) ≤ 25 - A := by
    suffices hh : (∑ x ∈ L r 1, degree H x) ≤ (∑ z ∈ L r 2, t z) + 5 by omega
    calc
      _ ≤ ∑ x ∈ L r 1, (b x + 1) := by
        apply sum_le_sum
        intro x hx
        have hc := (cube_counts r x).2.1 (mem_L.mp hx)
        simpa only [hc] using degree_le_add H hH r x 2
      _ = _ := by rw [sum_add_distrib, cut_swap H (L r 1) (L r 2)]; simp [hL1, t]
  have h5 : (∑ x ∈ L r 5, degree H x) ≤ 5 := by
    calc
      _ ≤ ∑ _ ∈ L r 5, 5 := sum_le_sum (fun x _ => degree_le_five hH x)
      _ = _ := by simp [hL5]
  -- Every edge is counted exactly once at its odd-layer endpoint.
  let O := (L r 1 ∪ L r 3) ∪ L r 5
  have odd_mem (x : Vertex) : x ∈ O ↔ layer r x % 2 = 1 := by
    have hh := layer_le r x
    simp only [O, mem_union, mem_L]
    omega
  have hodd : (∑ x ∈ O, degree H x) = H.card := by
    rw [selected_degrees hH O 1, mul_one]
    intro e he
    have hstep := layer_step r (hH e he).2
    have hxor : (e.1 ∈ O ∧ e.2 ∉ O) ∨ (e.2 ∈ O ∧ e.1 ∉ O) := by
      simp only [odd_mem]
      omega
    rw [filter_endpoints]
    rcases hxor with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · simp [ha, hb]
    · simp [ha, hb]
  have hdisj1 : Disjoint (L r 1) (L r 3) := layer_disjoint r (by decide)
  have hdisj2 : Disjoint (L r 1 ∪ L r 3) (L r 5) :=
    disjoint_union_left.mpr ⟨layer_disjoint r (by decide), layer_disjoint r (by decide)⟩
  rw [show O = (L r 1 ∪ L r 3) ∪ L r 5 from rfl, sum_union hdisj2, sum_union hdisj1] at hodd
  omega

private theorem edge_bound_ambient {C : Type*} (H : Finset Edge) (c : Edge → C)
    (hH : IsCubeSubgraph H) (hp : Proper H c) (hn : ¬ ∃ v, RainbowPath H c v) : H.card ≤ 64 := by
  classical
  by_cases hf : ∃ r, 5 ≤ degree H r
  · obtain ⟨r, hr⟩ := hf
    exact (full_root_bound hH hp hn r hr).trans (by decide)
  · push Not at hf
    have hs := selected_degrees hH (univ : Finset Vertex) 2 (by
      intro e he
      rw [filter_endpoints, inter_univ]
      simp [(hH e he).1.ne])
    have hb : (∑ x : Vertex, degree H x) ≤ 128 := calc
      _ ≤ ∑ _ : Vertex, 4 := sum_le_sum fun x _ => by have := hf x; omega
      _ = _ := by simp
    omega

/-- Adjacent edges in `H` have distinct colours. The function need not be
    defined on edges outside `H`. -/
def ProperColouring {C : Type*} (H : Finset Edge) (c : ↥H → C) : Prop :=
  ∀ (x y z : Vertex) (hy : edge x y ∈ H) (hz : edge x z ∈ H),
    y ≠ z → c ⟨edge x y, hy⟩ ≠ c ⟨edge x z, hz⟩

/-- Six distinct vertices, with five edges in `H` of five distinct colours. -/
def RainbowFive {C : Type*} (H : Finset Edge) (c : ↥H → C) (v : Fin 6 → Vertex) : Prop :=
  Function.Injective v ∧
    ∃ he : ∀ i : Fin 5, edge (v i.castSucc) (v i.succ) ∈ H,
      Function.Injective (fun i : Fin 5 => c ⟨edge (v i.castSucc) (v i.succ), he i⟩)

/-- Any properly edge-coloured subgraph of the five-cube without a simple
rainbow path of five edges has at most 64 edges. -/
theorem edge_bound {C : Type*} (H : Finset Edge) (c : ↥H → C)
    (hH : IsCubeSubgraph H) (hp : ProperColouring H c) (hn : ¬ ∃ v, RainbowFive H c v) :
    H.card ≤ 64 := by
  let c' : Edge → Option C := fun e => if he : e ∈ H then some (c ⟨e, he⟩) else none
  apply edge_bound_ambient H c' hH
  · intro x y z hxy hxz hne hcol
    apply hp x y z hxy hxz hne
    simpa [c', hxy, hxz] using hcol
  · rintro ⟨v, hv, he, hc⟩
    refine hn ⟨v, hv, he, ?_⟩
    intro i j hcol
    apply hc
    simpa [c', he i, he j] using congrArg some hcol

#print axioms edge_bound

end RainbowQ5
