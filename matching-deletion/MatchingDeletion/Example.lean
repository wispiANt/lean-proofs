module

public import MatchingDeletion.Defs
public import MatchingDeletion.Rows
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# The hypergraph on 33 vertices

`vtx p i` is position `i` of part `p`, the vertex `11 p + i` of `Fin 33`.
-/

namespace MatchingDeletion

open Hypergraph

/-- Position `i` of part `p`. -/
def vtx (p : Fin 3) (i : Fin 11) : Fin 33 := ⟨11 * p.val + i.val, by omega⟩

/-- The vertices of a row. -/
def row (f : Fin 3 → Fin 11) : Set (Fin 33) := Set.range fun p ↦ vtx p (f p)

/-- The 33-vertex example. -/
def Ex : Hypergraph (Fin 33) where
  vertexSet := Set.univ
  edgeSet := row '' {f | Good f}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma vtx_inj {p q : Fin 3} {i j : Fin 11} : vtx p i = vtx q j ↔ p = q ∧ i = j := by
  simp only [vtx, Fin.ext_iff]
  omega

lemma vtx_surj (v : Fin 33) : ∃ p i, vtx p i = v :=
  ⟨⟨v / 11, by omega⟩, ⟨v % 11, by omega⟩, by simp only [vtx, Fin.ext_iff]; omega⟩

lemma vtx_mem_row {p : Fin 3} {i : Fin 11} {f : Fin 3 → Fin 11} : vtx p i ∈ row f ↔ i = f p := by
  simp only [row, Set.mem_range, vtx_inj]
  exact ⟨by rintro ⟨q, rfl, rfl⟩; rfl, fun h ↦ ⟨p, rfl, h.symm⟩⟩

lemma row_injective : Function.Injective row := fun _ _ h ↦ funext fun _ ↦
  vtx_mem_row.mp (h ▸ vtx_mem_row.mpr rfl)

lemma disjoint_row {f g : Fin 3 → Fin 11} : Disjoint (row f) (row g) ↔ ∀ p, f p ≠ g p := by
  constructor
  · intro h p e
    exact Set.disjoint_left.mp h (vtx_mem_row.mpr rfl) (vtx_mem_row.mpr e)
  · intro h
    refine Set.disjoint_left.mpr fun v hf hg ↦ ?_
    obtain ⟨p, i, rfl⟩ := vtx_surj v
    exact h p ((vtx_mem_row.mp hf).symm.trans (vtx_mem_row.mp hg))

theorem Ex_isPartite : Ex.IsPartite 3 := by
  refine ⟨fun p ↦ Set.range (vtx p), fun p q hpq ↦ ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    exact hpq (vtx_inj.mp h).1.symm
  · refine Set.eq_univ_of_forall fun v ↦ ?_
    obtain ⟨p, i, rfl⟩ := vtx_surj v
    exact Set.mem_iUnion.mpr ⟨p, i, rfl⟩
  · rintro _ ⟨f, -, rfl⟩ p
    refine ⟨vtx p (f p), ⟨vtx_mem_row.mpr rfl, f p, rfl⟩, ?_⟩
    rintro _ ⟨h, i, rfl⟩
    rw [vtx_mem_row.mp h]

theorem Ex_nonempty : E(Ex).Nonempty :=
  ⟨_, fun _ ↦ 7, .inl fun _ ↦ le_rfl, rfl⟩

open scoped Classical in
/-- The deleted positions of part `p`. -/
noncomputable def del (S : Set (Fin 33)) (p : Fin 3) : Finset (Fin 11) := {i | vtx p i ∈ S}

lemma mem_del {S : Set (Fin 33)} {p : Fin 3} {i : Fin 11} : i ∈ del S p ↔ vtx p i ∈ S := by
  simp [del]

open Finset in
lemma encard_eq (S : Set (Fin 33)) : S.encard = ((∑ p, #(del S p) : ℕ) : ℕ∞) := by
  classical
  have hinj : Function.Injective fun x : (_ : Fin 3) × Fin 11 ↦ vtx x.1 x.2 := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain ⟨rfl, rfl⟩ := vtx_inj.mp h
    rfl
  have : S = (((univ : Finset (Fin 3)).sigma (del S)).map ⟨_, hinj⟩ : Finset (Fin 33)) := by
    ext v
    obtain ⟨p, i, rfl⟩ := vtx_surj v
    simp only [coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe, mem_sigma, mem_univ,
      true_and, mem_del]
    exact ⟨fun h ↦ ⟨⟨p, i⟩, h, rfl⟩, by rintro ⟨x, hx, h⟩; exact h ▸ hx⟩
  conv_lhs => rw [this]
  rw [Set.encard_coe_eq_coe_finsetCard, card_map, card_sigma]

lemma row_mem_delete {S : Set (Fin 33)} {f : Fin 3 → Fin 11} :
    row f ∈ E(Ex.deleteVertices S) ↔ Good f ∧ ∀ p, f p ∉ del S p := by
  constructor
  · rintro ⟨⟨g, hg, h⟩, hS⟩
    obtain rfl := row_injective h
    exact ⟨hg, fun p hp ↦ hS (vtx_mem_row.mpr rfl) (mem_del.mp hp)⟩
  · rintro ⟨hf, h⟩
    refine ⟨⟨f, hf, rfl⟩, ?_⟩
    rintro _ ⟨p, rfl⟩ hp
    exact h p (mem_del.mpr hp)

/-- Disjoint rows give a matching. -/
theorem le_matchingNum {S : Set (Fin 33)} {m : ℕ} (F : Fin m → Fin 3 → Fin 11)
    (good : ∀ j, Good (F j)) (avoid : ∀ j p, F j p ∉ del S p)
    (inj : ∀ p, Function.Injective fun j ↦ F j p) :
    (m : ℕ∞) ≤ (Ex.deleteVertices S).matchingNum := by
  have hF : Function.Injective fun j ↦ row (F j) := fun j k h ↦
    inj 0 (congrFun (row_injective h) 0)
  refine le_sSup ⟨Set.range fun j ↦ row (F j), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact row_mem_delete.mpr ⟨good j, avoid j⟩
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
    exact disjoint_row.mpr fun p h ↦ hne (by rw [inj p h])
  · rw [← Set.image_univ, hF.encard_image, Set.encard_univ]
    simp

/-- A bound for all families of disjoint rows bounds the matching number. -/
theorem matchingNum_le {S : Set (Fin 33)} {b : ℕ}
    (h : ∀ (m : ℕ) (F : Fin m → Fin 3 → Fin 11), (∀ j, Good (F j)) → (∀ j p, F j p ∉ del S p) →
      (∀ p, Function.Injective fun j ↦ F j p) → m ≤ b) :
    (Ex.deleteVertices S).matchingNum ≤ b := by
  refine sSup_le ?_
  rintro _ ⟨M, ⟨hE, hd⟩, rfl⟩
  rw [← (Set.toFinite M).cast_ncard_eq, Nat.cast_le]
  let e : Fin M.ncard ≃ M := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq M)).symm
  have hr : ∀ j, ∃ f, row f = (e j).1 := fun j ↦
    let ⟨⟨f, _, hf⟩, _⟩ := hE (e j).2
    ⟨f, hf⟩
  choose F hF using hr
  have hm : ∀ j, Good (F j) ∧ ∀ p, F j p ∉ del S p := fun j ↦
    row_mem_delete.mp (hF j ▸ hE (e j).2)
  refine h _ F (fun j ↦ (hm j).1) (fun j ↦ (hm j).2) fun p j k hjk ↦ ?_
  by_contra hne
  have : (e j).1 ≠ (e k).1 := fun h ↦ hne (e.injective (Subtype.ext h))
  have := hd (e j).2 (e k).2 this
  rw [← hF, ← hF] at this
  exact disjoint_row.mp this p hjk

/-- Deleting at most two vertices leaves eight disjoint edges and deleting at most four leaves
seven. -/
theorem le_matchingNum_delete {S : Set (Fin 33)} {m d : ℕ} (hS : S.encard = d) (h7 : 7 ≤ m)
    (h1 : d + m ≤ 11) (h2 : 3 * m + d ≤ 26) : (m : ℕ∞) ≤ (Ex.deleteVertices S).matchingNum := by
  have hd : ∑ p, (del S p).card = d := by
    rw [encard_eq] at hS
    exact_mod_cast hS
  obtain ⟨F, good, avoid, inj⟩ := exists_rows (del S) m h7 (by omega) (by omega)
  exact le_matchingNum F good avoid inj

lemma delete_empty : Ex.deleteVertices ∅ = Ex := by
  ext <;> simp [deleteVertices, induce]

/-- The matching number of the example. -/
theorem Ex_matchingNum : Ex.matchingNum = 8 := by
  rw [← delete_empty]
  refine le_antisymm (matchingNum_le (b := 8) fun m F good avoid inj ↦ ?_)
    (le_matchingNum_delete (m := 8) (d := 0) (by simp) (by norm_num) (by norm_num) (by norm_num))
  have := rows_le _ m F good avoid inj
  omega

/-- Three zeros of one part. -/
def three : Set (Fin 33) := {7, 8, 9}

/-- Five vertices of one part. -/
def five : Set (Fin 33) := {0, 1, 2, 3, 4}

lemma encard_three : three.encard = 3 := by
  have : three = (({7, 8, 9} : Finset (Fin 33)) : Set (Fin 33)) := by simp [three]
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  rfl

lemma encard_five : five.encard = 5 := by
  have : five = (({0, 1, 2, 3, 4} : Finset (Fin 33)) : Set (Fin 33)) := by simp [five]
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  rfl

theorem delete_three : (Ex.deleteVertices three).matchingNum ≤ (7 : ℕ) := by
  refine matchingNum_le fun m F good avoid inj ↦ ?_
  have h := rows_le _ m F good avoid inj
  have h0 : ({7, 8, 9} : Finset (Fin 11)) ⊆ {x ∈ del three 0 | 7 ≤ x.val} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [mem_del, three, vtx]
  have h1 := Finset.card_le_card h0
  have h2 : ({7, 8, 9} : Finset (Fin 11)).card = 3 := by decide
  rw [Fin.sum_univ_three] at h
  omega

theorem delete_five : (Ex.deleteVertices five).matchingNum ≤ (6 : ℕ) := by
  refine matchingNum_le fun m F _ avoid inj ↦ ?_
  have h := rows_le_part _ m F avoid inj 0
  have h0 : ({0, 1, 2, 3, 4} : Finset (Fin 11)) ⊆ del five 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [mem_del, five, vtx]
  have h1 := Finset.card_le_card h0
  have h2 : ({0, 1, 2, 3, 4} : Finset (Fin 11)).card = 5 := by decide
  omega

end MatchingDeletion
