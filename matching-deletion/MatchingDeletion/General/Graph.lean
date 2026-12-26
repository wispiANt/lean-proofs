module

public import MatchingDeletion.Defs
public import MatchingDeletion.General.Rows
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! Row interface generalized from the public MatchingDeletion.Example. -/
namespace MatchingDeletion.General
open Hypergraph
variable {r n C : ℕ}

def vtx (p : Fin r) (i : Fin n) : Fin (r*n) := finProdFinEquiv (p,i)

/-- The vertices of a row. -/
def row (f : Fin r → Fin n) : Set (Fin (r * n)) := Set.range fun p ↦ vtx p (f p)

/-- The hypergraph of allowed rows. -/
def Ex (L : Layout r n C) : Hypergraph (Fin (r * n)) where
  vertexSet := Set.univ
  edgeSet := row '' {f | Good L f}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma vtx_inj {p q : Fin r} {i j : Fin n} : vtx p i = vtx q j ↔ p = q ∧ i = j := by
  rw [vtx,vtx,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

lemma vtx_surj (v : Fin (r*n)) : ∃ p i, vtx p i = v := by
  obtain ⟨⟨p,i⟩,h⟩ := finProdFinEquiv.surjective v
  exact ⟨p,i,h⟩

lemma vtx_mem_row {p : Fin r} {i : Fin n} {f : Fin r → Fin n} : vtx p i ∈ row f ↔ i = f p := by
  simp only [row, Set.mem_range, vtx_inj]
  exact ⟨by rintro ⟨q, rfl, rfl⟩; rfl, fun h ↦ ⟨p, rfl, h.symm⟩⟩

lemma row_injective : Function.Injective (@row r n) := fun _ _ h ↦ funext fun _ ↦
  vtx_mem_row.mp (h ▸ vtx_mem_row.mpr rfl)

lemma disjoint_row {f g : Fin r → Fin n} : Disjoint (row f) (row g) ↔ ∀ p, f p ≠ g p := by
  constructor
  · intro h p e
    exact Set.disjoint_left.mp h (vtx_mem_row.mpr rfl) (vtx_mem_row.mpr e)
  · intro h
    refine Set.disjoint_left.mpr fun v hf hg ↦ ?_
    obtain ⟨p, i, rfl⟩ := vtx_surj v
    exact h p ((vtx_mem_row.mp hf).symm.trans (vtx_mem_row.mp hg))

variable (L : Layout r n C)

theorem Ex_isPartite : (Ex L).IsPartite r := by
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


open scoped Classical in
/-- The deleted positions of part `p`. -/
noncomputable def del (S : Set (Fin (r * n))) (p : Fin r) : Finset (Fin n) := {i | vtx p i ∈ S}

lemma mem_del {S : Set (Fin (r * n))} {p : Fin r} {i : Fin n} : i ∈ del S p ↔ vtx p i ∈ S := by
  simp [del]

open Finset in
lemma encard_eq (S : Set (Fin (r * n))) : S.encard = ((∑ p, #(del S p) : ℕ) : ℕ∞) := by
  classical
  have hinj : Function.Injective fun x : (_ : Fin r) × Fin n ↦ vtx x.1 x.2 := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain ⟨rfl, rfl⟩ := vtx_inj.mp h
    rfl
  have : S = (((univ : Finset (Fin r)).sigma (del S)).map ⟨_, hinj⟩ : Finset (Fin (r * n))) := by
    ext v
    obtain ⟨p, i, rfl⟩ := vtx_surj v
    simp only [coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe, mem_sigma, mem_univ,
      true_and, mem_del]
    exact ⟨fun h ↦ ⟨⟨p, i⟩, h, rfl⟩, by rintro ⟨x, hx, h⟩; exact h ▸ hx⟩
  conv_lhs => rw [this]
  rw [Set.encard_coe_eq_coe_finsetCard, card_map, card_sigma]

lemma row_mem_delete {S : Set (Fin (r * n))} {f : Fin r → Fin n} :
    row f ∈ E((Ex L).deleteVertices S) ↔ Good L f ∧ ∀ p, f p ∉ del S p := by
  constructor
  · rintro ⟨⟨g, hg, h⟩, hS⟩
    obtain rfl := row_injective h
    exact ⟨hg, fun p hp ↦ hS (vtx_mem_row.mpr rfl) (mem_del.mp hp)⟩
  · rintro ⟨hf, h⟩
    refine ⟨⟨f, hf, rfl⟩, ?_⟩
    rintro _ ⟨p, rfl⟩ hp
    exact h p (mem_del.mpr hp)

/-- Disjoint rows give a matching. -/
theorem le_matchingNum (hr : 3 ≤ r) {S : Set (Fin (r * n))} {m : ℕ} (F : Fin m → Fin r → Fin n)
    (good : ∀ j, Good L (F j)) (avoid : ∀ j p, F j p ∉ del S p)
    (inj : ∀ p, Function.Injective fun j ↦ F j p) :
    (m : ℕ∞) ≤ ((Ex L).deleteVertices S).matchingNum := by
  have hF : Function.Injective fun j ↦ row (F j) := fun j k h ↦
    inj ⟨0,by omega⟩ (congrFun (row_injective h) ⟨0,by omega⟩)
  refine le_sSup ⟨Set.range fun j ↦ row (F j), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (row_mem_delete L).mpr ⟨good j, avoid j⟩
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
    exact disjoint_row.mpr fun p h ↦ hne (by rw [inj p h])
  · rw [← Set.image_univ, hF.encard_image, Set.encard_univ]
    simp

/-- A bound for all families of disjoint rows bounds the matching number. -/
theorem matchingNum_le {S : Set (Fin (r * n))} {b : ℕ}
    (h : ∀ (m : ℕ) (F : Fin m → Fin r → Fin n), (∀ j, Good L (F j)) → (∀ j p, F j p ∉ del S p) →
      (∀ p, Function.Injective fun j ↦ F j p) → m ≤ b) :
    ((Ex L).deleteVertices S).matchingNum ≤ b := by
  refine sSup_le ?_
  rintro _ ⟨M, ⟨hE, hd⟩, rfl⟩
  rw [← (Set.toFinite M).cast_ncard_eq, Nat.cast_le]
  let := (Set.toFinite M).fintype
  let e : Fin M.ncard ≃ M := (Fintype.equivFinOfCardEq (α := ↥M) (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  have hr : ∀ j, ∃ f, row f = (e j).1 := fun j ↦
    let ⟨⟨f, _, hf⟩, _⟩ := hE (e j).2
    ⟨f, hf⟩
  choose F hF using hr
  have hm : ∀ j, Good L (F j) ∧ ∀ p, F j p ∉ del S p := fun j ↦
    (row_mem_delete L).mp (hF j ▸ hE (e j).2)
  refine h _ F (fun j ↦ (hm j).1) (fun j ↦ (hm j).2) fun p j k hjk ↦ ?_
  by_contra hne
  have : (e j).1 ≠ (e k).1 := fun h ↦ hne (e.injective (Subtype.ext h))
  have := hd (e j).2 (e k).2 this
  rw [← hF, ← hF] at this
  exact disjoint_row.mp this p hjk

lemma delete_empty : (Ex L).deleteVertices ∅ = Ex L := by
  ext <;> simp [deleteVertices, induce]

/-- A concrete surviving family, indexed by its height. -/
def Survives (S : Set (Fin (r*n))) (m : ℕ) : Prop :=
  ∃ F : Fin m → Fin r → Fin n, (∀ j, Good L (F j)) ∧ (∀ j p, F j p ∉ del S p) ∧
    ∀ p, Function.Injective fun j ↦ F j p

lemma remove_one {S : Set (Fin (r*n))} (v : Fin (r*n)) {m : ℕ}
    (hs : Survives L S (m+1)) : Survives L (insert v S) m := by
  obtain ⟨p,i,rfl⟩ := vtx_surj v
  obtain ⟨F,good,av,inj⟩ := hs
  obtain ⟨j,hj⟩ : ∃ j, ∀ k, F k p = i → k = j := by
    by_cases ex : ∃ k, F k p = i
    · obtain ⟨j,hj⟩ := ex
      exact ⟨j, fun k hk ↦ inj p (hk.trans hj.symm)⟩
    · exact ⟨0, fun k hk ↦ (ex ⟨k,hk⟩).elim⟩
  refine ⟨fun k ↦ F (j.succAbove k), fun _ ↦ good _, fun k q h ↦ ?_,
    fun q ↦ (inj q).comp Fin.succAbove_right_injective⟩
  rcases mem_del.mp h with eq|h
  · obtain ⟨rfl,he⟩ := vtx_inj.mp eq
    exact Fin.succAbove_ne j k (hj _ he)
  · exact av _ _ (mem_del.mpr h)

end MatchingDeletion.General
