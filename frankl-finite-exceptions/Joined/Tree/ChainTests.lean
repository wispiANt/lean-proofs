module

public import Joined.Tree.ClippedPartition
public import Joined.Tree.TreeRoot
public import Joined.Tree.TreeTests

@[expose] public section

open Finset Window

namespace WindowTree

/-- The position at the end of a prefix is the unique label added by
increasing its length by one. -/
theorem orderPrefix_succ {m n k : ℕ} (σ : Fin m ↪ Fin n) (hk : k < m) :
    orderPrefix σ (k+1) = insert (σ ⟨k, hk⟩) (orderPrefix σ k) := by
  ext x
  simp only [orderPrefix, mem_insert, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases hv' : v.val = k
    · exact Or.inl (congrArg σ (Fin.ext hv'))
    · exact Or.inr ⟨v, by omega, rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨⟨k, hk⟩, by simp, rfl⟩
    · exact ⟨v, by omega, rfl⟩

theorem orderPrefix_card {m n k : ℕ} (σ : Fin m ↪ Fin n) (hk : k ≤ m) :
    (orderPrefix σ k).card = k := by
  rw [orderPrefix, card_map]
  have heq : (univ.filter fun i : Fin m => i.val < k) =
      univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, card_map, card_univ, Fintype.card_fin]

/-- The pool at successive offsets changes by exactly one inside-to-outside
exchange. The two independently ordered parts may be embedded in any
common ground set. -/
theorem chainPrefix_move {m N n a b : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hdis : Disjoint (univ.map σ) (univ.map τ)) (ha : a < m) (hb : b < N) :
    let x := σ ⟨a, ha⟩
    let y := τ ⟨b, hb⟩
    let P := orderPrefix σ (a+1) ∪ orderPrefix τ b
    x ∈ P ∧ y ∉ P ∧
      orderPrefix σ a ∪ orderPrefix τ (b+1) = rightShift P x y := by
  intro x y P
  have hs (u : ℕ) : orderPrefix σ u ⊆ univ.map σ := map_subset_map.mpr (subset_univ _)
  have ht (u : ℕ) : orderPrefix τ u ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
  have hx : x ∈ univ.map σ := mem_map.mpr ⟨⟨a,ha⟩, mem_univ _, rfl⟩
  have hy : y ∈ univ.map τ := mem_map.mpr ⟨⟨b,hb⟩, mem_univ _, rfl⟩
  have hx₁ : x ∉ orderPrefix σ a := by
    rintro h
    obtain ⟨v, hv, he⟩ := mem_map.mp h
    have he' : v = ⟨a,ha⟩ := σ.injective he
    subst v
    exact (lt_irrefl a) (mem_filter.mp hv).2
  have hx₂ : x ∉ orderPrefix τ b := fun h => disjoint_left.mp hdis hx (ht _ h)
  have hy₁ : y ∉ orderPrefix σ (a+1) := fun h => disjoint_left.mp hdis (hs _ h) hy
  have hy₂ : y ∉ orderPrefix τ b := by
    rintro h
    obtain ⟨v, hv, he⟩ := mem_map.mp h
    have he' : v = ⟨b,hb⟩ := τ.injective he
    subst v
    exact (lt_irrefl b) (mem_filter.mp hv).2
  have hP : P = insert x (orderPrefix σ a ∪ orderPrefix τ b) := by
    change orderPrefix σ (a+1) ∪ orderPrefix τ b = _
    rw [orderPrefix_succ σ ha, insert_union]
  refine ⟨?_, fun h => (mem_union.mp h).elim hy₁ hy₂, ?_⟩
  · rw [hP]
    exact mem_insert_self _ _
  · rw [hP, rightShift, erase_insert (fun h => (mem_union.mp h).elim hx₁ hx₂),
      orderPrefix_succ τ hb, union_insert]

/-- Both low-level and completed-group tests remain true when the pool
is lowered by one offset without crossing the artificial bottom. -/
theorem nested_clipped_prefix {m N n a b h d low high : ℕ} {D : Family n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hdis : Disjoint (univ.map σ) (univ.map τ)) (ha : a < m) (hb : b < N)
    (hsep : ∀ u ∈ univ.map σ, ∀ v ∉ univ.map σ, u < v)
    (hD : Shifted D) (hroom : h*low < a+1)
    (hpass : clippedPartition D (univ.map σ) h d low high (orderPrefix σ (a+1) ∪ orderPrefix τ b)) :
    clippedPartition D (univ.map σ) h d low high (orderPrefix σ a ∪ orderPrefix τ (b+1)) := by
  obtain ⟨hx, hy, he⟩ := chainPrefix_move σ τ hdis ha hb
  have hxI : σ ⟨a,ha⟩ ∈ univ.map σ := mem_map.mpr ⟨_, mem_univ _, rfl⟩
  have hyI : τ ⟨b,hb⟩ ∉ univ.map σ :=
    fun h => disjoint_left.mp hdis h (mem_map.mpr ⟨_, mem_univ _, rfl⟩)
  rw [he]
  refine clippedPartition_shift hD hpass hx hy (hsep _ hxI _ hyI) (fun _ => hxI) hsep
    (fun _ _ => ?_)
  have hs : orderPrefix σ (a+1) ⊆ univ.map σ := map_subset_map.mpr (subset_univ _)
  have ht : orderPrefix τ b ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
  rw [union_inter_distrib_right, inter_eq_left.mpr hs,
    Finset.disjoint_iff_inter_eq_empty.mp (hdis.symm.mono_left ht), union_empty,
    orderPrefix_card _ (by omega)]
  exact hroom

theorem nested_repair_prefix {m N n a b h d upper budget : ℕ} {D : Family n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hdis : Disjoint (univ.map σ) (univ.map τ)) (ha : a < m) (hb : b < N)
    (hsep : ∀ u ∈ univ.map σ, ∀ v ∉ univ.map σ, u < v) (hD : Shifted D)
    (hpass : upperRankRepair D (univ.map σ) h d upper budget (orderPrefix σ (a+1) ∪ orderPrefix τ b)) :
    upperRankRepair D (univ.map σ) h d upper budget (orderPrefix σ a ∪ orderPrefix τ (b+1)) := by
  obtain ⟨hx, hy, he⟩ := chainPrefix_move σ τ hdis ha hb
  have hxI : σ ⟨a,ha⟩ ∈ univ.map σ := mem_map.mpr ⟨_, mem_univ _, rfl⟩
  have hyI : τ ⟨b,hb⟩ ∉ univ.map σ :=
    fun h => disjoint_left.mp hdis h (mem_map.mpr ⟨_, mem_univ _, rfl⟩)
  rw [he]
  exact upperRankRepair_shift hD hx hy (hsep _ hxI _ hyI) (fun _ => hxI) hpass

end WindowTree
