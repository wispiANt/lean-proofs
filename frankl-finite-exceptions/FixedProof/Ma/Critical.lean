module

public import FixedProof.Ma.Basic
public import FixedProof.Ma.Undo
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 3: pivots and critical tuples. The last point `m` of `[m] = {1, .., m}` is `e`,
with `e.val + 1 = m`. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

/-- right-shifted inside `[m]` -/
def RightOn (m : ℕ) (D : Family n) : Prop :=
  ∀ A ∈ D, ∀ x ∈ A, ∀ y : Fin n, x < y → y.val < m → y ∉ A → insert y (A.erase x) ∈ D

/-- `D` is an inclusion-maximal right-shifted admissible family on `[m]`. -/
structure Good (r t m : ℕ) (e : Fin n) (D : Family n) : Prop where
  he : e.val + 1 = m
  hr : 3 ≤ r
  ht : 1 ≤ t
  htm : t < m
  sub : ∀ A ∈ D, A ⊆ seg n m
  down : Downward D
  right : RightOn m D
  cov : UnionBound (m - t) (fun _ : Fin r => D)
  max : ∀ A ⊆ seg n m, UnionBound (m - t) (fun _ : Fin r => insert A D) → A ∈ D

/-- the pivots: members without the last point that cannot be extended by it -/
def Piv (e : Fin n) (D : Family n) : Family n := D.filter fun A => e ∉ A ∧ insert e A ∉ D

theorem mem_Piv {e : Fin n} {D : Family n} {A : PointSet n} : A ∈ Piv e D ↔ A ∈ D ∧ e ∉ A ∧ insert e A ∉ D := by simp [Piv]

/-- critical tuples -/
def Crt (L : ℕ) (e : Fin n) (D : Family n) (X : Fin r → PointSet n) : Prop :=
  (∀ i, X i ∈ D ∧ e ∉ X i) ∧ (univ.biUnion X).card = L

theorem mem_upd {X : Fin r → PointSet n} {i : Fin r} {A : PointSet n} {x : Fin n} :
    x ∈ univ.biUnion (Function.update X i A) ↔ x ∈ A ∨ ∃ j, j ≠ i ∧ x ∈ X j := by
  simp only [mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst h; left; simpa using hj
    · right; exact ⟨j, h, by simpa [h] using hj⟩
  · rintro (h | ⟨j, h, hj⟩)
    · exact ⟨i, by simpa using h⟩
    · exact ⟨j, by simpa [h] using hj⟩

theorem mem_union' {X : Fin r → PointSet n} {x : Fin n} : x ∈ univ.biUnion X ↔ ∃ i, x ∈ X i := by simp

namespace Good
variable {e : Fin n} {D : Family n}

theorem upd_mem {X : Fin r → PointSet n} (hX : ∀ i, X i ∈ D) (i : Fin r) {A : PointSet n} (hA : A ∈ D) (j : Fin r) :
    Function.update X i A j ∈ D := by
  by_cases h : j = i
  · subst h; simpa using hA
  · simpa [h] using hX j

theorem mn (G : Good r t m e D) : m ≤ n := by have := e.2; have := G.he; omega

theorem crt_mem (_G : Good r t m e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) (i : Fin r) : X i ∈ D := (hX.1 i).1

theorem crt_e {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) : e ∉ univ.biUnion X := fun h => by
  obtain ⟨i, hi⟩ := mem_union'.mp h; exact (hX.1 i).2 hi

/-- a member containing `e` together with the union of a critical tuple is impossible -/
theorem no_gain (G : Good r t m e D) {X Y : Fin r → PointSet n} (hX : Crt (m - t) e D X) (hY : ∀ i, Y i ∈ D)
    (h : ∀ x, (∃ i, x ∈ X i) → ∃ i, x ∈ Y i) (he : ∃ i, e ∈ Y i) : False := by
  have h1 : insert e (univ.biUnion X) ⊆ univ.biUnion Y := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union'.mpr he
    · exact mem_union'.mpr (h x (mem_union'.mp hx))
  have h2 := card_le_card h1
  rw [card_insert_of_notMem (crt_e hX), hX.2] at h2
  have := G.cov Y hY
  omega

theorem crt_piv (G : Good r t m e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) (i : Fin r) : X i ∈ Piv e D := by
  refine mem_Piv.mpr ⟨(hX.1 i).1, (hX.1 i).2, fun h => ?_⟩
  refine G.no_gain hX (Y := Function.update X i (insert e (X i))) (upd_mem (G.crt_mem hX) i h) ?_ ⟨i, by simp⟩
  rintro x ⟨j, hj⟩
  rw [← mem_union', mem_upd]
  by_cases h : j = i
  · subst h; exact Or.inl (mem_insert_of_mem hj)
  · exact Or.inr ⟨j, h, hj⟩

theorem lt_e (G : Good r t m e D) {A : PointSet n} (hA : A ∈ D) {x : Fin n} (hx : x ∈ A) (hxe : x ≠ e) : x < e := by
  have h1 := mem_seg.mp (G.sub A hA hx); have := G.he
  have : x.val ≠ e.val := fun h => hxe (Fin.ext h)
  exact Fin.lt_def.mpr (by omega)

theorem crt_disj (G : Good r t m e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (X i) (X j) := by
  refine disjoint_left.mpr fun x hi hj => ?_
  have hxe : x ≠ e := fun h => (hX.1 i).2 (h ▸ hi)
  have h1 := G.right (X i) (hX.1 i).1 x hi e (G.lt_e (hX.1 i).1 hi hxe) (by have := G.he; omega) (hX.1 i).2
  refine G.no_gain hX (Y := Function.update X i _) (upd_mem (G.crt_mem hX) i h1) ?_ ⟨i, by simp⟩
  rintro y ⟨l, hl⟩
  rw [← mem_union', mem_upd]
  by_cases h : l = i
  · subst h
    by_cases h2 : y = x
    · exact Or.inr ⟨j, hij.symm, h2 ▸ hj⟩
    · exact Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨h2, hl⟩))
  · exact Or.inr ⟨l, h, hl⟩

theorem piv_crt (G : Good r t m e D) {F : PointSet n} (hF : F ∈ Piv e D) :
    ∃ X : Fin r → PointSet n, Crt (m - t) e D X ∧ ∃ i, X i = F := by
  obtain ⟨h1, h2, h3⟩ := mem_Piv.mp hF
  have h4 : insert e F ⊆ seg n m := insert_subset (mem_seg.mpr (by have := G.he; omega)) (G.sub F h1)
  have h5 : ¬ UnionBound (m - t) (fun _ : Fin r => insert (insert e F) D) := fun h => h3 (G.max _ h4 h)
  unfold UnionBound at h5
  push Not at h5
  obtain ⟨Y, hY, hc⟩ := h5
  have hD : ∀ i, (Y i).erase e ∈ D := fun i => by
    rcases mem_insert.mp (hY i) with h | h
    · rw [h, erase_insert h2]; exact h1
    · exact G.down _ h _ (erase_subset _ _)
  refine ⟨fun i => (Y i).erase e, ⟨fun i => ⟨hD i, notMem_erase _ _⟩, le_antisymm (G.cov _ hD) ?_⟩, ?_⟩
  · have : univ.biUnion Y ⊆ insert e (univ.biUnion fun i => (Y i).erase e) := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_union'.mp hx
      by_cases h : x = e
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_union'.mpr ⟨i, mem_erase.mpr ⟨h, hi⟩⟩)
    have := (card_le_card this).trans (card_insert_le _ _)
    omega
  · by_contra hn
    push Not at hn
    have : ∀ i, Y i ∈ D := fun i => by
      rcases mem_insert.mp (hY i) with h | h
      · exact absurd (by simp only [h, erase_insert h2]) (hn i)
      · exact h
    have := G.cov Y this
    omega

theorem crt_sum (G : Good r t m e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) : ∑ i, (X i).card = m - t := by
  rw [← hX.2, card_biUnion fun i _ j _ h => G.crt_disj hX h]

theorem crt_ne (G : Good r t m e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) (i : Fin r) : (X i).Nonempty := by
  by_contra hn
  have h0 : X i = ∅ := not_nonempty_iff_eq_empty.mp hn
  have h1 : (univ.biUnion X).Nonempty := by rw [← card_pos, hX.2]; have := G.htm; omega
  obtain ⟨x, hx⟩ := h1
  obtain ⟨j, hj⟩ := mem_union'.mp hx
  have hij : i ≠ j := by rintro rfl; rw [h0] at hj; exact absurd hj (notMem_empty _)
  have h2 : ({x} : PointSet n) ∈ D := G.down _ (hX.1 j).1 _ (singleton_subset_iff.mpr hj)
  have h3 : Crt (m - t) e D (Function.update X i {x}) := by
    refine ⟨fun l => ?_, ?_⟩
    · by_cases h : l = i
      · subst h
        rw [Function.update_self]
        exact ⟨h2, fun h => (hX.1 j).2 (by rwa [mem_singleton.mp h])⟩
      · rw [Function.update_of_ne h]; exact hX.1 l
    · rw [← hX.2]; congr 1; ext y
      rw [mem_upd, mem_union', mem_singleton]
      constructor
      · rintro (rfl | ⟨l, _, h⟩)
        · exact ⟨j, hj⟩
        · exact ⟨l, h⟩
      · rintro ⟨l, h⟩
        refine Or.inr ⟨l, ?_, h⟩
        rintro rfl; rw [h0] at h; exact absurd h (notMem_empty _)
  have h4 := G.crt_disj h3 hij
  rw [Function.update_self, Function.update_of_ne hij.symm] at h4
  exact disjoint_left.mp h4 (mem_singleton_self x) hj

/-- two entries of a critical tuple leave room for the `r - 2` others -/
theorem crt_two (G : Good r t m e D) {X : Fin r → PointSet n} (hX : Crt (m - t) e D X) {i j : Fin r} (hij : i ≠ j) :
    (X i).card + (X j).card + (r - 2) ≤ m - t := by
  rw [← G.crt_sum hX, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase (univ.erase i) _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have h1 : ∑ l ∈ (univ.erase i).erase j, 1 ≤ ∑ l ∈ (univ.erase i).erase j, (X l).card :=
    sum_le_sum fun l _ => card_pos.mpr (G.crt_ne hX l)
  rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin] at h1
  simp only [smul_eq_mul, mul_one] at h1
  omega

end Good
end Ma
