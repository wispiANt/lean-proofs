module
public import FourHoles.Sharp.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
structure Drawing (n : ℕ) where
  p : ℕ → Point
  R : Finset Point
  B : Finset Point
  disj : Disjoint R B
  cover : ∀ q, q ∈ R ∪ B ↔ ∃ i < n, p i = q
  sorted : ∀ {i j}, i < j → j < n → p i 0 < p j 0
  gp : GeneralPosition (R ∪ B)
  avoids : ¬ HasHole R B

variable {n i j k l : ℕ}
namespace Drawing
variable (d : Drawing n)

def red (i : ℕ) := d.p i ∈ d.R
def up (i j k : ℕ) := Turn (d.p i) (d.p j) (d.p k)
def below (i j : ℕ) := d.p i 1 < d.p j 1
def block (i j k l : ℕ) :=
  d.p l ∈ convexHull ℝ ({d.p i,d.p j,d.p k} : Set Point)
def marked (i j k : ℕ) :=
  (d.red i ↔ d.red j) ∧ (d.red j ↔ d.red k) ∧ EmptyTri (d.R ∪ d.B) (d.p i) (d.p j) (d.p k)

theorem mem (hi : i < n) : d.p i ∈ d.R ∪ d.B := (d.cover _).mpr ⟨i,hi,rfl⟩

theorem ne (h : i < j) (hj : j < n) : d.p i ≠ d.p j :=
  fun e => (d.sorted h hj).ne (congrFun e 0)

theorem nz (a : i < j) (b : j < k) (c : k < n) : area (d.p i) (d.p j) (d.p k) ≠ 0 :=
  gpArea d.gp (d.mem (by omega)) (d.mem (by omega)) (d.mem c)
    (d.ne a (by omega)) (d.ne (by omega) c) (d.ne b c)

theorem mono (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (a : d.red i ↔ d.red j) (b : d.red i ↔ d.red k) (c : d.red i ↔ d.red l) :
    ({d.p i,d.p j,d.p k,d.p l} : Finset Point) ⊆ d.R ∨
      ({d.p i,d.p j,d.p k,d.p l} : Finset Point) ⊆ d.B := by
  by_cases r : d.red i
  · left
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact r
    · exact a.mp r
    · exact b.mp r
    · exact c.mp r
  · right
    intro x hx
    have blue : ∀ t < n, ¬d.red t → d.p t ∈ d.B :=
      fun t ht nr => (Finset.mem_union.mp (d.mem ht)).resolve_left nr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact blue _ hi r
    · exact blue _ hj (mt a.mpr r)
    · exact blue _ hk (mt b.mpr r)
    · exact blue _ hl (mt c.mpr r)

theorem noDiagonal (a : i < j) (b : j < k) (c : k < l) (r : l < n) :
    (d.marked i j k → d.marked i k l → ¬ (d.up i j k ↔ d.up j k l)) ∧
    (d.marked i j l → d.marked i k l → (d.up i j l ↔ d.up i k l)) := by
  have h := @forbidden (d.p i) (d.p j) (d.p k) (d.p l) d.R d.B d.gp d.avoids
  have use : ∀ t, d.marked i j t → d.marked i k l →
      (EmptyTri (d.R ∪ d.B) (d.p i) (d.p j) (d.p k) →
        EmptyTri (d.R ∪ d.B) (d.p i) (d.p k) (d.p l) → ¬ (d.up i j k ↔ d.up j k l)) ∧
      (EmptyTri (d.R ∪ d.B) (d.p i) (d.p j) (d.p l) →
        EmptyTri (d.R ∪ d.B) (d.p i) (d.p k) (d.p l) → (d.up i j l ↔ d.up i k l)) := by
    intro t e f
    exact h (d.mono (by omega) (by omega) (by omega) r e.1 f.1 (f.1.trans f.2.1))
      (d.sorted a (by omega)) (d.sorted b (by omega)) (d.sorted c r)
      (d.nz a b (by omega)) (d.nz (a.trans b) c r) (d.nz b c r) (d.nz a (b.trans c) r)
  exact ⟨fun e f => (use k e f).1 e.2.2 f.2.2,fun e f => (use l e f).2 e.2.2 f.2.2⟩

theorem changes (a : i < j) (b : j < k) (c : k < l) (r : l < n) :
    (d.block i j l k → (d.up i k l ↔ ¬ d.up j k l)) ∧
    (d.block i k l j → (d.up i j k ↔ ¬ d.up i j l)) :=
  witnessSigns _ _ _ _ (d.nz a b (by omega)) (d.nz a (b.trans c) r)
    (d.nz (a.trans b) c r) (d.nz b c r)

theorem horizontal (u v : ℝ) : Convex ℝ {x : Point | u ≤ x 0 ∧ x 0 ≤ v} := by
  intro x hx y hy a b ha hb eq
  change u ≤ x 0 ∧ x 0 ≤ v at hx
  change u ≤ y 0 ∧ y 0 ≤ v at hy
  change u ≤ (a • x + b • y) 0 ∧ (a • x + b • y) 0 ≤ v
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · calc
      u = a*u + b*u := by rw [← add_mul,eq,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
  · calc
      _ ≤ a*v + b*v := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = v := by rw [← add_mul,eq,one_mul]

theorem markOrBlock (a : i < j) (b : j < k) (c : k < n)
    (h : d.red i ↔ d.red j) (t : d.red j ↔ d.red k) :
    d.marked i j k ∨ ∃ l, i < l ∧ l < k ∧ l ≠ j ∧ d.block i j k l := by
  by_cases m : d.marked i j k
  · exact .inl m
  right
  by_contra no
  apply m
  refine ⟨h,t,?_⟩
  intro p hp mem
  obtain ⟨l,hl,rfl⟩ := (d.cover _).mp hp
  have w : d.p i 0 ≤ d.p l 0 ∧ d.p l 0 ≤ d.p k 0 := by
    apply convexHull_min _ (horizontal _ _) mem
    intro z hz
    have ij := d.sorted a (b.trans c)
    have jk := d.sorted b c
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    change d.p i 0 ≤ z 0 ∧ z 0 ≤ d.p k 0
    rcases hz with rfl|rfl|rfl <;> constructor <;> linarith
  rcases lt_trichotomy l i with li|li|il
  · exact False.elim ((d.sorted li (a.trans (b.trans c))).not_ge w.1)
  · exact .inl (congrArg d.p li)
  rcases lt_trichotomy l k with lk|lk|kl
  · by_cases e : l = j
    · exact .inr (.inl (congrArg d.p e))
    exact False.elim (no ⟨l,il,lk,e,mem⟩)
  · exact .inr (.inr (congrArg d.p lk))
  · exact False.elim ((d.sorted kl hl).not_ge w.2)

end Drawing
end FourHoles.CornerGeometry
