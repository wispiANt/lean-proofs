module

public import Shen.Structure.Staircase.Deletion
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace BrualdiShen.Staircase
open Finset
open scoped Classical

variable {R C : Type*} [Fintype R] [DecidableEq R]
  {A : R → C → ℤ} {L : C → C → C → Finset R}

/-- The minimum over all signed copies of a dictionary column, or the full
row count if the dictionary is empty. -/
def best (A : R → C → ℤ) (L : C → C → C → Finset R) (S : Finset C) (x : C) : ℕ :=
  Nat.find (show ∃ n, n = Fintype.card R ∨ ∃ y ∈ S, ∃ d, IsSign d ∧
    cost A (deleted L S) x y d = n from ⟨_, .inl rfl⟩)

theorem best_cap (S : Finset C) (x : C) : best A L S x ≤ Fintype.card R := by
  unfold best
  exact Nat.find_min' _ (.inl rfl)

theorem best_le {S : Finset C} (x : C) {y : C} (hy : y ∈ S) {d : ℤ} (hd : IsSign d) :
    best A L S x ≤ cost A (deleted L S) x y d := by
  unfold best
  exact Nat.find_min' _ (.inr ⟨y,hy,d,hd,rfl⟩)

theorem best_attained {S : Finset C} (hS : S.Nonempty) (x : C) :
    ∃ y ∈ S, ∃ d, IsSign d ∧ cost A (deleted L S) x y d ≤ best A L S x := by
  unfold best
  generalize_proofs h
  rcases Nat.find_spec h with e | ⟨y,hy,d,hd,e⟩
  · obtain ⟨y,hy⟩ := hS
    exact ⟨y,hy,1,.inl rfl,by rw [e]; exact card_le_univ _⟩
  exact ⟨y,hy,d,hd,e.le⟩

variable {m n : ℕ} {B : Board m n} {P : Fin n → Fin n → Fin n → Finset (Fin m)}

theorem Rule.copy (h : Rule B P) (hs : ∀ i x, IsSign (B i x))
    {S : Finset (Fin n)} (hS : S.Nonempty) (hD : (deleted P S).card < m) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧
      (SignedStaircase T ∨ Exceptional T) ∧ edits B T ≤ ∑ x, best B P S x := by
  classical
  let D := deleted P S
  have hn : ∃ i, i ∉ D := by
    by_contra! h'
    have hall : D = univ := eq_univ_iff_forall.mpr h'
    change D.card < m at hD
    simp [hall] at hD
  obtain ⟨b,hb⟩ := hn
  let a := hS.choose
  choose y hy d hd hc using fun x => best_attained (A := B) (L := P) hS x
  let row := fun i : Fin m => if i ∈ D then b else i
  have kept (i) : row i ∉ D := by
    by_cases e : i ∈ D <;> simp [row,e,hb]
  let T : Board m n := fun i x => d x * B (row i) (y x)
  have ht (i x) : IsSign (T i x) := mulSign (hd x) (hs _ _)
  have clean (x z w) : ¬ Cross T x z w := by
    intro cross
    have he : Cross (fun i u => (1:ℤ) * B (row i) (y u) * d u) x z w := by
      simpa only [one_mul, mul_comm (d _) _, T] using cross
    have hu := Cross.unflip (A := fun i u => B (row i) (y u))
      (r := fun _ => 1) (c := d) (fun _ => .inl rfl) hd he
    apply h.clean (hy x) (hy z) (hy w)
    intro u v pu pv
    obtain ⟨i,hi⟩ := hu u v pu pv
    exact ⟨⟨row i, kept i⟩,hi⟩
  refine ⟨T,ht,classify ht b a clean,?_⟩
  unfold edits
  rw [card_filter, Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  refine (card_le_card ?_).trans (hc x)
  intro i hi
  by_cases e : i ∈ D
  · exact mem_union_left _ e
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
    simpa [T,row,e] using (mem_filter.mp hi).2⟩)

theorem Rule.sample_best {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (h : Rule A L) (hs : ∀ i x, IsSign (A i x)) (p : I → C) (a : I) :
    ∑ x, best A L ((univ.erase x).image p) (p x) ≤
      Fintype.card I * (∑ x, ∑ y, ∑ z, (L (p x) (p y) (p z)).card)
      + 4 * Fintype.card R := by
  apply h.sample_bound hs p a _ (fun x => best_cap _ _)
  intro x y hne d hd
  exact best_le _ (mem_image_of_mem p (mem_erase.mpr ⟨hne.symm,mem_univ y⟩)) hd

theorem Rule.cheap_copy (h : Rule B P) (hs : ∀ i x, IsSign (B i x))
    {S : Finset (Fin n)} (hS : S.Nonempty) (cheap : ∑ x, best B P S x < m * n) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧
      (SignedStaircase T ∨ Exceptional T) ∧ edits B T ≤ ∑ x, best B P S x := by
  apply h.copy hs hS
  by_contra! hbad
  apply cheap.not_ge
  calc
    _ = ∑ _x : Fin n, m := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      obtain ⟨y,_,d,_,hc⟩ := best_attained (A := B) (L := P) hS x
      exact hbad.trans ((card_le_card subset_union_left).trans hc)

end BrualdiShen.Staircase
