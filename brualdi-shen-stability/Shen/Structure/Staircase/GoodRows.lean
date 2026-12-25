module

public import Shen.Structure.Staircase.Pattern
import Mathlib.Tactic.Linarith

@[expose] public section
namespace BrualdiShen.Staircase
open Finset
open scoped Classical

variable {m n : ℕ} {A B : Board m n}

/-- Disagreements in a single row. -/
def errors (A B : Board m n) (i : Fin m) := univ.filter fun x => A i x ≠ B i x

theorem sum_errors (A B : Board m n) : ∑ i, (errors A B i).card = edits A B := by
  simp only [edits,errors,card_filter,Fintype.sum_prod_type]

namespace Pattern

variable (P : Pattern B)

def good (A : Board m n) (k : ℕ) (a : Row) :=
  (P.rows a).filter fun i => 6 * (errors A B i).card ≤ k

/-- Charge the discarded rows directly, without division by a class size. -/
theorem good_bound (A : Board m n) (k : ℕ) (a : Row) :
    (P.rows a).card * k ≤ (P.good A k a).card * k + 6 * edits A B := by
  calc
    _ = ∑ _i ∈ P.rows a, k := by simp
    _ ≤ ∑ i ∈ P.rows a, ((if 6 * (errors A B i).card ≤ k then k else 0)
        + 6 * (errors A B i).card) := by
      apply sum_le_sum
      intro i _
      split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum, ← sum_errors]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))) _

private theorem bit_choice {a b : ℤ} (ha : IsSign a) (hb : IsSign b) :
    ∃ e, a * bit e = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩
  · exact ⟨true,rfl⟩
  exact ⟨false,rfl⟩

theorem word_column {i j l : Fin m} (hi : P.row i = none) (hj : P.row j = some false)
    (hl : P.row l = some true) {u v : ℤ} (hu : IsSign u) (hv : IsSign v) :
    ∃ b, ∀ x ∈ P.cols b, B i x * B j x = u ∧ B i x * B l x = v := by
  obtain ⟨p,hp⟩ := bit_choice (mulSign (P.rs i) (P.rs j)) hu
  obtain ⟨q,hq⟩ := bit_choice (mulSign (P.rs i) (P.rs l)) hv
  refine ⟨(p,q),?_⟩
  intro x hx
  have hc := (mem_filter.mp hx).2
  simp only [P.repr,hi,hj,hl,hc,word,mul_one]
  have eq (z t : ℤ) : P.r i * P.c x * (z * t * P.c x) = P.r i * z * t := by
    calc
      _ = (P.c x * P.c x) * (P.r i * z * t) := by ac_rfl
      _ = _ := by rw [sqSign (P.cs x),one_mul]
  exact ⟨(eq _ _).trans hp,(eq _ _).trans hq⟩

theorem good_robust {k : ℕ} (hk : ∀ b, k ≤ (P.cols b).card) {γ : ℝ}
    (hg : 2 * γ * n ≤ k) {i j l : Fin m}
    (hi : i ∈ P.good A k none) (hj : j ∈ P.good A k (some false))
    (hl : l ∈ P.good A k (some true)) :
    robust (transpose A) γ i j l := by
  intro u v hu hv
  simp only [good,rows,mem_filter,mem_univ,true_and] at hi hj hl
  obtain ⟨b,hb⟩ := P.word_column hi.1 hj.1 hl.1 hu hv
  let F := fiber (transpose A) i j l u v
  have hsub : P.cols b ⊆ F ∪ (errors A B i ∪ (errors A B j ∪ errors A B l)) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hb x hx
    simp only [mem_union,errors,mem_filter,mem_univ,true_and,F,fiber]
    by_cases a : A i x = B i x
    · by_cases c : A j x = B j x
      · by_cases d : A l x = B l x
        · exact .inl (by unfold transpose; rw [a,c,d]; exact ⟨h₁,h₂⟩)
        exact .inr (.inr (.inr d))
      exact .inr (.inr (.inl c))
    exact .inr (.inl a)
  have hcard := (hk b).trans ((card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)))
  have hhalf : k ≤ 2 * F.card := by omega
  rw [Fintype.card_fin]
  change γ * n ≤ (F.card : ℝ)
  have hhalf' : (k : ℝ) ≤ 2 * F.card := by exact_mod_cast hhalf
  linarith

theorem many_triples (A : Board m n) {k : ℕ} (hk : ∀ b, k ≤ (P.cols b).card) {γ : ℝ}
    (hg : 2 * γ * n ≤ k) :
    (P.good A k none).card * ((P.good A k (some false)).card *
      (P.good A k (some true)).card) ≤ (robustTriples (transpose A) γ).card := by
  rw [← card_product,← card_product]
  apply card_le_card
  intro t ht
  simp only [mem_product] at ht
  exact mem_filter.mpr ⟨mem_univ _, P.good_robust hk hg ht.1 ht.2.1 ht.2.2⟩

end Pattern
end BrualdiShen.Staircase
