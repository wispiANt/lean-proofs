module

public import FT.Main
public import FT.Gaussian

@[expose] public section

/-!
# The mixed-rank Frankl–Tokushige conjecture

`FT.frankl_tokushige` proves Conjecture 8.1 of Frankl and Tokushige (2016)
and classifies equality. The hypotheses quantify over independent choices in
the different slots. In particular the same subspace may be chosen repeatedly.
`FT.gaussian_product` gives the product formula for the coefficients.
-/
open Module Finset
open scoped Classical
namespace FT
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r : ℕ} {k : Fin r → ℕ}

local notation "n" => finrank K V

/-- Nontrivial common intersection for every transversal. -/
def CrossIntersecting (F : ∀ i, Finset (Gr K V (k i))) : Prop :=
  ∀ A : ∀ i, Gr K V (k i), (∀ i, A i ∈ F i) →
    1 ≤ finrank K (⨅ i, (A i).val : Submodule K V)

variable (F : ∀ i, Finset (Gr K V (k i)))

omit [Fintype K] in
lemma cross_iff : CrossIntersecting F ↔ Cross F univ := by
  constructor
  · intro h f hf
    choose A hA hEq using fun i => hf i (mem_univ i)
    have hh := h A hA
    rw [top_inf_eq, Finset.inf_univ_eq_iInf, ← funext hEq]
    exact fun he => (Nat.ne_of_gt hh) (Submodule.finrank_eq_zero.mpr he)
  · intro h A ha
    have hh := h (fun i => (A i).val) (fun i _ => ⟨A i, ha i, rfl⟩)
    rw [top_inf_eq, Finset.inf_univ_eq_iInf] at hh
    exact Nat.pos_of_ne_zero fun he => hh (Submodule.finrank_eq_zero.mp he)

/-- The two extremal constructions, with the hyperplane option restricted to
two slots of equal half-rank. -/
def Extremal (F : ∀ i, Finset (Gr K V (k i))) : Prop :=
  (∃ P : Gr K V 1, ∀ i, F i = star (k i) P.val) ∨
  (r = 2 ∧ ∃ D : Submodule K V, finrank K D + 1 = n ∧
    ∀ i, 2 * k i = n ∧ F i = inside (k i) D)

lemma extremal_iff : Extremal F ↔ Full F univ ∨ Exception F univ := by
  simp [Extremal, Full, Exception]

/-- Both equality constructions do have the required intersection property. -/
theorem extremal_cross (h : Extremal F) : CrossIntersecting F := by
  intro A ha
  rcases h with ⟨P,hP⟩|⟨hr,D,hD,hk⟩
  · have hp (i) : P.val ≤ (A i).val := by
      have hi := ha i
      rw [hP i] at hi
      exact (star_iff _ _).mp hi
    exact P.property.ge.trans (Submodule.finrank_mono (le_iInf hp))
  have hle (i) : (A i).val ≤ D := by
    have hi := ha i
    rw [(hk i).2] at hi
    exact (mem_filter.mp hi).2
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp (show (univ : Finset (Fin r)).card = 2 by simp [hr])
  rw [← Finset.inf_univ_eq_iInf, he, Finset.inf_insert, Finset.inf_singleton]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (A i).val (A j).val
  rw [(A i).property,(A j).property] at hh
  have := Submodule.finrank_mono (sup_le (hle i) (hle j))
  have := (hk i).1
  have := (hk j).1
  omega

/-- Frankl–Tokushige, *Invitation to intersection problems for finite sets*,
Conjecture 8.1, with equality. The dimension test is imposed separately at
each rank, equivalently at their maximum. -/
theorem frankl_tokushige (hr : 2 ≤ r)
    (hrank : ∀ i, 1 ≤ k i ∧ k i < n)
    (hdim : ∀ i, r * k i ≤ (r-1) * n)
    (hc : CrossIntersecting F) :
    (∏ i, (F i).card) ≤ ∏ i, gaussian K (n-1) (k i-1) ∧
    ((∏ i, (F i).card) = ∏ i, gaussian K (n-1) (k i-1) ↔ Extremal F) := by
  have hd (i : Fin r) (_hi : i ∈ univ) : n ≤ (univ : Finset (Fin r)).card * (n-k i) := by
    have h := hdim i
    rw [Nat.sub_mul,one_mul] at h
    rw [card_univ, Fintype.card_fin, Nat.mul_sub]
    have hl : n ≤ r*n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨hb,he⟩ := normalized (by simpa using hr : 2 ≤ (univ : Finset (Fin r)).card)
    (fun i _ => hrank i) hd ((cross_iff F).mp hc)
  obtain ⟨P⟩ := gr_nonempty ((hrank ⟨0,by omega⟩).1.trans (hrank ⟨0,by omega⟩).2.le)
  have hpos : (0 : ℝ) < ↑(∏ i, gaussian K (n-1) (k i-1)) := by
    rw [Nat.cast_prod]
    refine prod_pos fun i _ => ?_
    rw [← card_star_gaussian P (hrank i).1 (hrank i).2.le]
    exact star_pos P (hrank i).1 (hrank i).2.le
  have hprod : (∏ i, ratio (F i)) =
      (↑(∏ i, (F i).card) : ℝ) / ↑(∏ i, gaussian K (n-1) (k i-1)) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    rw [ratio_card _ (hrank i).2.le P, card_star_gaussian P (hrank i).1 (hrank i).2.le]
  rw [hprod, div_le_one hpos] at hb
  rw [hprod, div_eq_iff hpos.ne', one_mul, Nat.cast_inj, ← extremal_iff F] at he
  exact ⟨Nat.cast_le.mp hb, he⟩

omit [Fintype K] in
/-- Degenerate extension from the referee report. If a zero rank is allowed,
some family is empty. Taking the corresponding star size to be zero then
gives equality automatically, without the positive-rank classification. -/
theorem zero_rank (hc : CrossIntersecting F) {j : Fin r} (hj : k j = 0) :
    (∏ i, (F i).card) = 0 := by
  by_contra hn
  have h (i) : (F i).Nonempty := by
    by_contra! he
    exact hn (prod_eq_zero (mem_univ i) (by rw [he,card_empty]))
  choose A ha using h
  have hm := Submodule.finrank_mono (iInf_le (fun i => (A i).val) j)
  rw [(A j).property,hj] at hm
  exact Nat.not_succ_le_zero 0 ((hc A ha).trans hm)

end FT
