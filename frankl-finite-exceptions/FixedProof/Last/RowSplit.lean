module

public import Joined.Last.Pair
public import FixedProof.Last.CrossAvg
public import FixedProof.Last.LevelsC
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

/-! Lemma 30, step (5): rows with common bases and private orders. The mean of `(Σ T_i)²` bounds the distance of `T` from the
affine functions of the bases. -/
open Finset
open scoped BigOperators Pointwise
set_option linter.unusedTactic false

namespace Last
variable {n m r : ℕ}

/-! ## Independent private orders -/

theorem expect_pi_mul {G : Type*} [Fintype G] [Nonempty G] {i j : Fin r} (hij : i ≠ j) (f g : G → ℝ) :
    𝔼 ω : Fin r → G, f (ω i) * g (ω j) = (𝔼 x, f x) * 𝔼 x, g x := by
  classical
  let u : Fin r → G → ℝ := fun k x => if k = i then f x else if k = j then g x else 1
  have h1 : ∀ ω : Fin r → G, f (ω i) * g (ω j) = ∏ k, u k (ω k) := fun ω => by
    rw [Fintype.prod_eq_mul i j hij fun k hk => by simp only [u]; rw [ite_eq_right hk.1, ite_eq_right hk.2]]
    simp [u, hij.symm]
  have h2 := prod_univ_sum (fun _ : Fin r => (univ : Finset G)) u
  rw [Fintype.piFinset_univ] at h2
  have h3 : ∏ k, 𝔼 x, u k x = 𝔼 ω : Fin r → G, ∏ k, u k (ω k) := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [prod_div_distrib, h2, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [expect_congr rfl fun ω _ => h1 ω, ← h3]
  have ne : (univ : Finset G).Nonempty := univ_nonempty
  rw [Fintype.prod_eq_mul i j hij fun k hk => by
    have : ∀ x, u k x = 1 := fun x => by simp only [u]; rw [ite_eq_right hk.1, ite_eq_right hk.2]
    simp only [this]; exact expect_const ne _]
  simp [u, hij.symm]

theorem expect_pi_one {G : Type*} [Fintype G] [Nonempty G] (hr : 2 ≤ r) (i : Fin r) (f : G → ℝ) :
    𝔼 ω : Fin r → G, f (ω i) = 𝔼 x, f x := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨j, hj⟩ := exists_ne i
  have := expect_pi_mul hj.symm f fun _ => 1
  simpa [expect_const (univ_nonempty : (univ : Finset G).Nonempty)] using this

/-! ## Pairs of disjoint bases -/

/-- the bases of two rows: the second pair is uniform and disjoint from the first -/
theorem avg_bases {I J : Finset (Fin n)} (hI : I = inside n m) (hJ : J = (inside n m)ᶜ) {A A' B B' : Finset (Fin n)}
    (hA : A ⊆ I) (hA' : A' ⊆ I \ A) (hB : B ⊆ J) (hB' : B' ⊆ J \ B) (φ : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ) :
    avg n m (fun σ => φ (σ • A) (σ • B) (σ • A') (σ • B')) =
      avg n m fun σ => 𝔼 X' ∈ powersetCard A'.card (I \ σ • A), 𝔼 Y' ∈ powersetCard B'.card (J \ σ • B), φ (σ • A) (σ • B) X' Y' := by
  classical
  have sI : ∀ {σ}, σ ∈ sides n m → σ • I = I := fun h => smul_side (Or.inl hI) h
  have sJ : ∀ {σ}, σ ∈ sides n m → σ • J = J := fun h => smul_side (Or.inr hJ) h
  have pw : ∀ {σ : Equiv.Perm (Fin n)} (S : Finset (Fin n)) (k : ℕ) (f : Finset (Fin n) → ℝ),
      𝔼 X ∈ powersetCard k (σ • S), f X = 𝔼 X ∈ powersetCard k S, f (σ • X) := fun {σ} S k f => by
    symm
    refine expect_nbij' (fun X => σ • X) (fun X => σ⁻¹ • X) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro X hX; rw [mem_powersetCard] at hX ⊢
      exact ⟨smul_finset_subset_smul_finset hX.1, by rw [card_smul']; exact hX.2⟩
    · intro X hX; rw [mem_powersetCard] at hX ⊢
      refine ⟨?_, by rw [card_smul']; exact hX.2⟩
      rw [← inv_smul_smul σ S]; exact smul_finset_subset_smul_finset hX.1
    · intro X _; exact inv_smul_smul _ _
    · intro X _; exact smul_inv_smul _ _
  have sd : ∀ (σ : Equiv.Perm (Fin n)) (S T : Finset (Fin n)), σ • (S \ T) = σ • S \ σ • T := fun σ S T => image_sdiff _ _ σ.injective
  have e1 : ∀ σ ∈ sides n m, (𝔼 X' ∈ powersetCard A'.card (I \ σ • A), 𝔼 Y' ∈ powersetCard B'.card (J \ σ • B), φ (σ • A) (σ • B) X' Y') =
      𝔼 X' ∈ powersetCard A'.card (I \ A), 𝔼 Y' ∈ powersetCard B'.card (J \ B), φ (σ • A) (σ • B) (σ • X') (σ • Y') := fun σ hσ => by
    have h1 : I \ σ • A = σ • (I \ A) := by rw [sd, sI hσ]
    have h2 : J \ σ • B = σ • (J \ B) := by rw [sd, sJ hσ]
    rw [h1, h2, pw]
    exact expect_congr rfl fun X' _ => by rw [pw]
  rw [avg_congr e1, avg_comm]
  have ne1 : (powersetCard A'.card (I \ A)).Nonempty := ⟨A', mem_powersetCard.mpr ⟨hA', rfl⟩⟩
  have ne2 : (powersetCard B'.card (J \ B)).Nonempty := ⟨B', mem_powersetCard.mpr ⟨hB', rfl⟩⟩
  rw [← expect_const ne1 (avg n m _)]
  refine expect_congr rfl fun X' hX' => ?_
  rw [avg_comm, ← expect_const ne2 (avg n m _)]
  refine expect_congr rfl fun Y' hY' => ?_
  obtain ⟨x1, x2⟩ := mem_powersetCard.mp hX'
  obtain ⟨y1, y2⟩ := mem_powersetCard.mp hY'
  subst hI hJ
  -- a permutation that keeps the first pair and moves the second
  have inn : ∀ {S : Finset (Fin n)}, S ⊆ inside n m → S ∩ inside n m = S ∧ S \ inside n m = ∅ := fun h =>
    ⟨inter_eq_left.mpr h, sdiff_eq_empty_iff_subset.mpr h⟩
  have oun : ∀ {S : Finset (Fin n)}, S ⊆ (inside n m)ᶜ → S ∩ inside n m = ∅ ∧ S \ inside n m = S := fun {S} h => by
    have : Disjoint S (inside n m) := disjoint_left.mpr fun x h1 h2 => mem_compl.mp (h h1) h2
    exact ⟨disjoint_iff_inter_eq_empty.mp this, sdiff_eq_self_of_disjoint this⟩
  have dj : ∀ {S T : Finset (Fin n)}, S ⊆ inside n m → T ⊆ (inside n m)ᶜ → Disjoint S T := fun h1 h2 =>
    disjoint_left.mpr fun x a b => mem_compl.mp (h2 b) (h1 a)
  have djA : ∀ {S T U : Finset (Fin n)}, S ⊆ T \ U → Disjoint U S := fun h => disjoint_right.mpr fun x a => (mem_sdiff.mp (h a)).2
  have hA1 := hA'.trans sdiff_subset; have hB1 := hB'.trans sdiff_subset
  have hX1 := x1.trans sdiff_subset; have hY1 := y1.trans sdiff_subset
  obtain ⟨π, hπ, h⟩ := exists_perm_sets (m := m) ![A, B, X', Y'] ![A, B, A', B'] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact dj hA hB
      · exact djA x1
      · exact dj hA hY1
      · exact (dj hA hB).symm
      · exact (dj hX1 hB).symm
      · exact djA y1
      · exact (djA x1).symm
      · exact dj hX1 hB
      · exact dj hX1 hY1
      · exact (dj hA hY1).symm
      · exact (djA y1).symm
      · exact (dj hX1 hY1).symm) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact dj hA hB
      · exact djA hA'
      · exact dj hA hB1
      · exact (dj hA hB).symm
      · exact (dj hA1 hB).symm
      · exact djA hB'
      · exact (djA hA').symm
      · exact dj hA1 hB
      · exact dj hA1 hB1
      · exact (dj hA hB1).symm
      · exact (djA hB').symm
      · exact (dj hA1 hB1).symm) (by
      intro i; fin_cases i
      · rfl
      · rfl
      · change (X' ∩ _).card = (A' ∩ _).card; rw [(inn hX1).1, (inn hA1).1, x2]
      · change (Y' ∩ _).card = (B' ∩ _).card; rw [(oun hY1).1, (oun hB1).1]) (by
      intro i; fin_cases i
      · rfl
      · rfl
      · change (X' \ _).card = (A' \ _).card; rw [(inn hX1).2, (inn hA1).2]
      · change (Y' \ _).card = (B' \ _).card; rw [(oun hY1).2, (oun hB1).2, y2])
  have p0 : π • A = A := h 0
  have p1 : π • B = B := h 1
  have p2 : π • X' = A' := h 2
  have p3 : π • Y' = B' := h 3
  rw [← avg_mul_right hπ fun σ => φ (σ • A) (σ • B) (σ • X') (σ • Y')]
  exact avg_congr fun σ _ => by simp only [mul_smul, p0, p1, p2, p3]

/-- a uniform pair of bases -/
theorem avg_pair {I J : Finset (Fin n)} (hI : I = inside n m) (hJ : J = (inside n m)ᶜ) {A B : Finset (Fin n)}
    (hA : A ⊆ I) (hB : B ⊆ J) (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    avg n m (fun σ => φ (σ • A) (σ • B)) = 𝔼 X ∈ powersetCard A.card I, 𝔼 Y ∈ powersetCard B.card J, φ X Y := by
  have h := avg_bases hI hJ (A := ∅) (B := ∅) (A' := A) (B' := B) (empty_subset _) (by simpa using hA) (empty_subset _) (by simpa using hB)
    fun _ _ X Y => φ X Y
  rw [h]
  have : ∀ σ : Equiv.Perm (Fin n), σ • (∅ : Finset (Fin n)) = ∅ := fun σ => smul_finset_empty _
  simp only [this, sdiff_empty]
  exact avg_const _

end Last
