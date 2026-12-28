module

public import Joined.Tree.PositionCoupling

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- Coupling the two parts by independent uniform orders charges each
part only for changed positions in that part. -/
theorem permuted_product_positions_coupling {m N k l : ℕ}
    (A A' : Row m) (B B' : Row N)
    (hA : A ∈ slice m k) (hA' : A' ∈ slice m k)
    (hB : B ∈ slice N l) (hB' : B' ∈ slice N l)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hk : 0 < k) (hl : 0 < l)
    (hkm : k ≤ m) (hlN : l ≤ N)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η) (hd : ρ*m ≤ (m : ℝ)-k)
    (he : η*N ≤ (N : ℝ)-l)
    (f : Row m → Row N → ℝ)
    (hbound : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, |f X Y| ≤ 1)
    (hshift₁ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ a ∈ X, ∀ b ∉ X, a < b →
      f X Y ≤ f (rightShift X a b) Y)
    (hshift₂ : ∀ X ∈ slice m k, ∀ Y ∈ slice N l, ∀ a ∈ Y, ∀ b ∉ Y, a < b →
      f X Y ≤ f X (rightShift Y a b)) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      |f (π.1 • A) (π.2 • B) - f (π.1 • A') (π.2 • B')|) ≤
        ((A \ A').card : ℝ)*((2*Real.sqrt 2)/(ρ*Real.sqrt k)) +
        ((B \ B').card : ℝ)*((2*Real.sqrt 2)/(η*Real.sqrt l)) := by
  let C := ((A \ A').card : ℝ)*((2*Real.sqrt 2)/(ρ*Real.sqrt k))
  let D := ((B \ B').card : ℝ)*((2*Real.sqrt 2)/(η*Real.sqrt l))
  let F (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N)) :=
    |f (π • A) (τ • B) - f (π • A') (τ • B')|
  let G (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N)) :=
    |f (π • A) (τ • B) - f (π • A') (τ • B)|
  let H (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N)) :=
    |f (π • A') (τ • B) - f (π • A') (τ • B')|
  have hs (n j : ℕ) (X : Row n) (hX : X ∈ slice n j) (π : Equiv.Perm (Fin n)) :
      π • X ∈ slice n j :=
    mem_powersetCard.mpr ⟨subset_univ _, (card_smul_finset π X).trans (mem_powersetCard.mp hX).2⟩
  have hG (τ : Equiv.Perm (Fin N)) : (𝔼 π, G π τ) ≤ C :=
    permuted_positions_coupling hA hA' hm hk hkm ρ hρ hd (fun X => f X (τ • B))
      (fun X hX => hbound X hX _ (hs N l B hB τ))
      (fun X hX => hshift₁ X hX _ (hs N l B hB τ))
  have hH (π : Equiv.Perm (Fin m)) : (𝔼 τ, H π τ) ≤ D :=
    permuted_positions_coupling hB hB' hN hl hlN η hη he (f (π • A'))
      (hbound _ (hs m k A' hA' π)) (hshift₂ _ (hs m k A' hA' π))
  have hFH (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N)) : F π τ ≤ G π τ+H π τ := by
    dsimp [F,G,H]
    convert abs_add_le (f (π • A) (τ • B)-f (π • A') (τ • B))
      (f (π • A') (τ • B)-f (π • A') (τ • B')) using 2
    ring
  change (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), F π.1 π.2) ≤ C+D
  rw [← univ_product_univ,expect_product]
  calc
    _ ≤ (𝔼 i, 𝔼 j, (G i j+H i j)) :=
      expect_le_expect (fun i _ => expect_le_expect fun j _ => hFH i j)
    _ = (𝔼 i, 𝔼 j, G i j) + (𝔼 i, 𝔼 j, H i j) := by simp only [expect_add_distrib]
    _ ≤ C+D := by
      apply add_le_add
      · rw [expect_comm _ _]
        exact (expect_le_expect fun τ _ => hG τ).trans_eq (Fintype.expect_const C)
      · exact (expect_le_expect fun π _ => hH π).trans_eq (Fintype.expect_const D)

/-- A finite union bound compares all tests read within a fixed window.
The position experiments may share the same underlying random order. -/
theorem rank_test_coupling_union {Ω ι : Type*} [DecidableEq ι]
    (S : Finset Ω) (T : Finset ι) (w : Ω → ℝ)
    (P Q : ι → Ω → Prop) [∀ i, DecidablePred (P i)] [∀ i, DecidablePred (Q i)]
    (ε : ι → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ i ∈ T, (∑ x ∈ S, w x *
      |(if P i x then (1 : ℝ) else 0)-(if Q i x then 1 else 0)|) ≤ ε i) :
    (∑ x ∈ S, w x*(if ∃ i ∈ T, ¬ (P i x ↔ Q i x) then (1 : ℝ) else 0)) ≤
      ∑ i ∈ T, ε i := by
  classical
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_comm]
  refine sum_le_sum (fun x hx => ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw x hx)
  by_cases hbad : ∃ i ∈ T, ¬ (P i x ↔ Q i x)
  · rw [ite_eq_left hbad]
    obtain ⟨i,hi,hne⟩ := hbad
    refine le_trans ?_ (single_le_sum (fun j _ => abs_nonneg _) hi)
    by_cases hp : P i x <;> by_cases hq : Q i x <;> simp_all
  · rw [ite_eq_right hbad]
    exact sum_nonneg fun i _ => abs_nonneg _

end WindowTree
