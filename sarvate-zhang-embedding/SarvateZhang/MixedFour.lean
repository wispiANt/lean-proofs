module

public import SarvateZhang.CopyDistribution
public import SarvateZhang.DoubleEdgeAssembly
public import SarvateZhang.ShapeBudget
public import SarvateZhang.Transfer

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- Reserve the doubled-edge core and two copies of the development of
(0, 1, 3) out of four old layers. The unspent classes fill the new incidences. -/
theorem localDoubleFour_zero_base {n s j : ℕ} [NeZero n] [NeZero s]
    (hs : s % 6 = 0) (hs30 : 30 ≤ s) (hn : n = s + 5 + 6 * j)
    (hbound : n ≤ 2 * (s + 5) + s) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 4 (doubleEdgeQuota 0 1) B := by
  let S := Finset.Icc 1 ((n - 1) / 2)
  let G := genericDiffs j
  let J : Finset ℕ := {1, 2, 3}
  let K : Finset ℕ := {1, 2}
  have hgeneric : 4 * j + 5 ≤ (n - 1) / 2 := by omega
  have hG : G ⊆ S := genericDiffs_subset hgeneric
  have hJ : J ⊆ S := by
    intro d hd
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_Icc]
    omega
  have hK : K ⊆ S := by
    intro d hd
    apply hJ
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hd
    simp [J, hd.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))]
  have hdisj (d : ℕ) (hd : d ∈ G) : d ∉ J := by
    have hm := mem_genericDiffs.mp hd
    simp only [J, Finset.mem_insert, Finset.mem_singleton]
    omega
  let f (d : ℕ) := (if d ∈ G then 4 else 0) + (if d ∈ J then 2 else 0)
  let core (d : ℕ) := if d ∈ K then 2 else 0
  let g (d : ℕ) := 4 - (f d + core d)
  have hspent (d : ℕ) : f d + core d ≤ 4 := by
    by_cases hd : d ∈ G
    · have hj := hdisj d hd
      have hk : d ∉ K := by
        intro h
        apply hj
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> simp [J]
      simp [f, core, hd, hj, hk]
    · simp [f, core, hd]
      split_ifs <;> decide
  have hconst (L : Finset ℕ) (hL : L ⊆ S) (a : ℕ) :
      (∑ d ∈ S, if d ∈ L then a else 0) = L.card * a := by
    calc
      _ = ∑ d ∈ S, (if d ∈ L then 1 else 0) * a := by
        apply Finset.sum_congr rfl
        intro d _
        split_ifs <;> simp
      _ = ∑ _d ∈ L, a := (sum_indicator_classes L S hL (fun _ => a)).symm
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hg : (∑ d ∈ S, g d) = 2 * s - 2 := by
    have heq : (∑ d ∈ S, (g d + f d + core d)) = S.card * 4 := by
      calc
        _ = ∑ _d ∈ S, 4 := Finset.sum_congr rfl fun d _ => by have := hspent d; dsimp [g]; omega
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    simp only [f, core, Finset.sum_add_distrib] at heq
    rw [hconst G hG, hconst J hJ, hconst K hK] at heq
    have hcardJ : J.card = 3 := by decide
    have hcardK : K.card = 2 := by decide
    rw [hcardJ, hcardK, show G.card = 3*j from card_genericDiffs j, show S.card = (n-1)/2 by simp [S, Nat.card_Icc]] at heq
    omega
  let need (y : Fin s) := if y = 0 ∨ y = 1 then 1 else 2
  have h01 : (0 : Fin s) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simpa [Nat.mod_eq_of_lt (by omega : 1 < s)] using hv
  have hneed : (∑ y : Fin s, need y) = 2 * s - 2 := by
    let E : Finset (Fin s) := {0, 1}
    have he : E.card = 2 := by simp [E, h01]
    have hf (y : Fin s) : need y + (if y ∈ E then 1 else 0) = 2 := by
      by_cases h : y = 0 ∨ y = 1 <;> simp [need, E, h]
    have hb : ∑ y : Fin s, (if y ∈ E then 1 else 0 : ℕ) = 2 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, he]
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => hf y)
    rw [Finset.sum_add_distrib, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
    omega
  obtain ⟨c, hcmem, hcfib⟩ := exists_copyDistribution ((n-1)/2) g need (by rw [hneed]; exact hg)
  let w : (Σ y, Fin (need y)) → Fin s := Sigma.fst
  let T := 4 • genericBlocks n j + 2 • dev013 n
  have hT : IsTripleSystem T := ((isTripleSystem_genericBlocks (by omega)).nsmul 4).add
    ((isTripleSystem_dev013 (by omega)).nsmul 2)
  obtain ⟨B, hB, _, _⟩ := assembleAnchoredDoubleEdge (k := 4) (by omega) (by omega) (by omega)
    hT f (by
      intro x y hxy
      rw [show T = 4 • genericBlocks n j + 2 • dev013 n from rfl, pairMultiplicity_add,
        pairMultiplicity_nsmul, pairMultiplicity_nsmul, genericBlocks_classes hgeneric hxy,
        dev013_classes (by omega) hxy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      simp only [f, G, J]
      by_cases h₁ : d ∈ genericDiffs j <;>
        by_cases h₂ : d ∈ ({1, 2, 3} : Finset ℕ) <;>
        simp only [h₁, h₂, ite_true, ite_false, one_mul, zero_mul] <;> ring)
    w c hcmem (by
      intro d hd
      rw [hcfib d hd]
      have hh := hspent d
      have he : core d = (if d = 1 ∨ d = 2 then 2 else 0) := by simp [core, K]
      rw [← he]
      dsimp [g]
      omega) (by
      intro y
      change 2 * (Finset.univ.filter fun i : Σ z, Fin (need z) => i.1 = y).card + _ = 4
      rw [card_sigma_fst_fiber]
      by_cases h : y = 0 ∨ y = 1 <;> simp [need, h])
  exact ⟨B, hB⟩

theorem localDoubleFour_zero {n s : ℕ} [NeZero s] (hs : s % 6 = 0) (hs30 : 30 ≤ s)
    (hn : n % 6 = 5) (hsize : s + 5 ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 4 (doubleEdgeQuota 0 1) B := by
  refine transfer_of_bases_six (n₀ := s + 5) (by omega) ?_ n hsize (by omega)
  intro j hj
  let : NeZero (s + 5 + 6 * j) := ⟨by omega⟩
  exact localDoubleFour_zero_base hs hs30 rfl hj

#print axioms localDoubleFour_zero

end SarvateZhang
