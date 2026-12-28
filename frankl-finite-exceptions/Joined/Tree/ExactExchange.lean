module

public import Joined.Tree.ExchangeRate
public import Joined.Tree.FinsetRelabel

@[expose] public section

open Finset LastTools Window
open scoped BigOperators

namespace WindowTree

private theorem cross_pair_sum {m : ℕ} (X : Row m) (F : Fin m → Fin m → ℝ)
    (hSym : ∀ x y, F x y = F y x)
    (hZero : ∀ x y, (x ∈ X ↔ y ∈ X) → F x y = 0) :
    (∑ x : Fin m, ∑ y ∈ Ioi x, F x y) = ∑ x ∈ X, ∑ y ∈ univ \ X, F x y := by
  let S := (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2 ∧ (p.1 ∈ X ↔ p.2 ∉ X))
  have hF : (∑ x : Fin m, ∑ y ∈ Ioi x, F x y) = ∑ p ∈ S, F p.1 p.2 := by
    dsimp only [S]
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    have he : Ioi x = univ.filter (fun y => x < y) := by ext y; simp
    rw [he, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hlt : x < y
    · rw [ite_eq_left hlt]
      by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
      · rw [hZero x y (iff_of_true hx hy)]; simp [hx,hy]
      · simp [hlt,hx,hy]
      · simp [hlt,hx,hy]
      · rw [hZero x y (iff_of_false hx hy)]; simp [hx,hy]
    · simp [hlt]
  rw [hF, ← sum_product X (univ \ X) (fun xy => F xy.1 xy.2)]
  symm
  refine sum_bij (fun p _ => (min p.1 p.2,max p.1 p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hx,hy'⟩ := mem_product.mp hp
    have hy := (mem_sdiff.mp hy').2
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases lt_or_gt_of_ne (show p.1 ≠ p.2 from fun h => hy (h ▸ hx)) with h | h
    · simp [min_eq_left h.le,max_eq_right h.le,h,hx,hy]
    · simp [min_eq_right h.le,max_eq_left h.le,h,hx,hy]
  · intro p hp q hq he
    obtain ⟨hpx,hpy'⟩ := mem_product.mp hp
    obtain ⟨hqx,hqy'⟩ := mem_product.mp hq
    have hpy := (mem_sdiff.mp hpy').2
    have hqy := (mem_sdiff.mp hqy').2
    have hp' (t : Fin m) (ht : t = min p.1 p.2 ∨ t = max p.1 p.2) :
        t = p.1 ∨ t = p.2 := by
      rcases le_total p.1 p.2 with h | h <;> simpa [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, or_comm] using ht
    have hmin : min p.1 p.2 = min q.1 q.2 := congrArg Prod.fst he
    have hmax : max p.1 p.2 = max q.1 q.2 := congrArg Prod.snd he
    have hq₁ : q.1 = min p.1 p.2 ∨ q.1 = max p.1 p.2 := by
      rw [hmin,hmax]
      rcases le_total q.1 q.2 with h | h
      · simp [min_eq_left h]
      · simp [max_eq_left h]
    have hq₂ : q.2 = min p.1 p.2 ∨ q.2 = max p.1 p.2 := by
      rw [hmin,hmax]
      rcases le_total q.1 q.2 with h | h
      · simp [max_eq_right h]
      · simp [min_eq_right h]
    exact Prod.ext ((hp' _ hq₁).resolve_right fun h => hpy (h ▸ hqx)).symm
      ((hp' _ hq₂).resolve_left fun h => hqy (h ▸ hpx)).symm
  · intro p hp
    have h := (mem_filter.mp hp).2
    by_cases hx : p.1 ∈ X
    · refine ⟨p,mem_product.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _,h.2.mp hx⟩⟩,?_⟩
      simp [min_eq_left h.1.le,max_eq_right h.1.le]
    · have hy : p.2 ∈ X := not_not.mp (fun hy => hx (h.2.mpr hy))
      refine ⟨(p.2,p.1),mem_product.mpr ⟨hy,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩,?_⟩
      simp [min_eq_right h.1.le,max_eq_left h.1.le]
  · intro p _
    rcases le_total p.1 p.2 with h | h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h,hSym p.1 p.2]

/-- Counting each undirected transposition once gives exactly the
mean over uniformly chosen selected and unselected labels of a
uniform row. This identifies the actual exchange law in §26.3(ii). -/
theorem exchange_straddling_law {m k : ℕ} (f : Row m → ℝ) :
    (∑ x : Fin m, ∑ y ∈ Ioi x, smean univ k (fun X =>
      |f X - f (X.map (Equiv.swap x y).toEmbedding)|)) / ((k : ℝ)*((m : ℝ)-k)) =
      𝔼 X ∈ slice m k, 𝔼 x ∈ X, 𝔼 y ∈ univ \ X,
        |f X - f (insert y (X.erase x))| := by
  let G (X : Row m) (x y : Fin m) := |f X - f (X.map (Equiv.swap x y).toEmbedding)|
  change (∑ x : Fin m, ∑ y ∈ Ioi x, smean univ k (fun X => G X x y)) / _ = _
  simp_rw [← smean_sum]
  change (𝔼 X ∈ slice m k, ∑ x : Fin m, ∑ y ∈ Ioi x, G X x y) / _ = _
  rw [expect_eq_sum_div_card, div_right_comm, sum_div, ← expect_eq_sum_div_card]
  apply expect_congr rfl
  intro X hX
  obtain ⟨_,hcard⟩ := mem_powersetCard.mp hX
  rw [cross_pair_sum X (G X) (fun x y => by simp [G, Equiv.swap_comm x y])
    (fun x y h => by simp [G, swapFinset_fixed h])]
  simp_rw [expect_eq_sum_div_card]
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard]
  have hk : k ≤ m := by rw [← hcard]; exact card_finset_fin_le X
  rw [Nat.cast_sub hk, mul_comm (k : ℝ), div_mul_eq_div_div, sum_div]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  congr 1
  refine sum_congr rfl fun y hy => ?_
  dsimp only [G]
  rw [swapFinset_straddle hx (mem_sdiff.mp hy).2]

end WindowTree
