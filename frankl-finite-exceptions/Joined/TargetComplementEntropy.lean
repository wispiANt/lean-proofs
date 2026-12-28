module

public import Joined.EntropySlices
public import Joined.PoolEventBound

@[expose] public section

open Finset Window WindowCompare

namespace WindowRanks

private theorem product_avoiding_slice {m n b c : ℕ} (X : RowPair m n) :
    (productSlice m n b c).filter (PartDisjoint X) =
      X.1ᶜ.powersetCard b ×ˢ X.2ᶜ.powersetCard c := by
  classical
  ext Y
  constructor
  · intro h
    obtain ⟨hY, hd⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hY
    exact mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨fun y hy => mem_compl.mpr (fun hx => disjoint_left.mp hd.1 hx hy), (mem_powersetCard.mp h₁).2⟩,
      mem_powersetCard.mpr
      ⟨fun y hy => mem_compl.mpr (fun hx => disjoint_left.mp hd.2 hx hy), (mem_powersetCard.mp h₂).2⟩⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hs₁,hc₁⟩ := mem_powersetCard.mp h₁
    obtain ⟨hs₂,hc₂⟩ := mem_powersetCard.mp h₂
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,hc₁⟩,mem_powersetCard.mpr ⟨subset_univ _,hc₂⟩⟩,
      ⟨disjoint_left.mpr (fun y hy hy' => (mem_compl.mp (hs₁ hy')) hy),
        disjoint_left.mpr (fun y hy hy' => (mem_compl.mp (hs₂ hy')) hy)⟩⟩

private theorem product_avoiding_card {m n k l b c : ℕ} {X : RowPair m n}
    (hX : X ∈ productSlice m n k l) :
    ((productSlice m n b c).filter (PartDisjoint X)).card =
      (m-k).choose b * (n-l).choose c := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hX
  rw [product_avoiding_slice, card_product, card_powersetCard, card_powersetCard,
    card_compl, card_compl, Fintype.card_fin, Fintype.card_fin,
    (mem_powersetCard.mp h₁).2, (mem_powersetCard.mp h₂).2]

/-- Averaging the missing density in the actual complements is the event
probability of the contracted law for sampling an avoiding row. -/
theorem target_complement_event_eq {m n k l b c : ℕ}
    (p : RowPair m n → ℝ) (D : Finset (RowPair m n)) :
    (∑ X ∈ productSlice m n k l, p X *
      density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D)) =
    ∑ Y ∈ (productSlice m n b c).filter (· ∉ D), complementLawPair (k := k) (l := l) (b := b) (c := c) p Y := by
  classical
  unfold complementLawPair density
  rw [sum_comm]
  apply sum_congr rfl
  intro X hX
  rw [← sum_filter, filter_comm, sum_const, nsmul_eq_mul]
  have hcard := product_avoiding_card (b := b) (c := c) hX
  rw [hcard, Nat.cast_mul]
  ring

private theorem complement_is_law {m n k l b c : ℕ}
    (hk : k+b ≤ m) (hl : l+c ≤ n) (p : RowPair m n → ℝ)
    (hp : IsFiniteLaw (productSlice m n k l) p) :
    IsFiniteLaw (productSlice m n b c) (complementLawPair (k := k) (l := l) (b := b) (c := c) p) := by
  classical
  let R := (((m-k).choose b : ℝ) * (n-l).choose c)
  have hR : 0 < R := by
    exact mul_pos (by exact_mod_cast Nat.choose_pos (show b ≤ m-k by omega))
      (by exact_mod_cast Nat.choose_pos (show c ≤ n-l by omega))
  refine ⟨fun Y _ => sum_nonneg fun X hX => ?_, ?_⟩
  · change 0 ≤ if PartDisjoint X Y then p X / R else 0
    split_ifs
    · exact div_nonneg (hp.1 X hX) hR.le
    · exact le_rfl
  unfold complementLawPair
  rw [sum_comm]
  have he (X : RowPair m n) (hX : X ∈ productSlice m n k l) :
      (∑ Y ∈ productSlice m n b c, if PartDisjoint X Y then p X / R else 0) = p X := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, product_avoiding_card hX, Nat.cast_mul]
    change R * (p X / R) = p X
    field_simp
  rw [sum_congr rfl he, hp.2]

/-- The regularity estimate for one complement exposure, with entropy
contraction on both parts and the reference density on the full slice. -/
theorem target_complement_missing_density {m n k l b c : ℕ}
    (hk : k+b ≤ m) (hl : l+c ≤ n) (p : RowPair m n → ℝ)
    (hp : IsFiniteLaw (productSlice m n k l) p) (D : Finset (RowPair m n)) :
    (∑ X ∈ productSlice m n k l, p X *
      density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D)) ≤
      density (productSlice m n b c) (· ∉ D) +
        2 * Real.sqrt (max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) *
          cost (productSlice m n k l) p) := by
  classical
  rw [target_complement_event_eq]
  let S := productSlice m n b c
  let B := S.filter (· ∉ D)
  let μ := complementLawPair (k := k) (l := l) (b := b) (c := c) p
  let q (_ : RowPair m n) := (S.card : ℝ)⁻¹
  have hμ := complement_is_law hk hl p hp
  have hS : S.Nonempty := (powersetCard_nonempty.mpr (by simpa using show b ≤ m by omega)).product
    (powersetCard_nonempty.mpr (by simpa using show c ≤ n by omega))
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hq₁ : ∑ X ∈ S, q X = 1 := by simp [q, nsmul_eq_mul, hs.ne']
  have htv := pool_event_probability_error S B (filter_subset _ _) μ q hμ.1
    (fun _ _ => (inv_pos.mpr hs).le) hμ.2 hq₁ (fun _ _ _ => inv_pos.mpr hs)
  have hEnt : relativeEntropy S μ q = cost S μ := by
    simp [relativeEntropy, cost, q, div_inv_eq_mul]
  have hc := entropy_sampling_complement_pair m n k l b c hk hl p hp
  have hq : (∑ X ∈ B, q X) = density S (· ∉ D) := by
    simp [q, B, density, div_eq_mul_inv, nsmul_eq_mul]
  have h := (le_abs_self _).trans htv
  rw [hq, hEnt] at h
  exact (sub_le_iff_le_add.mp h).trans
    (by rw [add_comm]; exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc)
      (by positivity)) _)

end WindowRanks
