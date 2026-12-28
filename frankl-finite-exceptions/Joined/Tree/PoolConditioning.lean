module

public import Joined.Tree.PoolRows
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

def rowUnion {n b : ℕ} (X : Fin b → Row n) : Row n := univ.biUnion X

def poolPartitions {n : ℕ} (b k : ℕ) (U : Row n) : Finset (Fin b → Row n) :=
  (disjointRows n k b).filter fun X => rowUnion X = U

theorem rowUnion_mem_slice {n k b : ℕ} {X : Fin b → Row n}
    (hX : X ∈ disjointRows n k b) : rowUnion X ∈ slice n (b * k) := by
  obtain ⟨hc, hd⟩ := (mem_filter.mp hX).2
  refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
  rw [rowUnion, card_biUnion (fun i _ j _ hij => hd i j hij)]
  simp only [fun i => (mem_powersetCard.mp (hc i)).2, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_cast

private theorem rowUnion_relabel {n b : ℕ} (π : Equiv.Perm (Fin n)) (X : Fin b → Row n) :
    rowUnion (π • X) = π • rowUnion X := by
  change univ.biUnion (fun i => (X i).image π) = (univ.biUnion X).image π
  ext t
  simp only [mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨x, ⟨i, hx⟩, rfl⟩
  · rintro ⟨x, ⟨i, hx⟩, rfl⟩
    exact ⟨i, x, hx, rfl⟩

private theorem poolPartitions_relabel {n b k : ℕ} {U V : Row n}
    (π : Equiv.Perm (Fin n)) (hπ : π • U = V) :
    (poolPartitions b k U).card = (poolPartitions b k V).card := by
  have maps (σ : Equiv.Perm (Fin n)) {A B : Row n} (hσ : σ • A = B)
      (X : Fin b → Row n) (hX : X ∈ poolPartitions b k A) :
      σ • X ∈ poolPartitions b k B := by
    obtain ⟨hd, hu⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨relabel_disjointRows hd σ, by rw [rowUnion_relabel, hu, hσ]⟩
  have hπ' : π⁻¹ • V = U := by rw [← hπ, inv_smul_smul]
  exact card_bij' (fun X _ => π • X) (fun X _ => π⁻¹ • X)
    (maps π hπ) (maps π⁻¹ hπ') (fun X _ => inv_smul_smul π X) (fun X _ => smul_inv_smul π X)

/-- Sampling the pool first and then a uniform ordered partition gives
the uniform law of disjoint rows on the part. -/
theorem pool_partition_average {n k b : ℕ} (h : b * k ≤ n)
    (f : (Fin b → Row n) → ℝ) :
    (𝔼 U ∈ slice n (b * k), 𝔼 X ∈ poolPartitions b k U, f X) =
      𝔼 X ∈ disjointRows n k b, f X := by
  classical
  let A := rowUnion (rowBlock h)
  have hA := rowUnion_mem_slice (rowBlock_mem h)
  have hc (U : Row n) (hU : U ∈ slice n (b * k)) :
      (poolPartitions b k U).card = (poolPartitions b k A).card := by
    obtain ⟨π, hπ⟩ := relabel_row ((mem_powersetCard.mp hU).2.trans (mem_powersetCard.mp hA).2.symm)
    exact poolPartitions_relabel π hπ
  have hd (X : Fin b → Row n) (hX : X ∈ disjointRows n k b) :
      (slice n (b * k)).filter (fun U => rowUnion X = U) = {rowUnion X} := by
    ext U
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ rowUnion_mem_slice hX, h.symm⟩⟩
  have havg := expect_regular_incidence (slice n (b * k)) (disjointRows n k b)
    (fun U X => rowUnion X = U) hc (fun X hX => by rw [hd X hX, card_singleton])
    (fun _ X => f X)
  exact havg.trans (expect_congr rfl fun X hX => by rw [hd X hX, expect_singleton])

/-- The conditional marginal of one row of a uniform pool partition is
the uniform slice of that pool. -/
theorem pool_partition_row {n k b : ℕ} {U : Row n} (hU : U ∈ slice n (b * k))
    (i : Fin b) (f : Row n → ℝ) :
    (𝔼 X ∈ poolPartitions b k U, f (X i)) = 𝔼 Y ∈ U.powersetCard k, f Y := by
  classical
  let S := poolPartitions b k U
  let T := U.powersetCard k
  have hM (X : Fin b → Row n) (hX : X ∈ S) : X i ∈ T := by
    obtain ⟨hd, hu⟩ := mem_filter.mp hX
    refine mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp ((mem_filter.mp hd).2.1 i)).2⟩
    intro x hx
    rw [← hu]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have hT : T.Nonempty := by
    have hb : 0 < b := Nat.zero_lt_of_lt i.isLt
    have hk : k ≤ b * k := by
      have := Nat.mul_le_mul_right k (show 1 ≤ b by omega)
      simpa using this
    exact powersetCard_nonempty.mpr (hk.trans_eq (mem_powersetCard.mp hU).2.symm)
  obtain ⟨Y₀, hY₀⟩ := hT
  have hfib (Y : Row n) (hY : Y ∈ T) :
      (S.filter (fun X => X i = Y)).card = (S.filter (fun X => X i = Y₀)).card := by
    obtain ⟨hYsub, hYc⟩ := mem_powersetCard.mp hY
    obtain ⟨hY₀sub, hY₀c⟩ := mem_powersetCard.mp hY₀
    obtain ⟨π, hπY, hπU⟩ := relabel_inside_pool hYsub hY₀sub (hYc.trans hY₀c.symm)
    have maps (σ : Equiv.Perm (Fin n)) (hσ : σ • U = U) {Y Z : Row n}
        (hYZ : σ • Y = Z) (X : Fin b → Row n) (hX : X ∈ S.filter (fun X => X i = Y)) :
        σ • X ∈ S.filter (fun X => X i = Z) := by
      obtain ⟨hX, hi⟩ := mem_filter.mp hX
      obtain ⟨hd, hu⟩ := mem_filter.mp hX
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨relabel_disjointRows hd σ, ?_⟩, ?_⟩
      · rw [rowUnion_relabel, hu, hσ]
      · change σ • X i = Z
        rw [hi, hYZ]
    have hu : π⁻¹ • U = U := by nth_rw 1 [← hπU]; exact inv_smul_smul π U
    have hy : π⁻¹ • Y₀ = Y := by rw [← hπY, inv_smul_smul]
    exact card_bij' (fun X _ => π • X) (fun X _ => π⁻¹ • X)
      (maps π hπU hπY) (maps π⁻¹ hu hy) (fun X _ => inv_smul_smul π X) (fun X _ => smul_inv_smul π X)
  have hsingle (X : Fin b → Row n) (hX : X ∈ S) :
      T.filter (fun Y => X i = Y) = {X i} := by
    ext Y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hM X hX, h.symm⟩⟩
  have havg := expect_regular_incidence S T (fun X Y => X i = Y)
    (fun X hX => by rw [hsingle X hX, card_singleton]) hfib (fun _ Y => f Y)
  -- All fibres are nonempty since the domains have a reference partition.
  have hbkn : b * k ≤ n := by
    rw [← (mem_powersetCard.mp hU).2]
    simpa using card_le_univ U
  let X₀ := rowBlock hbkn
  have horbit : ∃ σ : Equiv.Perm (Fin n), σ • rowUnion X₀ = U := by
    exact relabel_row ((mem_powersetCard.mp (rowUnion_mem_slice (rowBlock_mem hbkn))).2.trans
      (mem_powersetCard.mp hU).2.symm)
  obtain ⟨σ, hσ⟩ := horbit
  have hX : σ • X₀ ∈ S :=
    mem_filter.mpr ⟨relabel_disjointRows (rowBlock_mem hbkn) σ, by rw [rowUnion_relabel, hσ]⟩
  have hpos : 0 < (S.filter (fun X => X i = Y₀)).card := by
    rw [← hfib _ (hM _ hX)]
    exact card_pos.mpr ⟨σ • X₀, mem_filter.mpr ⟨hX, rfl⟩⟩
  calc
    _ = 𝔼 X ∈ S, 𝔼 Y ∈ T.filter (fun Y => X i = Y), f Y := by
      exact expect_congr rfl fun X hX => by rw [hsingle X hX, expect_singleton]
    _ = 𝔼 Y ∈ T, 𝔼 X ∈ S.filter (fun X => X i = Y), f Y := havg
    _ = _ := by
      refine expect_congr rfl fun Y hY => expect_const (card_pos.mp ?_) _
      rw [hfib Y hY]
      exact hpos

theorem poolPartitions_nonempty {n k b : ℕ} {U : Row n} (hU : U ∈ slice n (b * k)) :
    (poolPartitions b k U).Nonempty := by
  have hk : b * k ≤ n := (mem_powersetCard.mp hU).2.symm.trans_le (by simpa using card_le_univ U)
  obtain ⟨σ, hσ⟩ := relabel_row
    ((mem_powersetCard.mp (rowUnion_mem_slice (rowBlock_mem hk))).2.trans (mem_powersetCard.mp hU).2.symm)
  exact ⟨σ • rowBlock hk, mem_filter.mpr ⟨relabel_disjointRows (rowBlock_mem hk) σ,
    by rw [rowUnion_relabel, hσ]⟩⟩

/-- In a fixed two-part pool the conditional row is uniform in both parts. -/
theorem pool_partition_product_row {m n k l b : ℕ} {U : RowPair m n}
    (hU : U ∈ productSlice m n (b * k) (b * l))
    (i : Fin b) (f : RowPair m n → ℝ) :
    (𝔼 X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2, f (X.1 i, X.2 i)) =
      𝔼 Y ∈ U.1.powersetCard k ×ˢ U.2.powersetCard l, f Y := by
  obtain ⟨hU1, hU2⟩ := mem_product.mp hU
  rw [expect_product, expect_product, expect_congr rfl (fun X _ =>
    pool_partition_row hU2 i (fun Y => f (X i, Y))), expect_comm,
    expect_congr rfl (fun Y _ => pool_partition_row hU1 i (fun X => f (X, Y))), expect_comm]

/-- Unconditional average for the two-part pool experiment. Each part is
sampled independently, with a uniform partition conditional on the pool. -/
theorem product_pool_partition_average {m n k l b : ℕ}
    (hm : b * k ≤ m) (hn : b * l ≤ n)
    (f : (Fin b → Row m) × (Fin b → Row n) → ℝ) :
    (𝔼 U ∈ productSlice m n (b * k) (b * l),
      𝔼 X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2, f X) =
      𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), f (π.1 • rowBlock hm, π.2 • rowBlock hn) := by
  simp only [productSlice]
  rw [expect_product]
  have hprod (U : Row m) (V : Row n) :
      (𝔼 X ∈ poolPartitions b k U ×ˢ poolPartitions b l V, f X) =
        𝔼 X ∈ poolPartitions b k U, 𝔼 Y ∈ poolPartitions b l V, f (X, Y) := expect_product _ _ _
  simp_rw [hprod]
  calc
    _ = 𝔼 U ∈ slice m (b * k), 𝔼 X ∈ poolPartitions b k U,
        𝔼 V ∈ slice n (b * l), 𝔼 Y ∈ poolPartitions b l V, f (X, Y) := by
      refine expect_congr rfl fun U _ => expect_comm _ _ _
    _ = 𝔼 X ∈ disjointRows m k b, 𝔼 Y ∈ disjointRows n l b, f (X, Y) := by
      simp_rw [pool_partition_average hn, pool_partition_average hm]
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      symm
      calc
        (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin n), f (π • rowBlock hm, ρ • rowBlock hn)) =
            𝔼 π : Equiv.Perm (Fin m), 𝔼 Y ∈ disjointRows n l b, f (π • rowBlock hm, Y) :=
          expect_congr rfl fun π _ => uniform_permuted_rows (rowBlock_mem hn) (fun Y => f (π • rowBlock hm, Y))
        (𝔼 π : Equiv.Perm (Fin m), 𝔼 Y ∈ disjointRows n l b, f (π • rowBlock hm, Y)) =
            𝔼 Y ∈ disjointRows n l b, 𝔼 π : Equiv.Perm (Fin m), f (π • rowBlock hm, Y) :=
          expect_comm _ _ _
        _ = 𝔼 Y ∈ disjointRows n l b, 𝔼 X ∈ disjointRows m k b, f (X, Y) := by
          exact expect_congr rfl fun Y _ => uniform_permuted_rows (rowBlock_mem hm) (fun X => f (X, Y))
        _ = _ := expect_comm _ _ _

end WindowTree
