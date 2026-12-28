module

public import Joined.Cases.GainTransfer
public import Joined.Tree.ClippedNesting
public import Joined.Tree.CompletedBlockLaw
public import Joined.Tree.RankTailInput

@[expose] public section

/-! The gain of a clip against the gain of a longer clip. The two frozen trials differ only
if one of the two cutoffs of the longer clip leaves the shorter one, so the difference is a
rank tail. This is used for the field `error` when `s` is bounded. -/

open Finset Window WindowRanks WindowTree
open scoped BigOperators

namespace WindowCases

attribute [local instance] Classical.propDecidable

/-- Room for two disjoint rows of the clip `(-M, L]`. -/
structure Room {a : Parameters} (b : Split a) (M L : ℕ) : Prop where
  lt : L ≤ M
  inside : 8 * M ≤ b.K
  outside : 8 * M ≤ b.g
  large : 5 * b.K ≤ b.m
  large' : 4 * b.g ≤ b.N

/-- The cutoff of the block that starts at `(s, u)`. -/
noncomputable def blockCut {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (K g : ℕ)
    (D : Family n) (M L s u : ℕ) : ℤ :=
  lastPassing (-(M : ℤ)) L fun j => chainBlock σ τ s u K g j ∈ D

/-- The two greedy cutoffs. -/
noncomputable def pairCut {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (K g : ℕ)
    (D : Family n) (M L : ℕ) : ℤ × ℤ :=
  let x := blockCut σ τ K g D M L 0 0
  (x, blockCut σ τ K g D M L ((K : ℤ)+x).toNat ((g : ℤ)-x).toNat)

/-- A cutoff strictly inside a longer clip is the cutoff of the shorter clip. -/
theorem cut_eq {M M' L L' : ℕ} (hM : M < M') (hL : L < L') (P : ℤ → Prop)
    (hn : ∀ i j, -(M' : ℤ) < i → i ≤ j → j ≤ L' → P j → P i)
    (h₁ : P (-(M : ℤ))) (h₂ : ¬ P (L+1)) :
    lastPassing (-(M : ℤ)) L P = lastPassing (-(M' : ℤ)) L' P := by
  have hs (z : ℤ) (hz : z ∈ Ioc (-(M' : ℤ)) (L' : ℤ)) :=
    lastPassing_survival P hz fun i j hi hij hj => hn i j hi hij hj
  have hs' (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ)) :=
    lastPassing_survival P hz fun i j hi hij hj => hn i j (by omega) hij (by omega)
  have hb := lastPassing_bounds (lo := -(M : ℤ)) (hi := L) (by omega) P
  have a₁ : -(M : ℤ) ≤ lastPassing (-(M' : ℤ)) L' P :=
    (hs _ (mem_Ioc.mpr ⟨by omega, by omega⟩)).mpr h₁
  have a₂ : lastPassing (-(M' : ℤ)) L' P ≤ L := by
    by_contra h
    exact h₂ ((hs (L+1) (mem_Ioc.mpr ⟨by omega, by omega⟩)).mp (by omega))
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hb.1 with h | h
    · rw [← h]; exact a₁
    · have hm := mem_Ioc.mpr ⟨h, hb.2⟩
      exact (hs _ (mem_Ioc.mpr ⟨by omega, by omega⟩)).mpr ((hs' _ hm).mp le_rfl)
  · rcases eq_or_lt_of_le a₁ with h | h
    · rw [← h]; exact hb.1
    · have hm := mem_Ioc.mpr ⟨h, a₂⟩
      exact (hs' _ hm).mpr ((hs _ (mem_Ioc.mpr ⟨by omega, by omega⟩)).mp le_rfl)

section
variable {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) {D : Family a.n} {M L : ℕ}

/-- The two embeddings of a pair of orders. -/
noncomputable abbrev inEmb (o : OrderPair b.m b.N) : Fin b.m ↪ Fin a.n :=
  o.1.toEmbedding.trans (rankPairInside b hm)

noncomputable abbrev outEmb (o : OrderPair b.m b.N) : Fin b.N ↪ Fin a.n :=
  o.2.toEmbedding.trans (rankPairOutside b hm)

theorem inEmb_mem (o : OrderPair b.m b.N) (x : Fin b.m) :
    inEmb b hm o x ∈ univ.map (rankPairInside b hm) := mem_map_of_mem _ (mem_univ _)

theorem outEmb_not_mem (o : OrderPair b.m b.N) (x : Fin b.N) :
    outEmb b hm o x ∉ univ.map (rankPairInside b hm) := fun hx =>
  disjoint_left.mp (encoding_disjoint b hm) hx (mem_map_of_mem _ (mem_univ _))

theorem family_card (hK : b.K ≤ a.d) (hD : Admissible a D) (X : Row a.n) (hX : X ∈ D) :
    X.card = b.K+b.g := by
  have h := hD.1 X hX
  dsimp only [Split.g]
  omega

theorem clipped_block_nesting (hs : Shifted D) (hR : Room b M L)
    (o : OrderPair b.m b.N) (k : ℕ) (u : ℕ) (hk : k ≤ b.K + M) (hu : u ≤ b.g + M) :
    ∀ i j, -(M : ℤ) ≤ i → i ≤ j → j ≤ L →
      clippedPartition D (univ.map (rankPairInside b hm)) 1 (b.K+b.g) (b.K-M) (b.K+L)
        (chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g j) →
      clippedPartition D (univ.map (rankPairInside b hm)) 1 (b.K+b.g) (b.K-M) (b.K+L)
        (chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g i) := by
  have hσ : univ.map (inEmb b hm o) = univ.map (rankPairInside b hm) := permuted_order_labels _ _
  have hτ : univ.map (outEmb b hm o) = univ.map (rankPairOutside b hm) :=
    permuted_order_labels _ _
  have hd : Disjoint (univ.map (inEmb b hm o)) (univ.map (outEmb b hm o)) := by
    rw [hσ, hτ]; exact encoding_disjoint b hm
  have hsep : ∀ x ∈ univ.map (inEmb b hm o), ∀ y ∈ univ.map (outEmb b hm o), x < y := by
    intro x hx y hy
    obtain ⟨x', _, rfl⟩ := mem_map.mp hx
    obtain ⟨y', _, rfl⟩ := mem_map.mp hy
    refine Fin.lt_def.mpr ?_
    have e₁ := WindowShort.rankPairInside_val hm (o.1 x')
    have e₂ := WindowShort.rankPairOutside_val hm (o.2 y')
    have := (o.1 x').isLt
    change (rankPairInside b hm (o.1 x')).val < (rankPairOutside b hm (o.2 y')).val
    omega
  obtain ⟨hLM, h₁, h₂, h₃, h₄⟩ := hR
  have hn := clipped_chainBlock_nesting (b := 1) (K := b.K) (g := b.g) (L := L) (M := M)
    (inEmb b hm o) (outEmb b hm o) hd hsep hs (by omega) k u (fun z hz => by
      have := mem_Icc.mp hz
      simp only [Nat.cast_one, neg_one_mul, one_mul] at this
      refine ⟨by omega, by omega, by omega, by omega⟩)
  simp only [Nat.cast_one, neg_one_mul, one_mul, hσ] at hn
  exact fun i j hi hij hj hp => hn i j hi hij hj hp

theorem block_nesting (hK : b.K ≤ a.d) (hD : Admissible a D) (hs : Shifted D) (hR : Room b M L)
    (o : OrderPair b.m b.N) (k : ℕ) (u : ℕ) (hk : k ≤ b.K + M) (hu : u ≤ b.g + M)
    (i j : ℤ) (hi : -(M : ℤ) < i) (hij : i ≤ j) (hj : j ≤ L)
    (hp : chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g j ∈ D) :
    chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g i ∈ D := by
  have hr := hR
  obtain ⟨hLM, h₁, h₂, h₃, h₄⟩ := hR
  have hb (z : ℤ) (hz : -(M : ℤ) < z) (hz' : z ≤ L) :=
    partition_block_iff (M := M) (L := L) D _ (family_card b hK hD) _ _ (inEmb_mem b hm o)
      (outEmb_not_mem b hm o) (by omega) k u z (mem_Ioc.mpr ⟨hz, hz'⟩) (by omega)
  exact (hb i hi (hij.trans hj)).mp (clipped_block_nesting b hm hs hr o k u hk hu i j hi.le hij hj
    ((hb j (hi.trans_le hij) hj).mpr hp))

theorem blockCut_clipped (hK : b.K ≤ a.d) (hD : Admissible a D) (hR : Room b M L)
    (o : OrderPair b.m b.N) (k : ℕ) (u : ℕ) (hk : k ≤ b.K + M) :
    lastPassing (-(M : ℤ)) L (fun j =>
      clippedPartition D (univ.map (rankPairInside b hm)) 1 (b.K+b.g) (b.K-M) (b.K+L)
        (chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g j)) =
      blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L k u := by
  obtain ⟨hLM, h₁, h₂, h₃, h₄⟩ := hR
  exact lastPassing_congr_active _ _ _ _ fun z hz =>
    partition_block_iff D _ (family_card b hK hD) _ _ (inEmb_mem b hm o)
      (outEmb_not_mem b hm o) (by omega) k u z hz (by have := mem_Ioc.mp hz; omega)

/-- The frozen trial of the restricted orders is the survival of the two greedy cutoffs. -/
theorem trial_iff_pairCut (hK : b.K ≤ a.d) (hD : Admissible a D) (hs : Shifted D)
    (hR : Room b M L) (o : OrderPair b.m b.N) (z : ℤ)
    (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L))
    (hI : ((2*(b.K : ℤ)+z).toNat) ≤ b.m) (hO : ((2*(b.g : ℤ)-z).toNat) ≤ b.N) :
    frozenPairTrial ((Fin.castLEEmb hI).trans (inEmb b hm o))
        ((Fin.castLEEmb hO).trans (outEmb b hm o)) b.K b.g M L
        (clippedPartition D (univ.map (rankPairInside b hm)) 1 (b.K+b.g) (b.K-M) (b.K+L)) z ↔
      z ≤ (pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L).1 +
        (pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L).2 := by
  have hr := hR
  obtain ⟨hLM, h₁, h₂, h₃, h₄⟩ := hR
  have h := frozen_pair_trial_greedy (inEmb b hm o) (outEmb b hm o)
    (clippedPartition D (univ.map (rankPairInside b hm)) 1 (b.K+b.g) (b.K-M) (b.K+L)) z hz hI hO
    (by omega) (by omega)
    (fun i j hi hij hj hp => by
      have := clipped_block_nesting b hm hs hr o 0 0 (by omega) (by omega) i j hi.le hij hj
      simp only [chainBlock_zero] at this
      exact this hp)
    (fun k hk i j hi hij hj hp => by
      have := mem_Icc.mp hk
      exact clipped_block_nesting b hm hs hr o _ _ (by omega) (by omega) i j hi.le hij hj hp)
  refine h.symm.trans ?_
  have hx := blockCut_clipped b hm hK hD hr o 0 0 (by omega)
  simp only [chainBlock_zero] at hx
  have hb : -(M : ℤ) ≤ blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0 ∧
      blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0 ≤ L :=
    lastPassing_bounds (by omega) _
  have hy := blockCut_clipped b hm hK hD hr o
    ((b.K : ℤ)+blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0).toNat
    ((b.g : ℤ)-blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0).toNat (by omega)
  have hb' := lastPassing_bounds (lo := -(M : ℤ)) (hi := L) (by omega) (fun j =>
    chainBlock (inEmb b hm o) (outEmb b hm o)
      ((b.K : ℤ)+blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0).toNat
      ((b.g : ℤ)-blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0).toNat b.K b.g j ∈ D)
  dsimp only [greedyRankCutoffs]
  rw [hx, min_eq_left hb.2, hy]
  change z ≤ _ + min (blockCut _ _ _ _ _ _ _ _ _) _ ↔ _
  rw [min_eq_left (show blockCut _ _ _ _ _ _ _ _ _ ≤ _ from hb'.2)]
  rfl

/-- The bad event of a block: it already passes above the clip, or fails at the bottom. -/
def Leaves (D : Family a.n) (M L : ℕ) (o : OrderPair b.m b.N) (k u : ℕ) : Prop :=
  chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g ((L : ℤ)+1) ∈ D ∨
    chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g (-(M : ℤ)) ∉ D

theorem pairCut_eq (hK : b.K ≤ a.d) (hD : Admissible a D) (hs : Shifted D) {M' L' : ℕ}
    (hM : M < M') (hL : L < L') (hR : Room b M' L') (o : OrderPair b.m b.N)
    (h₀ : ¬ Leaves b hm D M L o 0 0)
    (h : ∀ k ∈ Icc (-(M : ℤ)) (L : ℤ),
      ¬ Leaves b hm D M L o ((b.K : ℤ)+k).toNat ((b.g : ℤ)-k).toNat) :
    pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L =
      pairCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M' L' := by
  have hr := hR
  obtain ⟨hLM', h₁, h₂, h₃, h₄⟩ := hR
  have hcut (k u : ℕ) (hk : k ≤ b.K + M') (hu : u ≤ b.g + M')
      (hl : ¬ Leaves b hm D M L o k u) :
      blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L k u =
        blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M' L' k u := by
    unfold Leaves at hl
    push Not at hl
    exact cut_eq hM hL _ (fun i j hi hij hj hp =>
      block_nesting b hm hK hD hs hr o k u hk hu i j hi hij hj hp) hl.2 hl.1
  have hb : -(M : ℤ) ≤ blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0 ∧
      blockCut (inEmb b hm o) (outEmb b hm o) b.K b.g D M L 0 0 ≤ L :=
    lastPassing_bounds (by omega) _
  have hx := hcut 0 0 (by omega) (by omega) h₀
  have hy := hcut _ _ (by omega) (by omega) (h _ (mem_Icc.mpr hb))
  unfold pairCut
  dsimp only
  rw [← hx, ← hy]

/-- The probability that a block leaves the clip. -/
theorem leaves_prob (hK : b.K ≤ a.d) (hR : Room b (M+1) (L+1)) (k u : ℕ)
    (hk : k ≤ b.K + M) (hu : u ≤ b.g + M) :
    (𝔼 o : OrderPair b.m b.N, if Leaves b hm D M L o k u then (1 : ℝ) else 0) ≤
      b.p D (L+1 : ℕ) + (1 - b.p D (-(M : ℤ))) := by
  obtain ⟨hLM, h₁, h₂, h₃, h₄⟩ := hR
  have hlaw (z : ℤ) (hz : -(M : ℤ) ≤ z) (hz' : z ≤ L+1) :
      (𝔼 o : OrderPair b.m b.N, if chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g z ∈ D
        then (1 : ℝ) else 0) = b.p D z := by
    have h := ordered_chainBlock_marginal (rankPairInside b hm) (rankPairOutside b hm) k u b.K b.g z
      (by omega) (by omega) (fun X => if X ∈ D then (1 : ℝ) else 0)
    refine h.trans ?_
    simp only [chainBlock_zero]
    exact uniform_order_rank_acceptance b hm hK D z (by omega) (by omega) (by omega) (by omega)
  have e₁ := hlaw ((L : ℤ)+1) (by omega) le_rfl
  have e₂ := hlaw (-(M : ℤ)) le_rfl (by omega)
  have h (o : OrderPair b.m b.N) : (if Leaves b hm D M L o k u then (1 : ℝ) else 0) ≤
      (if chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g ((L : ℤ)+1) ∈ D then (1 : ℝ) else 0) +
        (1 - if chainBlock (inEmb b hm o) (outEmb b hm o) k u b.K b.g (-(M : ℤ)) ∈ D
          then (1 : ℝ) else 0) := by
    unfold Leaves
    split_ifs with h₁ h₂ h₃ h₄ h₅ <;> first | (exfalso; tauto) | norm_num
  refine (expect_le_expect fun o _ => h o).trans ?_
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, e₁, e₂]
  push_cast
  exact le_rfl

end

end WindowCases
