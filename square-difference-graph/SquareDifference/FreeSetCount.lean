module

public import Mathlib
public import SquareDifference.FiniteSarkozy
public import SquareDifference.PairCount

@[expose] public section

/-!
# Counting square-difference-free sets by a fixed-size subset

`Alweiss.independent_count`: for each `D ≥ 1` there is `m ≥ 2` (the `square_pair_count`
witness) such that whenever `4 D m Q² ≤ N`, `4 D m² L < Q`, `0 < L` and `N ≤ L h`, the number of
`SqDiffFree` sets among the `2h`-subsets of `range N` is at most `C(N, h) · C(N / D, h)`.

Route (container argument). In `V = range N` let `O(x) = {y ∈ V : y = x + d², d > 0}` and
`U(T) = ⋃_{x ∈ T} O(x)`. For `S ⊆ V` with `|S| = 2h` maximise `|U(T)| + L |S \ T|` over `T ⊆ S`.
Against `∅`: `L |T| ≤ |U(T)| ≤ N ≤ L h`, so `|T| ≤ h`. Against `insert x T`, `x ∈ S`:
`|O(x) \ U(T)| ≤ L`. Pad `T` inside `S` to size `h`; gains only decrease. If `S` is
square-difference free, no point of `S` lies in `U(T)`. So `S \ T` is an `h`-subset of the pool
`B(T) = {x ∈ V : x ∉ U(T), |O(x) \ U(T)| ≤ L}`, which depends only on `T`, `N`, `L`. Square pairs
inside `B(T)` end outside `U(T)`, so there are at most `|B| L ≤ N L`; `square_pair_count` then forces
`D |B(T)| < N` (or `N = 0`), i.e. `|B(T)| ≤ N / D`. Encode `S` by `(T, S \ T)`.
-/

namespace Alweiss

open Finset

/-- Out-neighbours of `x` in `range N`: `x + d²`, `d > 0`. -/
noncomputable def outN (N x : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun y => ∃ d : ℕ, 0 < d ∧ y = x + d * d)

/-- Union of the out-neighbourhoods of the members of `T`. -/
noncomputable def covU (N : ℕ) (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.biUnion (outN N)

/-- The pool of `T`: points of `range N` outside `covU N T` with gain at most `L`. -/
noncomputable def pool (N L : ℕ) (T : Finset ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun x => x ∉ covU N T ∧ (outN N x \ covU N T).card ≤ L)

theorem mem_outN {N x y : ℕ} : y ∈ outN N x ↔ y < N ∧ ∃ d : ℕ, 0 < d ∧ y = x + d * d := by
  classical
  simp only [outN, mem_filter, mem_range]

theorem mem_covU {N y : ℕ} {T : Finset ℕ} : y ∈ covU N T ↔ ∃ x ∈ T, y ∈ outN N x := by
  classical
  simp only [covU]
  convert mem_biUnion

theorem mem_pool {N L x : ℕ} {T : Finset ℕ} :
    x ∈ pool N L T ↔ x < N ∧ x ∉ covU N T ∧ (outN N x \ covU N T).card ≤ L := by
  classical
  simp only [pool]
  rw [mem_filter, mem_range]

theorem covU_mono {N : ℕ} {T T' : Finset ℕ} (h : T ⊆ T') : covU N T ⊆ covU N T' := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_covU.mp hy
  exact mem_covU.mpr ⟨x, h hx, hy⟩

theorem covU_subset (N : ℕ) (T : Finset ℕ) : covU N T ⊆ range N := by
  intro y hy
  obtain ⟨x, -, hy⟩ := mem_covU.mp hy
  exact mem_range.mpr (mem_outN.mp hy).1

theorem covU_empty (N : ℕ) : covU N ∅ = ∅ := by
  ext y
  simp [mem_covU]

theorem covU_insert (N x : ℕ) (T : Finset ℕ) :
    covU N (insert x T) = outN N x ∪ covU N T := by
  classical
  ext y
  simp only [mem_union, mem_covU, mem_insert]
  constructor
  · rintro ⟨z, hz | hz, hy⟩
    · subst hz; exact Or.inl hy
    · exact Or.inr ⟨z, hz, hy⟩
  · rintro (hy | ⟨z, hz, hy⟩)
    · exact ⟨x, Or.inl rfl, hy⟩
    · exact ⟨z, Or.inr hz, hy⟩

/-- **Maximum and padding.** A square-difference-free `2h`-subset `S` of `range N` contains an
`h`-subset `T` with `S \ T ⊆ pool N L T`. -/
theorem exists_pad {N L h : ℕ} (hL : 0 < L) (hNLh : N ≤ L * h) {S : Finset ℕ}
    (hSV : S ⊆ range N) (hSc : S.card = 2 * h) (hfree : SqDiffFree S) :
    ∃ T ⊆ S, T.card = h ∧ S \ T ⊆ pool N L T := by
  classical
  obtain ⟨T0, hT0mem, hmax⟩ := S.powerset.exists_max_image
    (fun T => (covU N T).card + L * (S \ T).card) ⟨∅, empty_mem_powerset S⟩
  have hT0S : T0 ⊆ S := mem_powerset.mp hT0mem
  -- against ∅
  have hcmp := hmax ∅ (empty_mem_powerset S)
  simp only [covU_empty, card_empty, sdiff_empty, zero_add] at hcmp
  have hsplit := card_sdiff_add_card_eq_card hT0S
  have hU0 : (covU N T0).card ≤ N := (card_le_card (covU_subset N T0)).trans (card_range N).le
  have hLT : L * T0.card ≤ (covU N T0).card := by
    have : L * S.card = L * (S \ T0).card + L * T0.card := by rw [← hsplit, mul_add]
    linarith
  have hT0h : T0.card ≤ h := Nat.le_of_mul_le_mul_left (hLT.trans (hU0.trans hNLh)) hL
  -- pad
  obtain ⟨T, hT0T, hTS, hTc⟩ :=
    exists_subsuperset_card_eq hT0S hT0h (by omega : h ≤ S.card)
  refine ⟨T, hTS, hTc, ?_⟩
  intro x hx
  rw [mem_sdiff] at hx
  obtain ⟨hxS, hxT⟩ := hx
  have hxN : x < N := mem_range.mp (hSV hxS)
  -- independence: x is outside covU N T
  have hxU : x ∉ covU N T := by
    intro hU
    obtain ⟨t, ht, hxt⟩ := mem_covU.mp hU
    obtain ⟨-, d, hd, hxd⟩ := mem_outN.mp hxt
    exact hfree t (hTS ht) x hxS d hd hxd
  -- gain against insert x T0
  have hins : insert x T0 ∈ S.powerset := mem_powerset.mpr (insert_subset hxS hT0S)
  have hcmp2 := hmax _ hins
  simp only [covU_insert] at hcmp2
  rw [← card_sdiff_add_card] at hcmp2
  have hB : (S \ T0).card ≤ (S \ insert x T0).card + 1 := by
    calc (S \ T0).card ≤ (insert x (S \ insert x T0)).card := by
          apply card_le_card
          intro y hy
          rw [mem_sdiff] at hy
          rw [mem_insert, mem_sdiff, mem_insert]
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hy.1, fun h => h.elim hyx hy.2⟩
      _ ≤ (S \ insert x T0).card + 1 := card_insert_le _ _
  have hgain0 : (outN N x \ covU N T0).card ≤ L := by
    have := Nat.mul_le_mul_left L hB
    rw [mul_add, mul_one] at this
    linarith
  have hgain : (outN N x \ covU N T).card ≤ L := by
    refine le_trans (card_le_card ?_) hgain0
    intro y hy
    rw [mem_sdiff] at hy ⊢
    exact ⟨hy.1, fun h => hy.2 (covU_mono hT0T h)⟩
  exact mem_pool.mpr ⟨hxN, hxU, hgain⟩

/-- Square pairs inside the pool number at most `|pool| · L`. -/
theorem squarePairs_pool_le (N L : ℕ) (T : Finset ℕ) :
    (squarePairs (pool N L T)).card ≤ (pool N L T).card * L := by
  classical
  set B := pool N L T with hBdef
  have hsub : squarePairs B ⊆
      B.biUnion (fun a => (outN N a \ covU N T).image (fun b => (a, b))) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb, d, hd, hab⟩ := mem_squarePairs.mp hp
    rw [mem_biUnion]
    refine ⟨a, ha, mem_image.mpr ⟨b, ?_, rfl⟩⟩
    obtain ⟨hbN, hbU, -⟩ := mem_pool.mp hb
    exact mem_sdiff.mpr ⟨mem_outN.mpr ⟨hbN, d, hd, hab⟩, hbU⟩
  calc (squarePairs B).card
      ≤ (B.biUnion (fun a => (outN N a \ covU N T).image (fun b => (a, b)))).card :=
        card_le_card hsub
    _ ≤ ∑ a ∈ B, ((outN N a \ covU N T).image (fun b => (a, b))).card := card_biUnion_le
    _ ≤ ∑ a ∈ B, L := by
        apply sum_le_sum
        intro a ha
        exact card_image_le.trans (mem_pool.mp ha).2.2
    _ = B.card * L := by rw [sum_const, smul_eq_mul]

/-- **Pool size.** With the `m` of `square_pair_count`, every pool has at most `N / D` points. -/
theorem pool_card_le {D m : ℕ} (hD : 1 ≤ D)
    (hm : ∀ N Q : ℕ, 4 * D * m * Q ^ 2 ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ D * A.card →
        N * Q ≤ 4 * D * m ^ 2 * (squarePairs A).card)
    {N Q L : ℕ} (hNQ : 4 * D * m * Q ^ 2 ≤ N) (hQL : 4 * D * m ^ 2 * L < Q)
    (T : Finset ℕ) : (pool N L T).card ≤ N / D := by
  set B := pool N L T with hBdef
  have hBV : B ⊆ range N := fun x hx => mem_range.mpr (mem_pool.mp hx).1
  have hBN : B.card ≤ N := (card_le_card hBV).trans (card_range N).le
  rw [Nat.le_div_iff_mul_le (by omega)]
  by_contra hlt
  rw [not_le] at hlt
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have : B.card = 0 := by omega
      rw [this, zero_mul] at hlt
      omega
    · exact h0
  have hdense : N ≤ D * B.card := by rw [mul_comm]; exact hlt.le
  have h1 := hm N Q hNQ B hBV hdense
  have h2 := squarePairs_pool_le N L T
  rw [← hBdef] at h2
  set K := 4 * D * m ^ 2 with hK
  have h3 : N * Q ≤ N * (K * L) :=
    calc N * Q ≤ K * (squarePairs B).card := h1
      _ ≤ K * (B.card * L) := Nat.mul_le_mul_left K h2
      _ ≤ K * (N * L) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right L hBN)
      _ = N * (K * L) := by ring
  nlinarith [h3, hQL, hN]

open Classical in
/-- **Independent-set count.** For `D ≥ 1` there is `m ≥ 2` such that, when
`4 D m Q² ≤ N`, `4 D m² L < Q`, `0 < L` and `N ≤ L h`, at most `C(N, h) · C(N / D, h)` of the
`2h`-subsets of `range N` are square-difference free. -/
theorem independent_count :
    ∀ D : ℕ, D ≥ 1 → ∃ m : ℕ, m ≥ 2 ∧ ∀ N Q L h : ℕ,
      4 * D * m * Q ^ 2 ≤ N → 4 * D * m ^ 2 * L < Q → 0 < L → N ≤ L * h →
        (((Finset.range N).powersetCard (2 * h)).filter (fun S => SqDiffFree S)).card ≤
          Nat.choose N h * Nat.choose (N / D) h := by
  intro D hD
  obtain ⟨m, hm2, hm⟩ := square_pair_count D hD
  refine ⟨m, hm2, ?_⟩
  intro N Q L h hNQ hQL hL hNLh
  classical
  have hsub : ((range N).powersetCard (2 * h)).filter (fun S => SqDiffFree S) ⊆
      ((range N).powersetCard h).biUnion
        (fun T => ((pool N L T).powersetCard h).image (fun R => T ∪ R)) := by
    intro S hS
    rw [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hSV, hSc⟩, hfree⟩ := hS
    obtain ⟨T, hTS, hTc, hpool⟩ := exists_pad hL hNLh hSV hSc hfree
    rw [mem_biUnion]
    refine ⟨T, mem_powersetCard.mpr ⟨hTS.trans hSV, hTc⟩, mem_image.mpr ⟨S \ T, ?_, ?_⟩⟩
    · refine mem_powersetCard.mpr ⟨hpool, ?_⟩
      have := card_sdiff_add_card_eq_card hTS
      omega
    · exact union_sdiff_of_subset hTS
  refine (card_le_card hsub).trans ?_
  calc (((range N).powersetCard h).biUnion
        (fun T => ((pool N L T).powersetCard h).image (fun R => T ∪ R))).card
      ≤ ∑ T ∈ (range N).powersetCard h,
          (((pool N L T).powersetCard h).image (fun R => T ∪ R)).card := card_biUnion_le
    _ ≤ ∑ T ∈ (range N).powersetCard h, Nat.choose (N / D) h := by
        apply sum_le_sum
        intro T _
        calc (((pool N L T).powersetCard h).image (fun R => T ∪ R)).card
            ≤ ((pool N L T).powersetCard h).card := card_image_le
          _ = Nat.choose (pool N L T).card h := card_powersetCard _ _
          _ ≤ Nat.choose (N / D) h := Nat.choose_le_choose _ (pool_card_le hD hm hNQ hQL T)
    _ = Nat.choose N h * Nat.choose (N / D) h := by
        rw [sum_const, card_powersetCard, card_range, smul_eq_mul]

end Alweiss
