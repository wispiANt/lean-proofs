module

public import Joined.BoundaryGreedyObservables
public import Joined.BoundaryProjectionChoice
public import Joined.BoundaryRankOneBudgets
public import Joined.NaturalRankMissing
public import Joined.NaturalRankReference

@[expose] public section

open Finset Window WindowCompare LastStretch

namespace WindowRanks

theorem rank_one_mark_count (U M : Finset ℕ) (r g : ℕ) (hr : 0 < r) (hg : 2 ≤ g)
    (hU₀ : 0 < U.card) (hU : U.card ≤ r*g) :
    (M.card : ℝ)/((r : ℝ)/32) ≤ 64*((M.card : ℝ)*(((g-1 : ℕ) : ℝ)/U.card)) := by
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have hUg : (U.card : ℝ) ≤ (r : ℝ)*g := by exact_mod_cast hU
  have hU₀' : (0 : ℝ) < U.card := by exact_mod_cast hU₀
  have hg' : (g : ℝ) ≤ 2*((g-1 : ℕ) : ℝ) := by exact_mod_cast (show g ≤ 2*(g-1) by omega)
  have hQ : 1/(2*(r : ℝ)) ≤ ((g-1 : ℕ) : ℝ)/U.card :=
    (div_le_div_iff₀ (by positivity) hU₀').mpr (by
      have H := mul_le_mul_of_nonneg_left hg' hR.le
      nlinarith only [H,hUg])
  have H := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 64*(M.card : ℝ) by positivity)
  convert H using 1 <;> ring

theorem rank_one_population_floor (r h K g V W z : ℕ) (hz : z ≤ 1)
    (hr : 128 ≤ r) (hK : 1 ≤ K) (hg : 8 ≤ g)
    (hh : (h : ℝ) ≤ (r : ℝ)/1000)
    (hV : (r : ℝ)*K ≤ V) (hW : (r : ℝ)*g/4 ≤ W) :
    let s := (r : ℝ)/32
    let l := g-1-z
    (s+2)*max (K+1) K+3+(h : ℝ)*(K+1) ≤ V ∧
    (s+2)*max l g+3+(h : ℝ)*l ≤ W := by
  intro s l
  have hr' : (128 : ℝ) ≤ r := by exact_mod_cast hr
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hg' : (8 : ℝ) ≤ g := by exact_mod_cast hg
  have hrK := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) K)
  have hrg := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) g)
  have hL : l ≤ g := by dsimp [l]; omega
  have hL' : (l : ℝ) ≤ g := by exact_mod_cast hL
  have hS : (s+2) ≤ (r : ℝ)/16 := by dsimp [s]; linarith only [hr']
  have hSL : (s+2)*(K+1 : ℝ) ≤ (r : ℝ)*K/8 := by
    have H := mul_le_mul hS (show (K : ℝ)+1 ≤ 2*K by linarith only [hK'])
      (by positivity) (by positivity)
    linarith only [H]
  have hHL : (h : ℝ)*(K+1 : ℝ) ≤ (r : ℝ)*K/500 := by
    have H := mul_le_mul hh (show (K : ℝ)+1 ≤ 2*K by linarith only [hK'])
      (by positivity) (by positivity)
    linarith only [H]
  constructor
  · rw [max_eq_left (Nat.le_succ _)]
    push_cast
    linarith only [hSL,hHL,hrK,hK',hV]
  · rw [max_eq_right hL]
    have H := mul_le_mul hS (le_refl (g : ℝ)) (by positivity) (by positivity)
    have H' := mul_le_mul hh hL' (by positivity) (by positivity)
    linarith only [H,H',hrg,hg',hW]

theorem rank_one_trim_budget (r t m K : ℕ) (τ : ℝ) (hτ : τ ≤ 1/100000)
    (hr : 128 ≤ r) (hrt : r ≤ 100*t) (hm : (m : ℝ) ≤ 2*(r : ℝ)*K) :
    5*τ*m ≤ ((t-1 : ℕ) : ℝ)*K := by
  have ht : 2 ≤ t := by omega
  have ht' : (t : ℝ) ≤ 2*((t-1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 2*(t-1) by omega)
  have hrt' : (r : ℝ) ≤ 100*(t : ℝ) := by exact_mod_cast hrt
  have H := mul_le_mul_of_nonneg_right hτ (show 0 ≤ 5*(m : ℝ) by positivity)
  have H' := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ 200*((t-1 : ℕ) : ℝ) by
    linarith only [ht',hrt']) (Nat.cast_nonneg (α := ℝ) K)
  linarith only [H,hm,H',mul_nonneg (Nat.cast_nonneg (α := ℝ) (t-1)) (Nat.cast_nonneg (α := ℝ) K)]

open Classical in
theorem least_label_unmarked (V U : Finset ℕ) (k l w : ℕ) (D : Finset (Finset ℕ × Finset ℕ))
    (ε : ℝ) (hU : w ∈ U) (hmin : ∀ y ∈ U, w ≤ y) (hl : 0 < l)
    (hShift : ∀ X Y, (X,Y) ∈ D → ∀ u ∈ Y, ∀ y ∈ U, y ∉ Y → u < y →
      (X,insert y (Y.erase u)) ∈ D)
    (hSize : ∀ X Y, (X,Y) ∈ D → Y.card = l)
    (hSmall : ((heavyRankMarks V U k l D ε).card : ℝ)*((l : ℝ)/U.card) ≤ 1/2) :
    w ∉ heavyRankMarks V U k l D ε := by
  intro hw
  have hwε := (mem_filter.mp hw).2
  have hAll : heavyRankMarks V U k l D ε = U := by
    apply Subset.antisymm (filter_subset _ _)
    intro y hy
    refine mem_filter.mpr ⟨hy,hwε.trans_le ?_⟩
    exact product_right_link_mono V U k l D hShift hSize w y hU hy (hmin y hy)
  rw [hAll,show (U.card : ℝ)*((l : ℝ)/U.card) = l by
    have hU' : (U.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨w,hU⟩).ne'
    field_simp] at hSmall
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast hl
  linarith only [hSmall,hL]

open Classical in
theorem product_right_tag_nonempty (V U : Finset ℕ) (k l w : ℕ)
    (hk : k ≤ V.card) (hl : l ≤ U.card) (hl₀ : 0 < l) (hw : w ∈ U) :
    ((V.powersetCard k ×ˢ U.powersetCard l).filter (fun X => w ∈ X.2)).Nonempty := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr hk
  obtain ⟨B,hB⟩ : ((U.erase w).powersetCard (l-1)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_erase_of_mem hw]; omega)
  obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
  have hb : w ∉ B := fun H => (notMem_erase _ _) (hBs H)
  exact ⟨(A,insert w B),mem_filter.mpr ⟨mem_product.mpr
    ⟨hA,mem_powersetCard.mpr ⟨insert_subset hw (hBs.trans (erase_subset _ _)),by
      rw [card_insert_of_notMem hb,hBc]; omega⟩⟩,mem_insert_self _ _⟩⟩

open Classical in
theorem central_mark_initial_error (a : Parameters) (V U M : Finset ℕ) (hM : M ⊆ U)
    (D : Family a.n) (k l w : ℕ) (s : ℝ) (hs : 0 < s) (hl : 0 < l)
    (hw : w ∈ U \ M) (hU : s*l+1 ≤ U.card) :
    let W := U \ M
    let G (X Y : Finset ℕ) : ℝ := if positionRow a.n (X ∪ Y) ∉ D then 1 else 0
    |partitionMean V U k l G - partitionMean V W k l G| ≤ (M.card : ℝ)/s ∧
    |boundaryTestMean V U k l G (.right w) - boundaryTestMean V W k l G (.right w)| ≤ (M.card : ℝ)/s := by
  classical
  intro W G
  have hwU := (mem_sdiff.mp hw).1
  have hwM := (mem_sdiff.mp hw).2
  have hU' : (0 : ℝ) < U.card := by
    linarith only [hU,mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) l)]
  have hRate : (l : ℝ)/U.card ≤ 1/s :=
    (div_le_div_iff₀ hU' hs).mpr (by linarith only [hU])
  let C (A : Finset ℕ × Finset ℕ) := positionRow a.n (A.1 ∪ A.2) ∉ D
  have H := product_mark_avoidance_error V U M hM k l C
  rw [product_deletion_event_density,product_deletion_event_density] at H
  change |partitionMean V U k l G - partitionMean V W k l G| ≤ _ at H
  constructor
  · have hB := mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg (α := ℝ) M.card)
    rw [show (M.card : ℝ)*(1/s) = (M.card : ℝ)/s by ring] at hB
    exact H.trans hB
  · have hm : M ⊆ U.erase w := fun y hy => mem_erase.mpr ⟨fun h => hwM (h ▸ hy),hM hy⟩
    have he : U.erase w \ M = W.erase w := by ext y; simp [W]; tauto
    have hu : ((U.erase w).card : ℝ)+1 = U.card := by exact_mod_cast card_erase_add_one hwU
    have hu' : (0 : ℝ) < (U.erase w).card := by
      linarith only [hU,hu,mul_pos hs (show (0 : ℝ) < l by exact_mod_cast hl)]
    have hRate' : ((l-1 : ℕ) : ℝ)/(U.erase w).card ≤ 1/s :=
      (div_le_div_iff₀ hu' hs).mpr (by
        have hL : ((l-1 : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
        linarith only [hU,hu,mul_le_mul_of_nonneg_left hL hs.le])
    let Cw (A : Finset ℕ × Finset ℕ) := positionRow a.n (A.1 ∪ insert w A.2) ∉ D
    have H' := product_mark_avoidance_error V (U.erase w) M hm k (l-1) Cw
    rw [he,product_deletion_event_density,product_deletion_event_density] at H'
    change |boundaryTestMean V U k l G (.right w) - boundaryTestMean V W k l G (.right w)| ≤ _ at H'
    have hB := mul_le_mul_of_nonneg_left hRate' (Nat.cast_nonneg (α := ℝ) M.card)
    rw [show (M.card : ℝ)*(1/s) = (M.card : ℝ)/s by ring] at hB
    exact H'.trans hB

open Classical in
theorem empty_mark_projection (V U : Finset ℕ) (k l : ℕ)
    (D : Finset (Finset ℕ × Finset ℕ)) (hD : D ⊆ V.powersetCard k ×ˢ U.powersetCard l) :
    markedProjection V U ∅ k l 0 D = D := by
  ext X
  simp only [markedProjection,sdiff_empty,Nat.sub_zero,powersetCard_zero,mem_filter,mem_singleton,
    exists_eq_left,union_empty]
  exact and_iff_right_of_imp (fun h => hD h)

end WindowRanks
