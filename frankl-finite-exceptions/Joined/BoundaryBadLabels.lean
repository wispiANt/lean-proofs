module

public import Joined.PartLinkAverages
public import Joined.RankWindowNumerics

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

/-- The outside labels with acceptance link strictly below κ. -/
noncomputable def badOutside {a : Parameters} (v : Split a) (D : Family a.n) (κ : ℝ) :
    Row a.n := (initialSegment a.n v.m)ᶜ.filter fun x => rankLink v D 0 x < κ

/-- Shiftedness makes the low-link labels exactly the first b outside
labels, including the cases of zero or all outside labels. -/
theorem bad_outside_initial_segment {a : Parameters} (v : Split a) (D : Family a.n)
    (hD : Shifted D) (hm : v.m ≤ a.n) (κ : ℝ) :
    let B := badOutside v D κ
    B = initialSegment a.n (v.m + B.card) \ initialSegment a.n v.m := by
  let B := badOutside v D κ
  let I := initialSegment a.n v.m
  let N := a.n - v.m
  have hI : I.card = v.m := card_initialSegment hm
  have hB : B ⊆ Iᶜ := filter_subset _ _
  have hcard : B.card ≤ N := by
    have hh := card_le_card hB
    rw [card_compl, Fintype.card_fin, hI] at hh
    exact hh
  have hab : v.m + B.card ≤ a.n := by unfold N at hcard; omega
  have hsub : B ⊆ initialSegment a.n (v.m + B.card) \ I := by
    intro y hy
    have hy' := mem_filter.mp hy
    have hyI : y ∉ I := mem_compl.mp hy'.1
    have hyv : v.m ≤ y.val := by
      have hh : ¬ y.val < v.m := by simpa [I, mem_initialSegment] using hyI
      omega
    have hyseg := show y.val + 1 ≤ a.n by have := y.isLt; omega
    let S := initialSegment a.n (y.val + 1) \ I
    have hSy : S ⊆ B := by
      intro x hx
      obtain ⟨hxY, hxI⟩ := mem_sdiff.mp hx
      have hxy : x ≤ y := by
        have hh : x.val < y.val + 1 := mem_initialSegment.mp hxY
        exact Fin.le_def.mpr (by omega)
      have hsame : x.val < v.m ↔ y.val < v.m := by
        have hxv : ¬ x.val < v.m := by simpa [I, mem_initialSegment] using hxI
        exact iff_of_false hxv (by omega)
      exact mem_filter.mpr ⟨mem_compl.mpr hxI,
        (rankLink_mono v D hD 0 hxy hsame).trans_lt hy'.2⟩
    have hcardS := card_le_card hSy
    have hIs : I ⊆ initialSegment a.n (y.val + 1) := by
      intro x hx
      have hx' : x.val < v.m := mem_initialSegment.mp hx
      exact mem_initialSegment.mpr (by omega)
    rw [card_sdiff_of_subset hIs, card_initialSegment hyseg, hI] at hcardS
    exact mem_sdiff.mpr ⟨mem_initialSegment.mpr (by omega), hyI⟩
  change B = initialSegment a.n (v.m + B.card) \ I
  apply eq_of_subset_of_card_le hsub
  rw [card_sdiff_of_subset (by
    intro x hx
    exact mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le (Nat.le_add_right _ _))),
    card_initialSegment hab, hI]
  omega

/-- The number of low-link outside labels is o(r) in the pure
dense-boundary setting. -/
theorem bad_outside_count_small (c₁ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hp : Tendsto (fun i => (Split.pure (s.params i) (K i)).p (s.family i) 0) atTop (𝓝 1))
    (κ : ℝ) (hκ : κ ≤ 1 / 2) :
    LittleO (fun i => ((badOutside (Split.pure (s.params i) (K i)) (s.family i) κ).card : ℝ))
      (fun i => (s.params i).r) := by
  intro ε hε
  have hClose := (tendsto_order.mp hp).1 (1 - min (ε / 8) (1 / 8))
    (by have hh : 0 < min (ε / 8) (1 / 8 : ℝ) := lt_min (by positivity) (by norm_num); linarith)
  have hzero : LittleO (fun _i : ℕ => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro u hu
    exact Eventually.of_forall (fun i => by simp [mul_nonneg hu.le])
  filter_upwards [rank_window_numbers c₁ hc₁ s K (fun _ => 0) h hzero, h.1, hClose] with i H Hbase HC
  let a := s.params i
  let v := Split.pure a (K i)
  let B := badOutside v (s.family i) κ
  change RankWindowNumbers v (min 1 c₁) at H
  change |(B.card : ℝ)| ≤ ε * |(a.r : ℝ)|
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  change 1 - min (ε / 8) (1 / 8) < v.p (s.family i) 0 at HC
  have h₁ : 1 - v.p (s.family i) 0 ≤ 1 / 8 := by linarith only [HC, min_le_right (ε / 8) (1 / 8 : ℝ)]
  have h₂ : 1 - v.p (s.family i) 0 ≤ ε / 8 := by linarith only [HC, min_le_left (ε / 8) (1 / 8 : ℝ)]
  have hK : (v.K : ℝ) ≤ v.m := by linarith only [H.inside_gap, Nat.cast_nonneg (α := ℝ) v.K]
  have hG : (v.g : ℝ) ≤ v.N := by linarith only [H.outside_gap, Nat.cast_nonneg (α := ℝ) v.g]
  have hg : 0 < v.g := by have : 8 ≤ v.g := H.g_large; omega
  have hn : (0 : ℝ) < v.N := (by exact_mod_cast hg : (0 : ℝ) < v.g).trans_le hG
  have hr : (0 : ℝ) < a.r := by exact_mod_cast Hbase.1.1.trans_lt' (by decide : 0 < 3)
  have hNat : a.n ≤ a.r * a.d := by
    have ht := Hbase.2.2.1
    unfold Parameters.u at ht
    exact_mod_cast sub_nonneg.mp ht
  have he : a.r * a.d = a.r * K i + a.r * v.g := by
    have hcount : K i ≤ a.d := H.count_le
    change a.r * a.d = a.r * K i + a.r * (a.d - K i)
    rw [← Nat.mul_add, Nat.add_sub_of_le hcount]
  have hNrg : (v.N : ℝ) ≤ (a.r : ℝ) * v.g := by
    exact_mod_cast (show v.N ≤ a.r * v.g by
      change a.n - width a (K i) ≤ _
      unfold width
      omega)
  have hrate : 1 / (a.r : ℝ) ≤ (v.g : ℝ) / v.N :=
    (div_le_div_iff₀ hr hn).mpr (by linarith only [hNrg])
  have hbad : (v.g : ℝ) / v.N * B.card ≤ 8 * (1 - v.p (s.family i) 0) :=
    rank_bad_outside_links v (s.family i) H.width_le H.count_le
      (by exact_mod_cast hK) (by exact_mod_cast hG) hg κ hκ h₁
  apply (div_le_iff₀ hr).mp
  rw [div_eq_inv_mul, ← one_div]
  exact ((mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)).trans hbad).trans
    (by linarith only [h₂])

end WindowRanks
