module

public import Joined.Crossing

@[expose] public section

open Finset

namespace WindowRanks

def reversePositions (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun x => M - 1 - x)

theorem reversePositions_subset {M : ℕ} {S : Finset ℕ} (hS : S ⊆ range M) :
    reversePositions M S ⊆ range M := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  rw [mem_range] at *
  have := mem_range.mp (hS hx)
  omega

private theorem reversePositions_inj {M : ℕ} {S : Finset ℕ} (hS : S ⊆ range M) :
    Set.InjOn (fun x : ℕ => M - 1 - x) S := by
  intro x hx y hy he
  have hx' := mem_range.mp (hS hx)
  have hy' := mem_range.mp (hS hy)
  change M - 1 - x = M - 1 - y at he
  omega

theorem reversePositions_card {M : ℕ} {S : Finset ℕ} (hS : S ⊆ range M) :
    (reversePositions M S).card = S.card := by
  exact card_image_of_injOn (reversePositions_inj hS)

theorem reversePositions_involutive {M : ℕ} {S : Finset ℕ} (hS : S ⊆ range M) :
    reversePositions M (reversePositions M S) = S := by
  unfold reversePositions
  rw [image_image]
  calc
    _ = S.image id := by
      apply image_congr
      intro x hx
      have hx' := mem_range.mp (hS hx)
      dsimp
      omega
    _ = S := image_id

/-- The count in the first v moves of the reversed path is the original
endpoint count minus the count at time M-v. -/
theorem reverse_prefix_count {M v : ℕ} (hv : v ≤ M) {S : Finset ℕ}
    (hS : S ⊆ range M) :
    (reversePositions M S ∩ range v).card = S.card - (S ∩ range (M - v)).card := by
  let T := S \ range (M - v)
  have hT : T ⊆ range M := fun _ hx => hS (mem_sdiff.mp hx).1
  have heq : reversePositions M S ∩ range v = reversePositions M T := by
    ext y
    simp only [reversePositions, mem_inter, mem_image, T, mem_sdiff, mem_range]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hx' := mem_range.mp (hS hx)
      exact ⟨x, ⟨hx, by omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
      have hx' := mem_range.mp (hS hx)
      exact ⟨⟨x, hx, rfl⟩, by omega⟩
  rw [heq, reversePositions_card hT, show T = S \ range (M - v) from rfl,
    card_sdiff, inter_comm]

open Classical in
/-- Late crossings in the original order include the terminal endpoint. -/
noncomputable def originalLateHits (M x : ℕ) (crosses : ℕ → ℕ → Prop) :
    Finset (Finset ℕ) :=
  (powersetCard x (range M)).filter fun S =>
    ∃ y ∈ Icc (M / 2 + 1) M, crosses y (S ∩ range y).card

theorem mem_originalLateHits {M x : ℕ} {P : ℕ → ℕ → Prop} {S : Finset ℕ} :
    S ∈ originalLateHits M x P ↔ S ∈ powersetCard x (range M) ∧
      ∃ y ∈ Icc (M / 2 + 1) M, P y (S ∩ range y).card := by
  classical
  simp only [originalLateHits, mem_filter]

open WindowSlices.Prefix in
/-- A late original crossing gives a crossing in the first half of the
reversed path, with exactly the same original Bernoulli weight. -/
theorem original_late_crossing_atom {M x : ℕ} (hM : 0 < M) (hx : x ≤ M)
    (rate tilt slack slope : ℝ) (hrate : rate ∈ Set.Icc 0 1)
    (hslope : bernoulliLogMGF rate tilt ≤ slope) {atom : ℝ} (hatom : 0 ≤ atom)
    (hbound : ∀ y k : ℕ, y ≤ M / 2 →
      ((M - y).choose k : ℝ) * (tiltedRate rate tilt)^k *
        (1 - tiltedRate rate tilt)^(M - y - k) ≤ atom) :
    ((originalLateHits M x (fun y c =>
      tilt * ((x : ℝ) - rate * M) + (y : ℝ) * slope - slack ≤
        tilt * ((c : ℝ) - rate * y))).card : ℝ) *
      rate^x * (1 - rate)^(M - x) ≤
        atom * Real.exp (-tilt * ((x : ℝ) - rate * M) + slack) := by
  classical
  let P (y c : ℕ) := tilt * ((x : ℝ) - rate * M) + (y : ℝ) * slope - slack ≤
    tilt * ((c : ℝ) - rate * y)
  let Q (v c : ℕ) := v ≤ M / 2 ∧
    (M - (v : ℝ)) * slope - slack ≤ -tilt * ((c : ℝ) - rate * v)
  have hmap (S : Finset ℕ) (hS : S ∈ originalLateHits M x P) :
      reversePositions M S ∈ hits M Q 0 0 x := by
    obtain ⟨hsm, y, hy, hpass⟩ := mem_originalLateHits.mp hS
    obtain ⟨hs, hcard⟩ := mem_powersetCard.mp hsm
    have ⟨hlo, hhi⟩ := mem_Icc.mp hy
    let v := M - y
    have hvr : v ≤ M / 2 := by omega
    have hI (z : ℕ) : Ico 0 z = range z := by ext k; simp
    refine mem_hits.mpr ⟨?_, v, mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
    · rw [hI]
      exact mem_powersetCard.mpr ⟨reversePositions_subset hs, (reversePositions_card hs).trans hcard⟩
    · rw [hI, Nat.zero_add, reverse_prefix_count (by omega) hs,
        show M - v = y by omega, hcard]
      refine ⟨hvr, ?_⟩
      have hc : (S ∩ range y).card ≤ x := hcard ▸ card_le_card inter_subset_left
      have hvCast : (v : ℝ) = M - (y : ℝ) := Nat.cast_sub hhi
      rw [Nat.cast_sub hc, hvCast]
      change tilt * ((x : ℝ) - rate * M) + (y : ℝ) * slope - slack ≤
        tilt * (((S ∩ range y).card : ℝ) - rate * y) at hpass
      linarith only [hpass]
  have hcard : (originalLateHits M x P).card ≤ (hits M Q 0 0 x).card := by
    apply card_le_card_of_injOn (reversePositions M)
    · exact hmap
    · intro S hS T hT he
      have hs := (mem_powersetCard.mp (mem_originalLateHits.mp hS).1).1
      have ht := (mem_powersetCard.mp (mem_originalLateHits.mp hT).1).1
      simpa only [reversePositions_involutive hs, reversePositions_involutive ht]
        using congrArg (reversePositions M) he
  have hbound' := late_crossing_atom hM hx rate tilt slack slope hrate hslope hatom hbound
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hrate.1 _))
    (pow_nonneg (sub_nonneg.mpr hrate.2) _)).trans hbound'

open Classical in
/-- Crossing event in the original order, with the endpoint included. -/
noncomputable def endpointHits (M x : ℕ) (crosses : ℕ → ℕ → Prop) :
    Finset (Finset ℕ) :=
  (powersetCard x (range M)).filter fun S =>
    ∃ y ∈ Icc 0 M, crosses y (S ∩ range y).card

theorem mem_endpointHits {M x : ℕ} {P : ℕ → ℕ → Prop} {S : Finset ℕ} :
    S ∈ endpointHits M x P ↔ S ∈ powersetCard x (range M) ∧
      ∃ y ∈ Icc 0 M, P y (S ∩ range y).card := by
  classical
  simp only [endpointHits, mem_filter]

open WindowSlices.Prefix in
/-- The two halves of the original crossing event have a combined
endpoint-atom bound. The early and tilted late atoms may be bounded
separately. -/
theorem original_crossing_atom {M x : ℕ} (hM : 0 < M) (hx : x ≤ M)
    (rate tilt slack slope : ℝ) (hrate : rate ∈ Set.Icc 0 1)
    (hslope : bernoulliLogMGF rate tilt ≤ slope)
    {atomEarly atomLate : ℝ} (hEarly : 0 ≤ atomEarly) (hLate : 0 ≤ atomLate)
    (hBoundEarly : ∀ y k : ℕ, y ≤ M / 2 →
      ((M - y).choose k : ℝ) * rate^k * (1 - rate)^(M - y - k) ≤ atomEarly)
    (hBoundLate : ∀ y k : ℕ, y ≤ M / 2 →
      ((M - y).choose k : ℝ) * (tiltedRate rate tilt)^k *
        (1 - tiltedRate rate tilt)^(M - y - k) ≤ atomLate) :
    ((endpointHits M x (fun y c =>
      tilt * ((x : ℝ) - rate * M) + (y : ℝ) * slope - slack ≤
        tilt * ((c : ℝ) - rate * y))).card : ℝ) *
      rate^x * (1 - rate)^(M - x) ≤
      (atomEarly + atomLate) * Real.exp (-tilt * ((x : ℝ) - rate * M) + slack) := by
  classical
  let level := tilt * ((x : ℝ) - rate * M) - slack
  let P (y c : ℕ) := tilt * ((x : ℝ) - rate * M) + (y : ℝ) * slope - slack ≤
    tilt * ((c : ℝ) - rate * y)
  let early := hits M (fun y c => y ≤ M / 2 ∧
    level + slope * y ≤ tilt * ((c : ℝ) - rate * y)) 0 0 x
  let late := originalLateHits M x P
  have hI (y : ℕ) : Ico 0 y = range y := by ext k; simp
  have hsub : endpointHits M x P ⊆ early ∪ late := by
    intro S hS
    obtain ⟨hs, y, hy, hpass⟩ := mem_endpointHits.mp hS
    by_cases he : y ≤ M / 2
    · apply mem_union_left
      refine mem_hits.mpr ⟨by rwa [hI], y, mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, he, ?_⟩
      rw [hI, Nat.zero_add]
      unfold P at hpass
      unfold level
      linarith only [hpass]
    · apply mem_union_right
      exact mem_originalLateHits.mpr ⟨hs, y, mem_Icc.mpr ⟨by omega, (mem_Icc.mp hy).2⟩, hpass⟩
  have hEarly' := early_crossing_atom (x := x) hM rate tilt level slope hrate hslope hEarly hBoundEarly
  have hLate' := original_late_crossing_atom hM hx rate tilt slack slope hrate hslope hLate hBoundLate
  have hcount : ((endpointHits M x P).card : ℝ) ≤ (early.card : ℝ) + late.card :=
    by exact_mod_cast (card_le_card hsub |>.trans (card_union_le _ _))
  calc
    _ ≤ (↑early.card + ↑late.card : ℝ) * rate^x * (1 - rate)^(M - x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcount (pow_nonneg hrate.1 _))
        (pow_nonneg (sub_nonneg.mpr hrate.2) _)
    _ = (↑early.card : ℝ) * rate^x * (1 - rate)^(M - x) +
        (↑late.card : ℝ) * rate^x * (1 - rate)^(M - x) := by ring
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add ?_ hLate'
      have hLevel : -level = -tilt * ((x : ℝ) - rate * M) + slack := by
        unfold level
        ring
      rw [hLevel] at hEarly'
      exact hEarly'

end WindowRanks
