module

public import Joined.EntropyDistinct

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- The cost of two distinct draws with identical marginals is at least twice
the cost of one draw, with both costs taken against the corresponding uniform law. -/
theorem entropy_distinct_pair_cost {α : Type*} [DecidableEq α] (S : Finset α)
    (hsize : 2 ≤ S.card) (μ : α × α → ℝ) (π : α → ℝ)
    (hπ : ∀ x ∈ S, 0 ≤ π x) (hπsum : ∑ x ∈ S, π x = 1)
    (hμ : ∀ x ∈ (S ×ˢ S).filter (fun x => x.1 ≠ x.2), 0 ≤ μ x)
    (hμsum : ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 ≠ x.2), μ x = 1)
    (hmarg₁ : ∀ x ∈ S,
      (∑ z ∈ ((S ×ˢ S).filter (fun z => z.1 ≠ z.2)).filter (fun z => z.1 = x), μ z) = π x)
    (hmarg₂ : ∀ y ∈ S,
      (∑ z ∈ ((S ×ˢ S).filter (fun z => z.1 ≠ z.2)).filter (fun z => z.2 = y), μ z) = π y) :
    2 * (∑ x ∈ S, π x * Real.log (π x * S.card)) ≤
      ∑ z ∈ (S ×ˢ S).filter (fun z => z.1 ≠ z.2),
        μ z * Real.log (μ z * ((S ×ˢ S).filter (fun z => z.1 ≠ z.2)).card) := by
  classical
  let D := (S ×ˢ S).filter (fun z => z.1 ≠ z.2)
  let N : ℝ := S.card
  have hN₂ : 2 ≤ N := by dsimp [N]; exact_mod_cast hsize
  have hN : 0 < N := by linarith
  have hN₁ : 0 < N - 1 := by linarith
  have hs (z : α × α) (hz : z ∈ D) : z.1 ∈ S ∧ z.2 ∈ S :=
    mem_product.mp (mem_filter.mp hz).1
  have hpos (z : α × α) (hz : z ∈ D) (hp : 0 < μ z) : 0 < π z.1 ∧ 0 < π z.2 := by
    have h1 := single_le_sum (f := μ) (s := D.filter fun w => w.1 = z.1)
      (fun w hw => hμ w (mem_filter.mp hw).1) (mem_filter.mpr ⟨hz, rfl⟩)
    have h2 := single_le_sum (f := μ) (s := D.filter fun w => w.2 = z.2)
      (fun w hw => hμ w (mem_filter.mp hw).1) (mem_filter.mpr ⟨hz, rfl⟩)
    rw [hmarg₁ _ (hs z hz).1] at h1
    rw [hmarg₂ _ (hs z hz).2] at h2
    exact ⟨hp.trans_le h1, hp.trans_le h2⟩
  have hmi := entropy_distinct_pair S hsize μ π hπ hπsum hμ hμsum
    (fun z hz hp => mul_pos (hpos z hz hp).1 (hpos z hz hp).2)
  have hcard : (D.card : ℝ) = N * (N - 1) := by
    have h := sum_filter_add_sum_filter_not (s := S ×ˢ S)
      (p := fun z => z.1 = z.2) (f := fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul] at h
    have hdiag : ((S ×ˢ S).filter (fun z => z.1 = z.2)).card = S.card := by
      let e : α ↪ α × α := ⟨fun x => (x,x), fun _ _ h => congrArg Prod.fst h⟩
      suffices (S ×ˢ S).filter (fun z => z.1 = z.2) = S.map e by rw [this, card_map]
      ext z
      rcases z with ⟨x,y⟩
      constructor
      · intro hz
        obtain ⟨hxy, he⟩ := mem_filter.mp hz
        change x = y at he
        subst y
        exact mem_map.mpr ⟨x, (mem_product.mp hxy).1, rfl⟩
      · rintro hz
        obtain ⟨x, hx, he⟩ := mem_map.mp hz
        change (x,x) = (_,_) at he
        cases he
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, rfl⟩
    rw [hdiag] at h
    change N + (D.card : ℝ) = N * N at h
    linarith
  have hf₁ : (∑ z ∈ D, μ z * Real.log (π z.1 * N)) =
      ∑ x ∈ S, π x * Real.log (π x * N) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := S) (fun z hz => (hs z hz).1)]
    apply sum_congr rfl
    intro x hx
    calc
      _ = ∑ z ∈ D.filter (fun z => z.1 = x), μ z * Real.log (π x * N) :=
        sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
      _ = _ := by rw [← sum_mul, hmarg₁ x hx]
  have hf₂ : (∑ z ∈ D, μ z * Real.log (π z.2 * N)) =
      ∑ x ∈ S, π x * Real.log (π x * N) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := S) (fun z hz => (hs z hz).2)]
    apply sum_congr rfl
    intro x hx
    calc
      _ = ∑ z ∈ D.filter (fun z => z.2 = x), μ z * Real.log (π x * N) :=
        sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
      _ = _ := by rw [← sum_mul, hmarg₂ x hx]
  have he (z : α × α) (hz : z ∈ D) :
      μ z * Real.log (μ z * D.card) =
        μ z * Real.log (μ z / (π z.1 * π z.2)) +
        μ z * Real.log (π z.1 * N) + μ z * Real.log (π z.2 * N) -
        μ z * Real.log (N / (N - 1)) := by
    rcases (hμ z hz).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨h₁,h₂⟩ := hpos z hz h
    rw [hcard, Real.log_mul h.ne' (mul_pos hN hN₁).ne', Real.log_mul hN.ne' hN₁.ne',
      Real.log_div h.ne' (mul_pos h₁ h₂).ne', Real.log_mul h₁.ne' h₂.ne',
      Real.log_mul h₁.ne' hN.ne', Real.log_mul h₂.ne' hN.ne',
      Real.log_div hN.ne' hN₁.ne']
    ring
  change _ ≤ ∑ z ∈ D, μ z * Real.log (μ z * D.card)
  rw [sum_congr rfl he, sum_sub_distrib, sum_add_distrib, sum_add_distrib, hf₁, hf₂, ← sum_mul]
  change ∑ z ∈ D, μ z = 1 at hμsum
  rw [hμsum, one_mul]
  change Real.log (N / (N - 1)) ≤
    ∑ z ∈ D, μ z * Real.log (μ z / (π z.1 * π z.2)) at hmi
  linarith

end WindowCompare
