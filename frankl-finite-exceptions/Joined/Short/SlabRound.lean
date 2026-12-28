module

public import Joined.Short.SlabOne
public import Joined.Short.WidthSpread

@[expose] public section

/-! §28.3, first step: drop the negligible slab and round the other one to a multiple
of `r`. The result is a pure width whose offset is `j - Z_*` up to `o(S)`. -/

open Finset Filter Window
open scoped Topology BigOperators

namespace WindowShort

theorem initialSegment_mono {n p q : ℕ} (h : p ≤ q) : initialSegment n p ⊆ initialSegment n q := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.trans_le h⟩

/-- Centered count of a set. -/
noncomputable def centred {n : ℕ} (r : ℕ) (W X : Row n) : ℝ := ((W ∩ X).card : ℝ) - W.card / r

theorem nested_centred {n r : ℕ} {A B : Row n} (h : B ⊆ A ∨ A ⊆ B) :
    ∃ W : Row n, W ⊆ A ∪ B ∧ (W.card : ℝ) = |(A.card : ℝ) - B.card| ∧
      ∀ X, |centred r A X - centred r B X| = |centred r W X| := by
  classical
  have key {A B : Row n} (h : B ⊆ A) : ((A \ B).card : ℝ) = A.card - B.card ∧
      ∀ X, centred r A X - centred r B X = centred r (A \ B) X := by
    have h₁ : ((A \ B).card : ℝ) = A.card - B.card := by
      rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
    refine ⟨h₁, fun X => ?_⟩
    have e : (A \ B) ∩ X = (A ∩ X) \ (B ∩ X) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h₂ : (((A \ B) ∩ X).card : ℝ) = (A ∩ X).card - (B ∩ X).card := by
      rw [e, card_sdiff_of_subset (inter_subset_inter_right h),
        Nat.cast_sub (card_le_card (inter_subset_inter_right h))]
    unfold centred
    rw [h₂, h₁]; ring
  rcases h with h | h
  · refine ⟨A \ B, sdiff_subset.trans subset_union_left, ?_, fun X => by rw [(key h).2]⟩
    rw [(key h).1, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card h))]
  · refine ⟨B \ A, sdiff_subset.trans subset_union_right, ?_, fun X => by
      rw [abs_sub_comm, (key h).2]⟩
    rw [(key h).1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card h))]

theorem slabScore_eq {n r : ℕ} (I O X : Row n) :
    slabScore I O r X = centred r I X - centred r O X := by
  unfold slabScore centred
  rw [inter_comm X I, inter_comm X O]; ring

/-- Rounding the inside slab. -/
theorem round_inside {a : Parameters} (hr : 0 < a.r) {K v p : ℕ} {I O : Row a.n} (hv : v ≤ K)
    (hm : width a K ≤ a.n)
    (hI : I = initialSegment a.n (Split.pure a K).m \ initialSegment a.n p) :
    ∃ W : Row a.n, W ⊆ initialSegment a.n (Split.pure a K).m ∧
      (W.card : ℝ) = |(I.card : ℝ) - a.r * v| ∧
      ∀ X, |slabScore I O a.r X + (Split.pure a (K - v)).offset X - (Split.pure a K).offset X| ≤
        |centred a.r O X| + |centred a.r W X| := by
  have e : K - v + v = K := Nat.sub_add_cancel hv
  obtain ⟨_, h₂, h₃⟩ := pure_width_slab (a := a) (K - v) v (by rw [e]; exact hm)
  rw [e] at h₂ h₃
  set J := initialSegment a.n (Split.pure a K).m \ initialSegment a.n (Split.pure a (K - v)).m
    with hJ
  have hn : J ⊆ I ∨ I ⊆ J := by
    rw [hI, hJ]
    rcases le_total p (Split.pure a (K - v)).m with h | h
    · exact Or.inl (sdiff_subset_sdiff le_rfl (initialSegment_mono h))
    · exact Or.inr (sdiff_subset_sdiff le_rfl (initialSegment_mono h))
  obtain ⟨W, hW, hc, hx⟩ := nested_centred (r := a.r) hn
  refine ⟨W, hW.trans (union_subset (by rw [hI]; exact sdiff_subset) h₂), ?_, fun X => ?_⟩
  · rw [hc, h₃]; push_cast; rfl
  · have ho := offset_add_slab a (K - v) v X
    dsimp only at ho
    rw [e, ← hJ] at ho
    have ho' : ((Split.pure a K).offset X : ℝ) - (Split.pure a (K - v)).offset X =
        (J ∩ X).card - v := by exact_mod_cast ho
    have hr' : (a.r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hJc : centred a.r J X = (J ∩ X).card - v := by
      unfold centred; rw [h₃]; push_cast; field_simp
    rw [slabScore_eq, ← hx X, hJc, ← ho']
    refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans_eq (add_comm _ _))
    congr 1; ring

/-- Rounding the outside slab. -/
theorem round_outside {a : Parameters} (hr : 0 < a.r) {K v p : ℕ} {I O : Row a.n}
    (hm : width a (K + v) ≤ a.n)
    (hO : O = initialSegment a.n p \ initialSegment a.n (Split.pure a K).m) :
    ∃ W : Row a.n, W ⊆ (initialSegment a.n (Split.pure a K).m)ᶜ ∧
      (W.card : ℝ) = |(O.card : ℝ) - a.r * v| ∧
      ∀ X, |slabScore I O a.r X + (Split.pure a (K + v)).offset X - (Split.pure a K).offset X| ≤
        |centred a.r I X| + |centred a.r W X| := by
  obtain ⟨h₁, _, h₃⟩ := pure_width_slab (a := a) K v hm
  set J := initialSegment a.n (Split.pure a (K + v)).m \ initialSegment a.n (Split.pure a K).m
    with hJ
  have hn : J ⊆ O ∨ O ⊆ J := by
    rw [hO, hJ]
    rcases le_total (Split.pure a (K + v)).m p with h | h
    · exact Or.inl (sdiff_subset_sdiff (initialSegment_mono h) le_rfl)
    · exact Or.inr (sdiff_subset_sdiff (initialSegment_mono h) le_rfl)
  obtain ⟨W, hW, hc, hx⟩ := nested_centred (r := a.r) hn
  refine ⟨W, hW.trans (union_subset (by
    rw [hO]; exact fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) h₁), ?_, fun X => ?_⟩
  · rw [hc, h₃]; push_cast; rfl
  · have ho := offset_add_slab a K v X
    dsimp only at ho
    rw [← hJ] at ho
    have ho' : ((Split.pure a (K + v)).offset X : ℝ) - (Split.pure a K).offset X =
        (J ∩ X).card - v := by exact_mod_cast ho
    have hr' : (a.r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hJc : centred a.r J X = (J ∩ X).card - v := by
      unfold centred; rw [h₃]; push_cast; field_simp
    rw [slabScore_eq, ← hx X, hJc, ← ho']
    refine le_trans (le_of_eq ?_) (abs_sub _ _)
    congr 1; ring

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ}

/-- Small sets have a small centred count at every central rank. -/
theorem small_set_density (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    {τ B κ : ℝ} (hτ : 0 < τ) (hB : 0 < B) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∀ᶠ i in atTop, ∀ W : Row (s.params i).n,
      (W ⊆ initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m ∨
        W ⊆ (initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m)ᶜ) →
      (W.card : ℝ) ≤ κ * (s.params i).r * (S i)^2 → ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
      density ((Split.pure (s.params i) (K i)).rank j)
        (fun X => τ * S i ≤ |centred (s.params i).r W X|) ≤ 12 * κ / τ^2 := by
  classical
  filter_upwards [hS, hP, hs.2.1.eventually_ge_atTop 1,
    slab_scales hs hc₁ hP hA hS hSH (τ := τ / 2) (B := B) (G := B + 2) (by positivity) hB
      (by linarith)] with i hS hPi hr hsc W hW hc j hj
  let b := Split.pure (s.params i) (K i)
  let r : ℝ := (s.params i).r
  let T := S i
  obtain ⟨hm₀, hN₀, hGK, hGg, _, _, _, _, hmean⟩ := hsc
  change (B + 2) * T^2 ≤ (b.K : ℝ) at hGK
  change (B + 2) * T^2 ≤ (b.g : ℝ) at hGg
  change 1 ≤ T at hS
  change |(j : ℝ)| ≤ B * T at hj
  change (W.card : ℝ) ≤ κ * r * T^2 at hc
  have hT₀ : 0 < T := by linarith
  have hTT : T ≤ T^2 := by nlinarith
  have hr₀ : 0 < r := by change (0 : ℝ) < ((s.params i).r : ℝ); exact_mod_cast hr
  have hBT : B * T + 2 ≤ (B + 2) * T^2 := by nlinarith
  have hWr : (W.card : ℝ) / r ≤ κ * T^2 := by rw [div_le_iff₀ hr₀]; linarith
  have hWG : (W.card : ℝ) ≤ (B + 2) * r * T^2 := by
    refine hc.trans ?_
    have : 0 ≤ r * T^2 := by positivity
    nlinarith
  obtain ⟨j₁, j₂⟩ := abs_le.mp hj
  have hfin (μ : ℝ) (h₁ : |μ - W.card / r| ≤ τ / 2 * T) (h₂ : μ ≤ 3 * (W.card / r))
      (h₃ : (∑ X ∈ b.rank j, (((W ∩ X).card : ℝ) - μ)^2) ≤ (b.rank j).card * μ) :
      density (b.rank j) (fun X => τ * T ≤ |centred (s.params i).r W X|) ≤ 12 * κ / τ^2 := by
    refine (slab_density (R := τ * T) (by positivity) (by linarith) h₂ (by positivity) h₃).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hWr (show 0 ≤ 12 * τ^2 by positivity)
    nlinarith
  by_cases hne : (b.rank j).Nonempty
  swap
  · have : b.rank j = ∅ := not_nonempty_iff_eq_empty.mp hne
    change density (b.rank j) _ ≤ _
    rw [this]; unfold density
    simp only [filter_empty, card_empty, Nat.cast_zero, div_zero]
    positivity
  obtain ⟨k, l, hd, hk, hl, hkm, hlN⟩ := rank_population_parameters b hPi.1 hPi.2.le hne
  have hkR : (k : ℝ) = b.K + j := by
    have : ((k : ℤ) : ℝ) = ((b.K + j : ℤ) : ℝ) := by rw [← hk]; push_cast; ring
    push_cast at this; exact this
  have hlR : (l : ℝ) = b.g - j := by
    have : ((l : ℤ) : ℝ) = ((b.g - j : ℤ) : ℝ) := by rw [hl]
    push_cast at this; exact this
  have cP : (initialSegment (s.params i).n b.m).card = b.m := card_initialSegment hPi.2.le
  have cQ : ((initialSegment (s.params i).n b.m)ᶜ).card = b.N := by
    rw [card_compl, Fintype.card_fin, cP]; rfl
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hmean W.card (Nat.cast_nonneg _) hWG (-(j : ℝ)) (by rwa [abs_neg])
  rcases hW with hW | hW
  · refine hfin ((W.card : ℝ) * k / b.m) ?_ ?_ ?_
    · rw [hkR]; rw [sub_neg_eq_add] at g₁; exact g₁
    · rw [hkR]; rw [sub_neg_eq_add] at g₃; exact g₃
    · have h := rank_slab_variance_inside b hd hW
        (by exact_mod_cast (show (2 : ℝ) ≤ k by rw [hkR]; linarith)) (by rw [cP]; exact hkm)
      dsimp only at h
      rwa [cP, hk] at h
  · refine hfin ((W.card : ℝ) * l / b.N) ?_ ?_ ?_
    · rw [hlR]; rw [← sub_eq_add_neg] at g₂; exact g₂
    · rw [hlR]; rw [← sub_eq_add_neg] at g₄; exact g₄
    · have h := rank_slab_variance_outside b hd hW
        (by exact_mod_cast (show (2 : ℝ) ≤ l by rw [hlR]; linarith)) (by rw [cQ]; exact hlN)
      dsimp only at h
      rwa [cQ, hk] at h

end WindowShort
