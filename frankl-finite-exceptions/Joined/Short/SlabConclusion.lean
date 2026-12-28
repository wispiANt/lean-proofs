module

public import Joined.Short.SlabRound
public import Joined.Short.WidthConclusion

@[expose] public section

/-! §28.2-28.3: a family described by two end slabs near the cut is a block. -/

open Finset Filter Window
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {I O : (i : ℕ) → Row (s.params i).n}

/-- The nearest integer, in the form needed: both for growing and for bounded `S`. -/
theorem rounding_close {x y T κ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hT : 1 ≤ T) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hyκ : y ≤ κ / 2 * T^2)
    (h : T ≤ 1 / κ → ∃ k : ℤ, |x - y - k| ≤ κ / 2) :
    |x - (round x).toNat| ≤ κ * T^2 ∧ ((round x).toNat : ℝ) ≤ x + 1 / 2 := by
  have h₀ : 0 ≤ round x := by
    rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
  have e : ((round x).toNat : ℝ) = round x := by exact_mod_cast Int.toNat_of_nonneg h₀
  have hh := abs_sub_round x
  rw [e]
  refine ⟨?_, by linarith [(abs_le.mp hh).1]⟩
  rcases le_total T (1 / κ) with hT' | hT'
  · obtain ⟨k, hk⟩ := h hT'
    refine (round_le x k).trans ?_
    have h₁ : |x - k| ≤ |x - y - k| + y := by
      have := abs_add_le (x - y - k) y
      rw [abs_of_nonneg hy] at this
      rwa [show x - y - k + y = x - k by ring] at this
    have h₂ : κ / 2 ≤ κ / 2 * T^2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    linarith
  · have h₁ : 1 ≤ κ * T := by rwa [div_le_iff₀ hκ, mul_comm] at hT'
    have h₂ : κ * T ≤ κ * T^2 := mul_le_mul_of_nonneg_left (by nlinarith) hκ.le
    linarith

/-- The rounded width. -/
noncomputable def roundedWidth (s : Sequence) (K : ℕ → ℕ) (I O : (i : ℕ) → Row (s.params i).n)
    (i : ℕ) : ℕ :=
  if (O i).card ≤ (I i).card then K i - (round (((I i).card : ℝ) / (s.params i).r)).toNat
  else K i + (round (((O i).card : ℝ) / (s.params i).r)).toNat

set_option maxHeartbeats 1000000 in
/-- At the rounded width the offset is `j - Z_*` up to `o(S)`. -/
theorem slab_rounding (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : SlabTest s K S I O) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let b' := Split.pure (s.params i) (roundedWidth s K I O i)
      (roundedWidth s K I O i ≤ (s.params i).d ∧
        width (s.params i) (roundedWidth s K I O i) < (s.params i).n) ∧
      |(roundedWidth s K I O i : ℝ) - K i| ≤ C * (S i)^2 ∧
      ∀ j : ℤ, |(j : ℝ)| ≤ B * S i → density (b.rank j) (fun X => τ * S i ≤
        |slabScore (I i) (O i) (s.params i).r X + b'.offset X - j|) ≤ τ := by
  classical
  obtain ⟨C, hC, hsize⟩ := h.size
  refine ⟨C + 1, by linarith, fun τ hτ B hB => ?_⟩
  let κ := min 1 (τ^3 / 96)
  have hκ : 0 < κ := by positivity
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκτ : 12 * κ / (τ / 2)^2 ≤ τ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : κ ≤ τ^3 / 96 := min_le_right _ _
    nlinarith
  filter_upwards [hS, h.inside, h.outside, hsize, hP, hs.2.1.eventually_ge_atTop 1,
    one_slab_negligible hs hc₁ hP hA hS hSH h (κ := κ / 2) (by positivity) (by linarith),
    h.integral (1 / κ) (κ / 2) (by positivity),
    small_set_density hs hc₁ hP hA hS hSH (τ := τ / 2) (B := B) (by positivity) hB hκ hκ₁,
    slab_scales hs hc₁ hP hA hS hSH (τ := 1) (G := 4 * (C + 1)) (B := 1) one_pos one_pos
      (by linarith)] with i hS hI hO hsize hPi hr hone hint hsmall hsc
  let a := s.params i
  let r : ℝ := (s.params i).r
  let T := S i
  obtain ⟨p, hI⟩ := hI
  obtain ⟨p', hO⟩ := hO
  obtain ⟨_, _, hGK, hGg, _, hgN, _, hGN, _⟩ := hsc
  change 4 * (C + 1) * T^2 ≤ (K i : ℝ) at hGK
  change 4 * (C + 1) * T^2 ≤ ((Split.pure a (K i)).g : ℝ) at hGg
  change 4 * (C + 1) * r * T^2 ≤ ((Split.pure a (K i)).N : ℝ) at hGN
  change 1 ≤ T at hS
  have hT2 : 1 ≤ T^2 := by nlinarith
  have hr₀ : 0 < r := by change (0 : ℝ) < ((s.params i).r : ℝ); exact_mod_cast hr
  set x : ℝ := ((I i).card : ℝ) / r with hx
  set y : ℝ := ((O i).card : ℝ) / r with hy
  have hx₀ : 0 ≤ x := by positivity
  have hy₀ : 0 ≤ y := by positivity
  have hxr : ((I i).card : ℝ) = r * x := by rw [hx, mul_div_cancel₀ _ hr₀.ne']
  have hyr : ((O i).card : ℝ) = r * y := by rw [hy, mul_div_cancel₀ _ hr₀.ne']
  have hxy : x + y ≤ C * T^2 := by
    rw [hx, hy, ← add_div, div_le_iff₀ hr₀]
    change ((I i).card : ℝ) + (O i).card ≤ C * r * T^2 at hsize
    linarith
  have hθ : (((I i).card : ℝ) - (O i).card) / (s.params i).r = x - y := sub_div _ _ _
  rw [hθ] at hint
  have small (z : ℝ) (hz : 0 ≤ z) (hz' : r * z ≤ κ / 2 * r * T^2) : z ≤ κ / 2 * T^2 := by
    have : r * z ≤ r * (κ / 2 * T^2) := by linarith
    exact le_of_mul_le_mul_left this hr₀
  have finish (b' : Split a) (W V : Row a.n) (hW : W ⊆ initialSegment a.n (Split.pure a (K i)).m ∨
        W ⊆ (initialSegment a.n (Split.pure a (K i)).m)ᶜ)
      (hV : V ⊆ initialSegment a.n (Split.pure a (K i)).m ∨
        V ⊆ (initialSegment a.n (Split.pure a (K i)).m)ᶜ)
      (hWc : (W.card : ℝ) ≤ κ * r * T^2) (hVc : (V.card : ℝ) ≤ κ * r * T^2)
      (hx : ∀ X, |slabScore (I i) (O i) a.r X + b'.offset X - (Split.pure a (K i)).offset X| ≤
        |centred a.r V X| + |centred a.r W X|) (j : ℤ) (hj : |(j : ℝ)| ≤ B * T) :
      density ((Split.pure a (K i)).rank j) (fun X => τ * T ≤
        |slabScore (I i) (O i) a.r X + b'.offset X - j|) ≤ τ := by
    have d₁ := hsmall W hW hWc j hj
    have d₂ := hsmall V hV hVc j hj
    refine (density_mono_event (F := fun X => τ / 2 * T ≤ |centred a.r W X| ∨
      τ / 2 * T ≤ |centred a.r V X|) fun X hX h => ?_).trans ?_
    · have hoff : (Split.pure a (K i)).offset X = j := (mem_filter.mp hX).2
      have h₁ := hx X
      rw [hoff] at h₁
      by_contra! hcon
      linarith [hcon.1, hcon.2]
    · have hu : density ((Split.pure a (K i)).rank j) (fun X => τ / 2 * T ≤ |centred a.r W X| ∨
          τ / 2 * T ≤ |centred a.r V X|) ≤
          density ((Split.pure a (K i)).rank j) (fun X => τ / 2 * T ≤ |centred a.r W X|) +
          density ((Split.pure a (K i)).rank j) (fun X => τ / 2 * T ≤ |centred a.r V X|) := by
        unfold density
        rw [← add_div, filter_or]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast card_union_le _ _
      refine hu.trans ?_
      change density _ (fun X => τ / 2 * T ≤ |centred a.r W X|) ≤ _ at d₁
      change density _ (fun X => τ / 2 * T ≤ |centred a.r V X|) ≤ _ at d₂
      linarith
  have hIsub : I i ⊆ initialSegment a.n (Split.pure a (K i)).m := by rw [hI]; exact sdiff_subset
  have hOsub : O i ⊆ (initialSegment a.n (Split.pure a (K i)).m)ᶜ := by
    rw [hO]; exact fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have half : κ / 2 * r * T^2 ≤ κ * r * T^2 := by
    have : 0 ≤ κ * r * T^2 := by positivity
    linarith
  change ((I i).card : ℝ) ≤ κ / 2 * r * T^2 ∨ ((O i).card : ℝ) ≤ κ / 2 * r * T^2 at hone
  dsimp only
  by_cases hc : (O i).card ≤ (I i).card
  · have hc' : ((O i).card : ℝ) ≤ (I i).card := by exact_mod_cast hc
    have hOs : ((O i).card : ℝ) ≤ κ / 2 * r * T^2 := hone.elim hc'.trans id
    have hround := rounding_close hx₀ hy₀ hS hκ hκ₁ (small y hy₀ (by rw [← hyr]; exact hOs)) hint
    set v := (round x).toNat with hv
    have hK' : roundedWidth s K I O i = K i - v := if_pos hc
    have hvK : (v : ℝ) ≤ (C + 1) * T^2 := by linarith [hround.2]
    have hvK' : v ≤ K i := by
      have : (0 : ℝ) ≤ (C + 1) * T^2 := by positivity
      exact_mod_cast (show (v : ℝ) ≤ K i by linarith)
    obtain ⟨W, hW, hWc, hWx⟩ := round_inside (a := a) hr (O := O i) hvK' hPi.2.le hI
    rw [hK']
    refine ⟨⟨(Nat.sub_le _ _).trans hPi.1, lt_of_le_of_lt ?_ hPi.2⟩, ?_, ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    · rw [Nat.cast_sub hvK', sub_sub_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hvK
    · refine finish _ W (O i) (Or.inl hW) (Or.inr hOsub) ?_ (hOs.trans half) hWx
      rw [hWc, hxr]
      change |r * x - r * v| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos hr₀]
      have := mul_le_mul_of_nonneg_left hround.1 hr₀.le
      linarith
  · have hc' : ((I i).card : ℝ) ≤ (O i).card := by exact_mod_cast (not_le.mp hc).le
    have hIs : ((I i).card : ℝ) ≤ κ / 2 * r * T^2 := hone.elim id hc'.trans
    have hround := rounding_close hy₀ hx₀ hS hκ hκ₁ (small x hx₀ (by rw [← hxr]; exact hIs))
      (fun hT => by
        obtain ⟨k, hk⟩ := hint hT
        refine ⟨-k, ?_⟩
        rw [← abs_neg]; push_cast
        rwa [show -(y - x - -(k : ℝ)) = x - y - k by ring])
    set v := (round y).toNat with hv
    have hK' : roundedWidth s K I O i = K i + v := if_neg hc
    have hvK : (v : ℝ) ≤ (C + 1) * T^2 := by linarith [hround.2]
    have hpos : (0 : ℝ) < (C + 1) * T^2 := by positivity
    have hvg : v ≤ (s.params i).d - K i := by
      change (v : ℕ) ≤ (Split.pure a (K i)).g
      exact_mod_cast (show (v : ℝ) ≤ ((Split.pure a (K i)).g : ℝ) by linarith)
    have hvN : a.r * v < a.n - width a (K i) := by
      change a.r * v < (Split.pure a (K i)).N
      have h₁ : r * v ≤ r * ((C + 1) * T^2) := mul_le_mul_of_nonneg_left hvK hr₀.le
      have h₂ : 0 < r * ((C + 1) * T^2) := by positivity
      have h₃ : (r * v : ℝ) < ((Split.pure a (K i)).N : ℝ) := by linarith
      change (((s.params i).r : ℕ) : ℝ) * (v : ℝ) < _ at h₃
      exact_mod_cast h₃
    have hw : width a (K i + v) < a.n := by
      have : width a (K i + v) = width a (K i) + a.r * v := by unfold width; ring
      rw [this]; omega
    obtain ⟨W, hW, hWc, hWx⟩ := round_outside (a := a) hr (I := I i) hw.le hO
    rw [hK']
    refine ⟨⟨?_, hw⟩, ?_, ?_⟩
    · have := hPi.1; omega
    · rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hvK
    · refine finish _ W (I i) (Or.inr hW) (Or.inl hIsub) ?_ (hIs.trans half) hWx
      rw [hWc, hyr]
      change |r * y - r * v| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos hr₀]
      have := mul_le_mul_of_nonneg_left hround.1 hr₀.le
      linarith

theorem density_or_le {Ω : Type*} {A : Finset Ω} (E F : Ω → Prop) [DecidablePred E]
    [DecidablePred F] : density A (fun x => E x ∨ F x) ≤ density A E + density A F := by
  classical
  unfold density
  rw [← add_div, filter_or]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_union_le _ _

/-- §28.3: the hypotheses of the width step hold at the rounded width. -/
theorem acceptedAt_of_slabTest (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : SlabTest s K S I O) :
    PureWidths s (roundedWidth s K I O) ∧ AcceptedAt s K (roundedWidth s K I O) S := by
  classical
  obtain ⟨C, hC, hR⟩ := slab_rounding hs hc₁ hP hA hS hSH h
  refine ⟨(hR 1 one_pos 1 one_pos).mono fun i h => h.1,
    ⟨C, hC, (hR 1 one_pos 1 one_pos).mono fun i h => h.2.1⟩, ?_, ?_⟩
  · intro ζ hζ B hB
    filter_upwards [hR (ζ / 2) (by positivity) B hB, h.accept (ζ / 2) (by positivity) B hB]
      with i h₁ h₂ j hj
    refine (density_mono_event (F := fun X => (X ∉ s.family i ∧ (j : ℝ) + ζ / 2 * S i ≤
      slabScore (I i) (O i) (s.params i).r X) ∨ ζ / 2 * S i ≤
      |slabScore (I i) (O i) (s.params i).r X +
        (Split.pure (s.params i) (roundedWidth s K I O i)).offset X - j|)
      fun X _ hX => ?_).trans ((density_or_le _ _).trans ?_)
    · by_contra! hcon
      have h₃ := lt_of_not_ge fun h => absurd (hcon.1 hX.1) (not_lt.mpr h)
      have h₄ := (abs_lt.mp hcon.2).1
      linarith [hX.2]
    · linarith [h₁.2.2 j hj, h₂ j hj]
  · intro M ζ hζ B hB
    let τ := min (ζ / 2) (1 / (2 * (|M| + 1)))
    have hτ : 0 < τ := by positivity
    filter_upwards [hR τ hτ B hB, h.near M (ζ / 2) (by positivity) B hB, hS]
      with i h₁ h₂ hS hM j hj
    refine (density_mono_event (F := fun X => (X ∉ s.family i ∧ (j : ℝ) - 1 / (1 + 1) ≤
      slabScore (I i) (O i) (s.params i).r X) ∨ τ * S i ≤
      |slabScore (I i) (O i) (s.params i).r X +
        (Split.pure (s.params i) (roundedWidth s K I O i)).offset X - j|)
      fun X _ hX => ?_).trans ((density_or_le _ _).trans ?_)
    · by_contra! hcon
      have h₃ := lt_of_not_ge fun h => absurd (hcon.1 hX.1) (not_lt.mpr h)
      have h₄ := (abs_lt.mp hcon.2).1
      have h₅ : τ * S i ≤ 1 / 2 := by
        have hM' : S i ≤ |M| + 1 := by linarith [le_abs_self M]
        calc
          _ ≤ 1 / (2 * (|M| + 1)) * (|M| + 1) :=
            mul_le_mul (min_le_right _ _) hM' (by linarith) (by positivity)
          _ = 1 / 2 := by field_simp
      have h₆ : ((Split.pure (s.params i) (roundedWidth s K I O i)).offset X : ℝ) ≤ 0 := by
        exact_mod_cast hX.2
      linarith
    · have := min_le_left (ζ / 2) (1 / (2 * (|M| + 1)))
      linarith [h₁.2.2 j hj, h₂ hM j hj]

/-- **§28.2 and §28.3.** With `S` the transition of a minimal width, a family that near
the cut is given by two end slabs of total length `O(r S²)` is eventually a block. -/
theorem block_of_slabTest (hs : s.Base) (hc₁ : 0 < c₁) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hP : PureWidths s K) (hA : AssumptionA s K c₁) (hClose : RelClose s K)
    (hMin : MinimalWidth s δ₀ K) (h : SlabTest s K (ShortWidth s δ₀ K) I O) :
    s.EventuallyBlock := by
  have hSH := short_width_scale_small hs hP hc₁ hδ hA rank_ratios hClose
  have hS₁ (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ.le).1
    unfold ShortWidth
    exact_mod_cast this
  obtain ⟨hP', h'⟩ := acceptedAt_of_slabTest hs hc₁ hP hA (Eventually.of_forall hS₁) hSH h
  exact block_of_acceptedAt hs hc₁ hδ hP hP' hA hClose hMin h'

end WindowShort
