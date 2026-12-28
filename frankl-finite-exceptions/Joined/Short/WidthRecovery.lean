module

public import Joined.Short.WidthSpread

@[expose] public section

/-! §28.3: acceptance up to `o(S)` in the offset of another width gives a rank of
that width with little rejection. -/

open Finset Filter Window
open scoped Topology BigOperators

namespace WindowShort

/-- Double counting of an event over the ranks of two splits. -/
theorem two_splits {a : Parameters} (b b' : Split a) (E : Row a.n → Prop) [DecidablePred E]
    (J J' : Finset ℤ) :
    ∑ l ∈ J', b'.W l * density (b'.rank l) E ≤
      ∑ j ∈ J, b.W j * density (b.rank j) (fun X => E X ∧ b'.offset X ∈ J') +
      ∑ l ∈ J', b'.W l * density (b'.rank l) (fun X => b.offset X ∉ J) := by
  have hW (c : Split a) (j : ℤ) (F : Row a.n → Prop) [DecidablePred F] :
      c.W j * density (c.rank j) F = (((c.rank j).filter F).card : ℝ) /
        (slice a.n a.d).card := by
    unfold Split.W density
    by_cases h : ((c.rank j).card : ℝ) = 0
    · have : c.rank j = ∅ := card_eq_zero.mp (by exact_mod_cast h)
      simp [this]
    · field_simp
  simp only [hW]
  rw [← sum_div, ← sum_div, ← sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsum (c : Split a) (I : Finset ℤ) (F : Row a.n → Prop) [DecidablePred F] :
      ∑ j ∈ I, ((c.rank j).filter F).card =
        ((slice a.n a.d).filter fun X => c.offset X ∈ I ∧ F X).card := by
    rw [card_eq_sum_card_fiberwise (f := c.offset) (t := I)
      (fun X hX => (mem_filter.mp hX).2.1)]
    refine sum_congr rfl fun j hj => congrArg card ?_
    ext X
    simp only [Split.rank, mem_filter]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, h₂ ▸ hj, h₃⟩, h₂⟩
    · rintro ⟨⟨h₁, _, h₃⟩, h₂⟩; exact ⟨⟨h₁, h₂⟩, h₃⟩
  have hnat := (hsum b' J' E).le.trans ((card_le_card (s := (slice a.n a.d).filter fun X =>
      b'.offset X ∈ J' ∧ E X) (t := ((slice a.n a.d).filter fun X =>
      b.offset X ∈ J ∧ (E X ∧ b'.offset X ∈ J')) ∪ ((slice a.n a.d).filter fun X =>
      b'.offset X ∈ J' ∧ b.offset X ∉ J)) (by
        intro X hX
        obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp hX
        by_cases h : b.offset X ∈ J
        · exact mem_union_left _ (mem_filter.mpr ⟨h₁, h, h₃, h₂⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨h₁, h₂, h⟩))).trans (card_union_le _ _))
  rw [← hsum b J, ← hsum b' J'] at hnat
  exact_mod_cast hnat

/-- The central atoms of two widths with `|K' - K| H² → 0` are comparable. -/
theorem central_atoms_close {s : Sequence} (hs : s.Base) {K K' : ℕ → ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hP : PureWidths s K) (hP' : PureWidths s K') (hA : AssumptionA s K c₁)
    (hMove : LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i))
    (hv : Tendsto (fun i => |(K' i : ℝ) - K i| * (Split.pure (s.params i) (K i)).H^2)
      atTop (𝓝 0)) :
    ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).W 0 ≤
      2 * (Split.pure (s.params i) (K' i)).W 0 := by
  obtain ⟨C, hC, hW⟩ := width_change c₁ hc₁
  have hlog := (hW s K K' hs hP hP' hA hMove).1
  have hA' := width_move_assumption hc₁ hs hP hP' hA hMove
  have hHr := width_move_scale hc₁ hs hP hP' hA hMove
  have hH := central_scale hs hP hA
  have hH' := central_scale hs hP' hA'
  have hL := (log_odds_rate hs hP hA).eventually
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  have hL' := (log_odds_rate hs hP' hA').eventually
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  filter_upwards [hlog, hH.2, hH'.2, hL, hL', pure_width_rates_pos hs hP,
    pure_width_rates_pos hs hP', hHr.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hv.eventually (gt_mem_nhds (show 0 < Real.log 2 / (C * 37) by positivity))]
    with i hlog h h' hL hL' hr hr' hHr hv
  let b := Split.pure (s.params i) (K i)
  let b' := Split.pure (s.params i) (K' i)
  obtain ⟨hHp, hl, hPp, hWp, _⟩ := h
  obtain ⟨hHp', hl', hPp', hWp', _⟩ := h'
  change 0 < b.H at hHp
  change 0 < b'.H at hHp'
  change 0 < b.P at hPp
  change 0 < b.W 0 at hWp
  change 0 < b'.W 0 at hWp'
  change b'.H / b.H < 2 at hHr
  rw [div_lt_iff₀ hHp] at hHr
  have rate {c : Split (s.params i)} (h₀ : 0 < c.P) (hr : 0 < c.α ∧ 0 < c.β)
      (hL : 1/2 < c.ell / (c.α + c.β)) : c.α + c.β ≤ 2 * c.H := by
    have h₁ := (lt_div_iff₀ (add_pos hr.1 hr.2)).mp hL
    have h₂ : c.ell ≤ c.H := le_add_of_nonneg_right (by positivity)
    linarith
  have r₁ : b.α + b.β ≤ 2 * b.H := rate hPp hr hL
  have r₂ : b'.α + b'.β ≤ 2 * b'.H := rate hPp' hr' hL'
  have hr₁ : 0 < b.α ∧ 0 < b.β := hr
  have hr₂ : 0 < b'.α ∧ 0 < b'.β := hr'
  have hpath : max b.α b'.α + max b.β b'.β ≤ 6 * b.H := by
    have m₁ : max b.α b'.α ≤ b.α + b'.α := max_le (by linarith) (by linarith)
    have m₂ : max b.β b'.β ≤ b.β + b'.β := max_le (by linarith) (by linarith)
    linarith
  have hpath₀ : 0 ≤ max b.α b'.α + max b.β b'.β :=
    add_nonneg (hr₁.1.le.trans (le_max_left _ _)) (hr₁.2.le.trans (le_max_left _ _))
  have hKinv : 1 / (K i : ℝ) ≤ b.H^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / b.P)
      (show 1 / b.P ≤ b.H from le_add_of_nonneg_left hl) 2
    rwa [div_pow, one_pow, show b.P^2 = (K i : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hsq := pow_le_pow_left₀ hpath₀ hpath 2
  have hbound : |Real.log (b'.W 0 / b.W 0)| ≤ Real.log 2 := by
    refine hlog.trans ?_
    change C * |(K' i : ℝ) - K i| * (1 / (K i : ℝ) + (max b.α b'.α + max b.β b'.β)^2) ≤ _
    change |(K' i : ℝ) - K i| * b.H^2 < _ at hv
    rw [lt_div_iff₀ (by positivity)] at hv
    have : 1 / (K i : ℝ) + (max b.α b'.α + max b.β b'.β)^2 ≤ 37 * b.H^2 := by linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ C * |(K' i : ℝ) - K i| by positivity)
    linarith
  have hneg := (abs_le.mp hbound).1
  have hq : 0 < b'.W 0 / b.W 0 := div_pos hWp' hWp
  have h₂ : Real.log (1/2) ≤ Real.log (b'.W 0 / b.W 0) := by
    rw [one_div, Real.log_inv]; exact hneg
  have h₃ := (Real.log_le_log_iff (by norm_num) hq).mp h₂
  rw [le_div_iff₀ hWp] at h₃
  change b.W 0 ≤ 2 * b'.W 0
  linarith

set_option maxHeartbeats 800000 in
/-- If the rejected rows of the central ranks rarely have new offset in `J'`, some rank
of the new width in `J'` has little rejection. -/
theorem some_rank_accepted {s : Sequence} (hs : s.Base) {K K' : ℕ → ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hP : PureWidths s K) (hP' : PureWidths s K') (hA : AssumptionA s K c₁)
    {S : ℕ → ℝ} (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hv : ∀ᶠ i in atTop, |(K' i : ℝ) - K i| ≤ C₀ * (S i)^2)
    {J' : ℕ → Finset ℤ} {κ : ℝ} (hκ : 0 < κ)
    (hJ : ∀ᶠ i in atTop, (J' i).Nonempty ∧ ∀ l ∈ J' i, |(l : ℝ)| ≤ κ * S i)
    (hE : ∀ ζ : ℝ, 0 < ζ → ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop, ∀ j : ℤ, |(j : ℝ)| ≤ B * S i →
      density ((Split.pure (s.params i) (K i)).rank j) (fun X => X ∉ s.family i ∧
        (Split.pure (s.params i) (K' i)).offset X ∈ J' i) ≤ ζ * (J' i).card / S i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ l ∈ J' i,
      density ((Split.pure (s.params i) (K' i)).rank l) (fun X => X ∉ s.family i) ≤ ε := by
  intro ε hε
  have hH := central_scale hs hP hA
  -- the move is `o(K)`
  have hvH : Tendsto (fun i => |(K' i : ℝ) - K i| * (Split.pure (s.params i) (K i)).H^2)
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun i => C₀ * (S i * (Split.pure (s.params i) (K i)).H)^2) atTop (𝓝 0) := by
      simpa using (hSH.pow 2).const_mul C₀
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h₁
    filter_upwards [hv] with i hv
    refine (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans (le_of_eq (by ring))
  have hMove : LittleO (fun i => (K' i : ℝ) - K i) (fun i => K i) := by
    intro τ hτ
    filter_upwards [hvH.eventually (gt_mem_nhds hτ), hH.2, hA.1.eventually_ge_atTop 1]
      with i h h' hK
    have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
    have hKinv : 1 / (K i : ℝ) ≤ (Split.pure (s.params i) (K i)).H^2 := by
      have hp := h'.2.2.1
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (Split.pure (s.params i) (K i)).P)
        (show 1 / (Split.pure (s.params i) (K i)).P ≤ _ from le_add_of_nonneg_left h'.2.1) 2
      rwa [div_pow, one_pow, show (Split.pure (s.params i) (K i)).P^2 = (K i : ℝ) from
        Real.sq_sqrt (Nat.cast_nonneg _)] at h
    have h₂ := (mul_le_mul_of_nonneg_left hKinv (abs_nonneg ((K' i : ℝ) - K i))).trans h.le
    rw [mul_one_div, div_le_iff₀ hK₀] at h₂
    rwa [abs_of_pos hK₀]
  have hA' := width_move_assumption hc₁ hs hP hP' hA hMove
  have hHr := width_move_scale hc₁ hs hP hP' hA hMove
  have hH' := central_scale hs hP' hA'
  have hMove' : ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).W 0 ≤
      2 * (Split.pure (s.params i) (K' i)).W 0 :=
    central_atoms_close hs hc₁ hP hP' hA hMove hvH
  obtain ⟨_, _, _, _, hR⟩ := rank_ratios.2.2 c₁ hc₁
  obtain ⟨_, _, _, _, hR'⟩ := rank_ratios.2.2 (c₁ / 4) (by positivity)
  obtain ⟨c₂, C₂, hc₂, hC₂, hwin⟩ := (hR s K hs hP hA).2.2.2.1 1 one_pos
  obtain ⟨c₃, C₃, hc₃, hC₃, hwin'⟩ := (hR' s K' hs hP' hA').2.2.2.1 1 one_pos
  obtain ⟨D, hD, hspread⟩ := width_spread hs (c₁ := c₁ / 4) (by positivity) hP' hP hA'
    (A := 1) one_pos
  -- constants
  let q := c₃ / 2 * ε
  let B := 2 * κ + 1 + 96 * C₃ * C₀ / (c₃ * ε)
  have hB1 : 1 ≤ B := by dsimp [B]; have : 0 < 96 * C₃ * C₀ / (c₃ * ε) := by positivity
                         linarith
  have hB₀ : 0 < B := by linarith
  let ζ := c₃ * ε / (24 * B * C₂)
  have hζ : 0 < ζ := by positivity
  have hSmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      S i * (Split.pure (s.params i) (K' i)).H ≤ δ := by
    intro δ hδ
    filter_upwards [hSH.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity)), hH.2, hS,
      hHr.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with i h h' hS hr
    rw [div_lt_iff₀ h'.1] at hr
    have := mul_le_mul_of_nonneg_left hr.le (show 0 ≤ S i by linarith)
    linarith
  filter_upwards [hH.2, hH'.2, hS, hv, hJ, hE ζ hζ B hB₀, hMove', hwin, hwin', hspread,
    hSH.eventually (gt_mem_nhds (show 0 < 1 / B by positivity)),
    hSmall (1 / κ) (by positivity), hSmall (B / (2 * D * C₀)) (by positivity)]
    with i h h' hS hv hJ hE hW hwin hwin' hspread hs₁ hs₂ hs₃
  let b := Split.pure (s.params i) (K i)
  let b' := Split.pure (s.params i) (K' i)
  have hHp : 0 < b.H := h.1
  have hHp' : 0 < b'.H := h'.1
  have hWp : 0 < b.W 0 := h.2.2.2.1
  have hWp' : 0 < b'.W 0 := h'.2.2.2.1
  change b.W 0 ≤ 2 * b'.W 0 at hW
  change S i * b.H < 1 / B at hs₁
  change S i * b'.H ≤ 1 / κ at hs₂
  change S i * b'.H ≤ B / (2 * D * C₀) at hs₃
  have hS₀ : 0 < S i := by linarith
  by_contra! hcon
  let J := Icc (-⌊B * S i⌋) ⌊B * S i⌋
  have hBS : 1 ≤ B * S i := one_le_mul_of_one_le_of_one_le hB1 hS
  have hJmem (j : ℤ) : j ∈ J ↔ |(j : ℝ)| ≤ B * S i := by
    dsimp only [J]
    rw [mem_Icc, abs_le, neg_le, Int.le_floor, Int.le_floor]
    push_cast
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hJcard : (J.card : ℝ) ≤ 3 * (B * S i) := by
    have h₀ : 0 ≤ ⌊B * S i⌋ := Int.floor_nonneg.mpr (by linarith)
    have h₁ : (J.card : ℤ) = 2 * ⌊B * S i⌋ + 1 := by
      dsimp only [J]
      rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]; ring
    have h₂ : (J.card : ℝ) = 2 * (⌊B * S i⌋ : ℝ) + 1 := by exact_mod_cast h₁
    have := Int.floor_le (B * S i)
    linarith
  have hJ'pos : (0 : ℝ) < (J' i).card := by exact_mod_cast hJ.1.card_pos
  have hmain := two_splits b b' (fun X => X ∉ s.family i) J (J' i)
  have hl (l : ℤ) (hl : l ∈ J' i) : |(l : ℝ)| ≤ 1 / b'.H := by
    refine (hJ.2 l hl).trans ?_
    rw [le_div_iff₀ hHp']
    have := mul_le_mul_of_nonneg_left hs₂ hκ.le
    rw [mul_one_div_cancel hκ.ne'] at this
    linarith
  have hlow : c₃ * b'.W 0 * ε * (J' i).card ≤
      ∑ l ∈ J' i, b'.W l * density (b'.rank l) (fun X => X ∉ s.family i) := by
    rw [mul_comm _ ((J' i).card : ℝ), ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun l hl' => ?_
    exact mul_le_mul (hwin' l (hl l hl')).1 (hcon l hl').le hε.le
      ((mul_pos hc₃ hWp').le.trans (hwin' l (hl l hl')).1)
  have hfirst : ∑ j ∈ J, b.W j * density (b.rank j) (fun X => X ∉ s.family i ∧
      b'.offset X ∈ J' i) ≤ c₃ * b'.W 0 * ε * (J' i).card / 4 := by
    have hterm (j : ℤ) (hj : j ∈ J) : b.W j * density (b.rank j) (fun X => X ∉ s.family i ∧
        b'.offset X ∈ J' i) ≤ C₂ * (2 * b'.W 0) * (ζ * (J' i).card / S i) := by
      have hj' := (hJmem j).mp hj
      have hj'' : |(j : ℝ)| ≤ 1 / b.H := by
        refine hj'.trans ?_
        rw [le_div_iff₀ hHp]
        have := mul_le_mul_of_nonneg_left hs₁.le hB₀.le
        rw [mul_one_div_cancel hB₀.ne'] at this
        linarith
      exact mul_le_mul ((hwin j hj'').2.trans (mul_le_mul_of_nonneg_left hW hC₂.le)) (hE j hj')
        (by unfold density; positivity) (by positivity)
    calc
      _ ≤ (J.card : ℝ) * (C₂ * (2 * b'.W 0) * (ζ * (J' i).card / S i)) := by
        rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hterm
      _ ≤ 3 * (B * S i) * (C₂ * (2 * b'.W 0) * (ζ * (J' i).card / S i)) :=
        mul_le_mul_of_nonneg_right hJcard (by positivity)
      _ = _ := by dsimp only [ζ]; field_simp; ring
  have hsecond : ∑ l ∈ J' i, b'.W l * density (b'.rank l) (fun X => b.offset X ∉ J) ≤
      c₃ * b'.W 0 * ε * (J' i).card / 2 := by
    have hRpos : 0 < B * S i / 2 := by positivity
    have hterm (l : ℤ) (hl' : l ∈ J' i) : b'.W l * density (b'.rank l)
        (fun X => b.offset X ∉ J) ≤ C₃ * b'.W 0 * (48 * C₀ / B^2) := by
      have h₁ : density (b'.rank l) (fun X => b.offset X ∉ J) ≤
          density (b'.rank l) (fun X => B * S i / 2 ≤ |(b.offset X : ℝ) - l|) := by
        unfold density
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun X hX => ?_))
          (Nat.cast_nonneg _)
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hX
        refine mem_filter.mpr ⟨h₁, ?_⟩
        rw [hJmem, not_le] at h₂
        have h₃ := hJ.2 l hl'
        have h₄ : κ * S i ≤ B * S i / 2 := by
          have : 2 * κ ≤ B := by
            dsimp [B]; have : 0 < 96 * C₃ * C₀ / (c₃ * ε) := by positivity
            linarith
          have := mul_le_mul_of_nonneg_right this hS₀.le
          linarith
        have h₅ := abs_sub_abs_le_abs_sub (b.offset X : ℝ) l
        linarith
      have habs : |(K i : ℝ) - K' i| ≤ C₀ * (S i)^2 := by rw [abs_sub_comm]; exact hv
      have h₂ := hspread l (hl l hl') (B * S i / 2) hRpos (by
        change D * (|(K i : ℝ) - K' i| * b'.H) ≤ _
        calc
          _ ≤ D * (C₀ * (S i)^2 * b'.H) := by gcongr
          _ = D * C₀ * S i * (S i * b'.H) := by ring
          _ ≤ D * C₀ * S i * (B / (2 * D * C₀)) := by gcongr
          _ = _ := by field_simp)
      have h₃ : 12 * |(K i : ℝ) - K' i| / (B * S i / 2)^2 ≤ 48 * C₀ / B^2 := by
        calc
          _ ≤ 12 * (C₀ * (S i)^2) / (B * S i / 2)^2 := by gcongr
          _ = _ := by field_simp; ring
      exact mul_le_mul (hwin' l (hl l hl')).2 (h₁.trans (h₂.trans h₃))
        (by unfold density; positivity) (by positivity)
    have hconst : C₃ * (48 * C₀ / B^2) ≤ c₃ * ε / 2 := by
      have h₁ : 96 * C₃ * C₀ / (c₃ * ε) ≤ B := by dsimp [B]; linarith
      rw [div_le_iff₀ (by positivity)] at h₁
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h₂ : B ≤ B^2 := by nlinarith
      have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ c₃ * ε by positivity)
      linarith
    calc
      _ ≤ ((J' i).card : ℝ) * (C₃ * b'.W 0 * (48 * C₀ / B^2)) := by
        rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hterm
      _ = (J' i).card * b'.W 0 * (C₃ * (48 * C₀ / B^2)) := by ring
      _ ≤ (J' i).card * b'.W 0 * (c₃ * ε / 2) := by gcongr
      _ = _ := by ring
  have hpos : 0 < c₃ * b'.W 0 * ε * (J' i).card := by positivity
  linarith

end WindowShort
