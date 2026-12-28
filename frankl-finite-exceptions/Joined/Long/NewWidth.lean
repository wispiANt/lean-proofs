module

public import Joined.Long.BandCost
public import Joined.Long.LongRates
public import Joined.Long.NewMean

@[expose] public section

/-! §33.6. At the new width the transition is o(S). -/

open Finset Filter Window
open scoped Topology

namespace WindowLong

/-- Counting rejected rows with a small error of the residual. -/
theorem rejected_count {Ω : Type*} [DecidableEq Ω] (R D : Finset Ω) (f : Ω → ℝ) (B δ : ℝ)
    (h₁ : δ * R.card ≤ ((R \ D).card : ℝ))
    (h₂ : ((R.filter fun X => B < |f X|).card : ℝ) ≤ δ / 2 * R.card) :
    δ / 2 * (R.card : ℝ) ≤ (R.filter fun X => X ∉ D ∧ |f X| ≤ B).card := by
  have hsub : (R \ D) ⊆ (R.filter fun X => X ∉ D ∧ |f X| ≤ B) ∪
      R.filter fun X => B < |f X| := by
    intro X hX
    obtain ⟨hR, hD⟩ := mem_sdiff.mp hX
    simp only [mem_union, mem_filter]
    rcases le_or_gt |f X| B with h | h
    · exact Or.inl ⟨hR, hD, h⟩
    · exact Or.inr ⟨hR, h⟩
  have h : ((R \ D).card : ℝ) ≤ (R.filter fun X => X ∉ D ∧ |f X| ≤ B).card +
      (R.filter fun X => B < |f X|).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

theorem new_transition_small {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K K' : ℕ → ℕ} (hLoc : LocationWidths s K) (hLoc' : LocationWidths s K')
    {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) (hL : LongScale s K q)
    (hMove : ∀ᶠ i in atTop, |(K' i : ℝ) - K i| ≤ 4 * (q i).scale^2)
    (hErr : LittleO (fun i => ∑ x, ((q i).coeff x -
      slabSign (width (s.params i) (K i)) (width (s.params i) (K' i)) x)^2)
      (fun i => (s.params i).r * (q i).scale^2)) {δ : ℝ} (hδ : 0 < δ) :
    LittleO (ShortWidth s δ K') (fun i => (q i).scale) := by
  suffices H : ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ᶠ i in atTop, ShortWidth s δ K' i ≤ κ * (q i).scale by
    intro κ hκ
    filter_upwards [H (min κ 1) (by positivity) (min_le_right _ _),
      long_scale_le hq 1 one_pos] with i hi hS
    have h0 : 0 ≤ ShortWidth s δ K' i := Nat.cast_nonneg _
    rw [abs_of_nonneg h0, abs_of_nonneg hS.1]
    exact hi.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hS.1)
  intro κ hκ hκ₁
  obtain ⟨C₀, hC₀, hProps⟩ := hq.1
  obtain ⟨C₁, hC₁, hCost⟩ := hq.2.2.1 1 one_pos
  obtain ⟨c, hc, hAtoms⟩ := location_atoms_lower hs hCase hLoc'
  have hPT := location_P_tendsto hs hCase hLoc
  have hST := long_scale_tendsto hs hCase hLoc hL
  -- constants: moment tolerance and rate tolerance
  set τ := δ / 2 * (κ / 8)^2 with hτ
  have hτ0 : 0 < τ := by positivity
  set F := 4 * (2 * C₀ + 3) with hF
  have hF0 : 0 < F := by positivity
  obtain ⟨ε, hε, hε₁, hεF⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * (F * ε)^2 ≤ τ / 2 := by
    refine ⟨min 1 (τ / 4) / F, by positivity,
      (div_le_one hF0).mpr ((min_le_left _ _).trans (by rw [hF]; linarith)), ?_⟩
    have : F * (min 1 (τ/4) / F) = min 1 (τ/4) := by field_simp
    rw [this]
    have h1 : min 1 (τ/4) ≤ 1 := min_le_left _ _
    have h2 : min 1 (τ/4) ≤ τ/4 := min_le_right _ _
    have h0 : 0 < min 1 (τ/4) := by positivity
    nlinarith only [h1, h2, h0]
  filter_upwards [hProps, hCost, hAtoms, hLoc.1, hLoc'.1, location_rank_rates hs hCase hLoc',
    location_rate_mul_P hs hCase hLoc' (ε / 4) (by positivity), hMove,
    hErr (τ / 16) (by positivity), long_scale_le hq (min (1/16) (ε / 48)) (by positivity),
    long_budget hs hCase hLoc hq hL (64 * C₁ / (δ * c * κ^2)),
    hPT.eventually_ge_atTop (4 * C₀ + 4), hST.eventually_ge_atTop (8 * (C₀ + 2) / κ),
    hs.2.1.eventually_ge_atTop 1]
    with i hProps hCost hAtoms hPure hPure' hRates hRate hMove hErr hScale hBudget hP hS hr
  set a := s.params i with ha
  set b := Split.pure a (K i) with hb
  set b' := Split.pure a (K' i) with hb'
  set S := (q i).scale with hSdef
  by_contra hcon
  have hT : κ * S < (b'.transition (s.family i) δ : ℝ) := not_le.mp hcon
  obtain ⟨-, hIn, hOut, hMax, hInt, -, -, hVar⟩ := hProps
  have hrR : (1 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < a.r := by linarith
  have hPp : 0 < b.P := by linarith
  have hP₂ : b.P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hP₂' : b'.P^2 = (K' i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hP0' : 0 ≤ b'.P := Real.sqrt_nonneg _
  have hSP : S ≤ 1/16 * b.P :=
    hScale.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hPp.le)
  have hSε : S ≤ ε / 48 * b.P :=
    hScale.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hPp.le)
  have hSκ : 8 * (C₀ + 2) ≤ κ * S := by
    have := (div_le_iff₀ hκ).mp hS; linarith
  have hSpos : 0 < S := by
    have : 0 < κ * S := by linarith
    exact (pos_iff_pos_of_mul_pos this).mp hκ
  have hκS : κ * S ≤ S := by nlinarith only [hκ₁, hSpos]
  obtain ⟨mv₁, mv₂⟩ := abs_le.mp hMove
  have hS2 : 4 * S^2 ≤ 1/64 * b.P^2 := by
    have := pow_le_pow_left₀ hSpos.le hSP 2; nlinarith only [this]
  have hPP' : b.P ≤ 2 * b'.P := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, hP₂', hP₂]; rw [hP₂] at hS2; linarith
  have hP'P : b'.P ≤ 2 * b.P := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, hP₂', hP₂]; rw [hP₂] at hS2; linarith
  have hPp' : 0 < b'.P := by linarith
  set u := ⌈κ * S / 2⌉₊
  set v := ⌊κ * S⌋₊
  have hu₁ : κ * S / 2 ≤ u := Nat.le_ceil _
  have hu₂ : (u : ℝ) < κ * S / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hv₁ : (v : ℝ) ≤ κ * S := Nat.floor_le (by positivity)
  have hv₂ : κ * S < v + 1 := Nat.lt_floor_add_one _
  let L := Icc u v
  have hLcard : κ * S / 4 ≤ (L.card : ℝ) := by
    have hle : u ≤ v + 1 := by
      have : (u : ℝ) ≤ v + 1 := by linarith
      exact_mod_cast this
    have : (L.card : ℝ) = v + 1 - u := by
      simp only [L, Nat.card_Icc]
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [this]; linarith
  have hlb (l : ℕ) (hl : l ∈ L) : κ * S / 2 ≤ l ∧ (l : ℝ) ≤ κ * S := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hl
    exact ⟨hu₁.trans (by exact_mod_cast h1), le_trans (by exact_mod_cast h2) hv₁⟩
  have hlP (l : ℕ) (hl : l ∈ L) : (l : ℝ) ≤ b'.P := by linarith [(hlb l hl).2]
  have habs (l : ℕ) : |((-(l : ℤ) : ℤ) : ℝ)| = l := by
    push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have hAt (l : ℕ) (hl : l ∈ L) : c / b'.P ≤ b'.W (-(l : ℤ)) :=
    hAtoms _ (by rw [habs]; exact hlP l hl)
  have hvalid := (hs.1 i).1
  have hslice : 0 < (slice a.n a.d).card := by
    have hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans (show a.t + a.d ≤ a.n from hvalid.2.2)
    simpa [slice] using Nat.choose_pos hd
  have hcoeff (x : Fin a.n) : |(q i).coeff x| ≤ C₀ := (abs_le_maxAbs _ x).trans hMax
  have hAll : ∑ x, (q i).coeff x = 0 := by
    rw [← sum_add_sum_compl (initialSegment a.n b.m), compl_eq_univ_sdiff]
    exact (congrArg₂ (· + ·) hIn hOut).trans (add_zero _)
  let e : Fin a.n → ℝ := fun x => (q i).coeff x - slabSign (width a (K i)) (width a (K' i)) x
  let G : Row a.n → ℝ := fun X => score e X + ((K i : ℝ) - K' i)
  have hRes (l : ℕ) (X : Row a.n) (hX : X ∈ b'.rank (-(l : ℤ))) :
      (q i).residual b X = G X + (q i).intercept + l := by
    have hoff : (b'.offset X : ℝ) = -(l : ℝ) := by
      have := (mem_filter.mp hX).2
      rw [this]; push_cast; rfl
    rw [residual_move a (K i) (K' i) (q i) X, hoff]
    simp only [G, e]; ring
  have hMoment (l : ℕ) (hl : l ∈ L) : ∑ X ∈ b'.rank (-(l : ℤ)), (G X)^2 ≤
      (b'.rank (-(l : ℤ))).card * (δ / 2 * (κ * S / 8)^2) := by
    obtain ⟨k, g, hd, hj, hk2, hg2, hkm, hgN, he₁, he₂⟩ := hRates (-(l : ℤ))
      (by rw [habs]; exact hlP l hl)
    rw [habs] at he₁ he₂
    have hK'0 : (0 : ℝ) < K' i := by rw [← hP₂']; positivity
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hα : 0 < b'.α := hRate.1
    have hβ : 0 < b'.β := hRate.2.1
    have hαβ : (b'.α + b'.β) * b'.P ≤ ε / 4 := hRate.2.2
    set E := b'.α + b'.β + 6 * (l : ℝ) / K' i with hE
    have hlK : 0 ≤ (l : ℝ) / K' i := by positivity
    have h6 : 6 * (l : ℝ) / K' i = 6 * ((l : ℝ) / K' i) := by ring
    have hE0 : 0 ≤ E := by rw [hE, h6]; linarith
    have hSE : S * E ≤ ε := by
      have h1 : S * (b'.α + b'.β) ≤ ε / 4 := by
        have : S ≤ b'.P := by linarith
        nlinarith only [this, hαβ, hα, hβ]
      have h2 : S * ((l : ℝ) / K' i) ≤ ε / 12 := by
        rw [← mul_div_assoc, div_le_iff₀ hK'0, ← hP₂']
        have h3 : S * l ≤ S * S := mul_le_mul_of_nonneg_left ((hlb l hl).2.trans hκS) hSpos.le
        have h4 : S ≤ ε / 24 * b'.P := by nlinarith only [hSε, hPP', hε]
        have h5 : S ≤ b'.P := by linarith
        nlinarith only [h3, mul_le_mul h4 h5 hSpos.le (by positivity : 0 ≤ ε / 24 * b'.P),
          mul_pos hε (pow_pos hPp' 2)]
      rw [hE, h6]; linarith
    have hE1 : E ≤ 1 := by
      have h2 : S * E ≤ S * 1 := by
        linarith
      exact le_of_mul_le_mul_left h2 hSpos
    have e₁ : |(a.r : ℝ) * ((k : ℝ) / b'.m) - 1| ≤ E := he₁.trans (by
      have : (l : ℝ) / K' i ≤ 6 * ((l : ℝ) / K' i) := by linarith
      rw [hE, h6]; linarith)
    have e₂ : |(a.r : ℝ) * ((g : ℝ) / b'.N) - 1| ≤ E := he₂.trans (by rw [hE]; linarith)
    have hrate (z : ℝ) (hz : |(a.r : ℝ) * z - 1| ≤ E) : z ≤ 2 / a.r := by
      rw [le_div_iff₀ hr0]
      linarith [(abs_le.mp hz).2]
    have hMean := moved_mean_le (n := a.n) (m := width a (K i)) (m' := width a (K' i))
      (q i).coeff (κ := (K i : ℝ) - K' i) (J := 4 * S^2) hcoeff hC₀.le hPure.2.le hPure'.2.le hr0
      hE0 hIn hAll (by simp only [width]; push_cast; ring) (by rw [abs_sub_comm]; exact hMove)
      e₁ e₂
    have hMom := shifted_rank_second_moment b' e hd hPure'.2.le hk2 hg2 hkm.le hgN.le
      (hrate _ e₁) (hrate _ e₂) ((K i : ℝ) - K' i)
    rw [hj] at hMom
    refine hMom.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hsq : (∑ x, (e x)^2) ≤ τ / 16 * (a.r * S^2) := by
      rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), abs_of_nonneg (by positivity)] at hErr
      exact hErr
    have h1 : 4 * (2 / (a.r : ℝ)) * (∑ x, (e x)^2) ≤ τ / 2 * S^2 := by
      calc _ ≤ 4 * (2 / (a.r : ℝ)) * (τ / 16 * (a.r * S^2)) := by gcongr
        _ = _ := by field_simp; ring
    have h2 := sq_le_sq' (by linarith [(abs_le.mp hMean).1]) (abs_le.mp hMean).2
    have h3 : ((2 * C₀ + 3) * (4 * S^2) * E)^2 ≤ (F * ε)^2 * S^2 := by
      have : (2 * C₀ + 3) * (4 * S^2) * E = F * (S * E) * S := by rw [hF]; ring
      rw [this, mul_pow]
      gcongr
    have h4 : 2 * (F * ε)^2 * S^2 ≤ τ / 2 * S^2 := by gcongr
    have h5 : δ / 2 * (κ * S / 8)^2 = τ * S^2 := by rw [hτ]; ring
    rw [h5]
    have h6 := h2.trans h3
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left h6 zero_le_two)).trans ?_
    linarith
  have hBand := band_cost b b' (s.family i) (q i) (A := 1) (w := κ * S / 4) (mass := δ / 2)
    (atom := c / b'.P) L (fun X => X ∉ s.family i ∧ |G X| ≤ κ * S / 8)
    hslice hPp (by positivity) (by positivity) hAt
    (fun l hl => by
      have hCard : (0 : ℝ) < (b'.rank (-(l : ℤ))).card := by
        have hW := (by positivity : 0 < c / b'.P).trans_le (hAt l hl)
        rcases Nat.eq_zero_or_pos (b'.rank (-(l : ℤ))).card with h | h
        · simp [Split.W, h] at hW
        · exact_mod_cast h
      have hlT : l < b'.transition (s.family i) δ := by
        exact_mod_cast (hlb l hl).2.trans_lt hT
      have hl1 : 1 ≤ l := by
        have : (0 : ℝ) < l := by linarith [(hlb l hl).1]
        exact_mod_cast this
      have hRej := (transition_spec b' (s.family i) hδ.le).2.2 l hl1 hlT
      exact rejected_count _ _ G _ _ ((lt_div_iff₀ hCard).mp hRej).le
        (card_large_le _ G (by positivity) (hMoment l hl)))
    (fun l hl X hX => by
      obtain ⟨hR, hD, h₁⟩ := mem_filter.mp hX
      obtain ⟨i₁, i₂⟩ := abs_le.mp hInt
      obtain ⟨g₁, g₂⟩ := abs_le.mp h₁
      obtain ⟨l₁, l₂⟩ := hlb l hl
      apply precisionLoss_rejected hPp (by positivity) hD
      · rw [hRes l X hR]; linarith
      · rw [hRes l X hR]; linarith)
  have hE := hBand.trans hCost
  have hE' : κ * S / 4 * (δ / 2) * (c / (2 * b.P)) * (κ * S / 4 / b.P) ≤
      C₁ * ((q i).budget b / b.P) := by
    refine le_trans ?_ hE
    gcongr
  have hE'' : S^2 * (δ * c * κ^2) ≤ 64 * C₁ * (q i).budget b * b.P := by
    have h := mul_le_mul_of_nonneg_right hE' (show 0 ≤ 64 * b.P^2 by positivity)
    have e₁ : κ * S / 4 * (δ / 2) * (c / (2 * b.P)) * (κ * S / 4 / b.P) * (64 * b.P^2) =
        S^2 * (δ * c * κ^2) := by field_simp; ring
    have e₂ : C₁ * ((q i).budget b / b.P) * (64 * b.P^2) =
        64 * C₁ * (q i).budget b * b.P := by field_simp
    rwa [e₁, e₂] at h
  have : S^2 ≤ 64 * C₁ / (δ * c * κ^2) * (q i).budget b * b.P := by
    have := (le_div_iff₀ (by positivity)).mpr hE''
    calc _ ≤ _ := this
      _ = _ := by ring
  exact absurd hBudget (not_lt.mpr this)

end WindowLong
