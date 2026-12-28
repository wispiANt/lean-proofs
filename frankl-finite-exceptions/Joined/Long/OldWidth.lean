module

public import Joined.Long.BandCost
public import Joined.Long.LongRates
public import Joined.Long.RejectMono

@[expose] public section

/-! §33.6. At the old width the transition is at least a constant times S. -/

open Finset Filter Window
open scoped Topology

namespace WindowLong

/-- With a positive atom at depth `l` the rejection is at most its value at the transition. -/
theorem reject_after_transition {a : Parameters} (b : Split a) (D : Family a.n)
    (hD : Shifted D) (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hKm : b.K ≤ b.m) (hg : 0 < b.g)
    {δ : ℝ} (hδ : 0 ≤ δ) {l : ℕ} (hl : b.transition D δ ≤ l) (hW : 0 < b.W (-(l : ℤ))) :
    b.reject D l ≤ δ := by
  have hne : (b.rank (-(l : ℤ))).Nonempty := by
    rw [← card_pos]
    by_contra h
    have : (b.rank (-(l : ℤ))).card = 0 := by omega
    simp [Split.W, this] at hW
  exact (negative_rejection_antitone b D hD hm hK hKm hg hl hne).trans
    (transition_spec b D hδ).2.1

/-- Counting accepted rows in the lower tail. -/
theorem accepted_tail_count {Ω : Type*} [DecidableEq Ω] (R D : Finset Ω) (f : Ω → ℝ) (S P : ℝ)
    (h₁ : (R.card : ℝ) / 17 ≤ (R.filter fun X => f X ≤ -S).card)
    (h₂ : ((R \ D).card : ℝ) ≤ 1/20 * R.card)
    (h₃ : ((R.filter fun X => P < |f X|).card : ℝ) ≤ 1/500 * R.card) :
    1/200 * (R.card : ℝ) ≤ (R.filter fun X => X ∈ D ∧ f X ≤ -S ∧ |f X| ≤ P).card := by
  have hsub : (R.filter fun X => f X ≤ -S) ⊆
      (R.filter fun X => X ∈ D ∧ f X ≤ -S ∧ |f X| ≤ P) ∪
        ((R \ D) ∪ R.filter fun X => P < |f X|) := by
    intro X hX
    obtain ⟨hR, hf⟩ := mem_filter.mp hX
    simp only [mem_union, mem_filter]
    by_cases hD : X ∈ D
    · rcases le_or_gt |f X| P with h | h
      · exact Or.inl ⟨hR, hD, hf, h⟩
      · exact Or.inr (Or.inr ⟨hR, h⟩)
    · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hR, hD⟩))
  have h : ((R.filter fun X => f X ≤ -S).card : ℝ) ≤
      (R.filter fun X => X ∈ D ∧ f X ≤ -S ∧ |f X| ≤ P).card +
        ((R \ D).card + (R.filter fun X => P < |f X|).card) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  linarith

theorem old_transition_large {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) (hL : LongScale s K q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/20) :
    ∀ᶠ i in atTop, (q i).scale / 400 ≤ ShortWidth s δ K i := by
  obtain ⟨C₀, hC₀, hProps⟩ := hq.1
  obtain ⟨C₁, hC₁, hCost⟩ := hq.2.2.1 1 one_pos
  obtain ⟨c, hc, hAtoms⟩ := location_atoms_lower hs hCase hLoc
  have hPT := location_P_tendsto hs hCase hLoc
  have hST := long_scale_tendsto hs hCase hLoc hL
  filter_upwards [hProps, hCost, hAtoms, hLoc.1, location_rank_rates hs hCase hLoc,
    location_rate_mul_P hs hCase hLoc (1/1000) (by norm_num),
    location_score_moment hs hCase hLoc hq, long_scale_le hq (1/100) (by norm_num),
    long_budget hs hCase hLoc hq hL (8000000 * C₁ / c),
    hPT.eventually_ge_atTop (2 * C₀ + 1000), hST.eventually_ge_atTop (1000 * (C₀ + 2)),
    hs.2.1.eventually_ge_atTop 1000]
    with i hProps hCost hAtoms hPure hRates hRate hMom hScale hBudget hP hS hr
  set a := s.params i with ha
  set b := Split.pure a (K i) with hb
  set S := (q i).scale with hSdef
  by_contra hcon
  have hT : (b.transition (s.family i) δ : ℝ) < S / 400 := not_le.mp hcon
  obtain ⟨-, hIn, hOut, hMax, hInt, -, -, hVar⟩ := hProps
  have hrR : (1000 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < a.r := by linarith
  have hPp : 0 < b.P := by linarith
  have hP₂ : b.P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hSP := hScale.2
  have hSpos : 0 < S := by linarith
  set M := ⌈S / 400⌉₊ with hM
  have hM₁ : S / 400 ≤ M := Nat.le_ceil _
  have hM₂ : (M : ℝ) < S / 400 + 1 := Nat.ceil_lt_add_one (by positivity)
  let L := Icc M (2 * M)
  have hLcard : (L.card : ℝ) = M + 1 := by
    have : L.card = M + 1 := by simp only [L, Nat.card_Icc]; omega
    rw [this]; push_cast; ring
  have hTM : b.transition (s.family i) δ ≤ M := by exact_mod_cast (hT.le.trans hM₁)
  have hlu (l : ℕ) (hl : l ∈ L) : (l : ℝ) ≤ S / 200 + 2 := by
    have : (l : ℝ) ≤ 2 * M := by exact_mod_cast (mem_Icc.mp hl).2
    linarith
  have hlP (l : ℕ) (hl : l ∈ L) : (l : ℝ) ≤ b.P := by linarith [hlu l hl]
  have habs (l : ℕ) : |((-(l : ℤ) : ℤ) : ℝ)| = l := by
    push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have hAt (l : ℕ) (hl : l ∈ L) : c / b.P ≤ b.W (-(l : ℤ)) :=
    hAtoms _ (by rw [habs]; exact hlP l hl)
  have hvalid := (hs.1 i).1
  have hslice : 0 < (slice a.n a.d).card := by
    have hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans (show a.t + a.d ≤ a.n from hvalid.2.2)
    simpa [slice] using Nat.choose_pos hd
  have hcoeff (x : Fin a.n) : |(q i).coeff x| ≤ C₀ := (abs_le_maxAbs _ x).trans hMax
  have hOut' : ∑ x ∈ (initialSegment a.n b.m)ᶜ, (q i).coeff x = 0 := by
    rwa [compl_eq_univ_sdiff]
  have hKm : b.K ≤ b.m := by
    change K i ≤ a.t + a.r * K i
    exact (Nat.le_mul_of_pos_left _ (by exact_mod_cast hr0)).trans (Nat.le_add_left _ _)
  have hg : 0 < b.g := by
    obtain ⟨k, g, hd, hj, -, hg2, -⟩ := hRates 0 (by simpa using hPp.le)
    have hd' : k + g = a.d := hd
    have hj' : (k : ℤ) - b.K = 0 := hj
    change 0 < a.d - b.K
    omega
  have hBand := band_cost b b (s.family i) (q i) (A := 1) (w := S / 100) (mass := 1/200)
    (atom := c / b.P) L
    (fun X => X ∈ s.family i ∧ score (q i).coeff X ≤ -(S / 50) ∧ |score (q i).coeff X| ≤ b.P / 2)
    hslice hPp (by positivity) (by norm_num) hAt
    (fun l hl => by
      obtain ⟨k, g, hd, hj, hk2, hg2, hkm, hgN, he₁, he₂⟩ := hRates (-(l : ℤ))
        (by rw [habs]; exact hlP l hl)
      rw [habs] at he₁ he₂
      have hKbig : (l : ℝ) / K i ≤ 1/1000 := by
        rw [← hP₂, div_le_iff₀ (by positivity)]
        nlinarith only [hlP l hl, hP, hC₀, hPp]
      have hαβ : b.α + b.β ≤ 1/1000 := by
        have h1 := hRate.2.2
        have h2 : (b.α + b.β) * 1 ≤ (b.α + b.β) * b.P :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hRate.1, hRate.2.1])
        linarith
      have hα : 0 < b.α := hRate.1
      have hβ : 0 < b.β := hRate.2.1
      have hfrac (z E : ℝ) (hz : |(a.r : ℝ) * z - 1| ≤ E) (hE : E ≤ 8/1000) :
          99/100 * (1 / (a.r : ℝ)) ≤ z * (1 - z) ∧ z ≤ 101/100 * (1 / (a.r : ℝ)) := by
        obtain ⟨u₁, u₂⟩ := abs_le.mp hz
        have hz' : z = (a.r * z) / a.r := by field_simp
        have hi : 1 / (a.r : ℝ) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) hrR
        have hi0 : 0 < 1 / (a.r : ℝ) := by positivity
        have hz'' : z = (a.r * z) * (1 / a.r) := by field_simp
        have v₁ : 992/1000 * (1 / (a.r : ℝ)) ≤ z := by
          conv_rhs => rw [hz'']
          exact mul_le_mul_of_nonneg_right (by linarith) hi0.le
        have v₂ : z ≤ 1008/1000 * (1 / (a.r : ℝ)) := by
          conv_lhs => rw [hz'']
          exact mul_le_mul_of_nonneg_right (by linarith) hi0.le
        refine ⟨?_, by linarith⟩
        nlinarith only [v₁, v₂, hi, hi0]
      obtain ⟨f₁, f₂⟩ := hfrac _ _ he₁ (by linarith)
      obtain ⟨f₃, f₄⟩ := hfrac _ _ he₂ (by
        have : 6 * (l : ℝ) / K i = 6 * ((l : ℝ) / K i) := by ring
        rw [this]; linarith)
      have hTail := rank_lower_tail b (q i).coeff hd hPure.2.le hk2 hg2 hkm hgN
        (ρ := 1 / (a.r : ℝ)) (V := S) (B := C₀) (by positivity) f₁ f₂ f₃ f₄ hIn hOut' hcoeff hSpos
        (by nlinarith only [hS, hC₀]) (by rw [hVar]; ring)
      rw [hj] at hTail
      have hRej := reject_after_transition b (s.family i) (hs.1 i).2.2.2.2.1 hPure.2.le hPure.1
        hKm hg hδ.le (hTM.trans (mem_Icc.mp hl).1)
        ((by positivity : 0 < c / b.P).trans_le (hAt l hl))
      have hCard : (0 : ℝ) < (b.rank (-(l : ℤ))).card := by
        have hW := (by positivity : 0 < c / b.P).trans_le (hAt l hl)
        rcases Nat.eq_zero_or_pos (b.rank (-(l : ℤ))).card with h | h
        · simp [Split.W, h] at hW
        · exact_mod_cast h
      have hRej' : (((b.rank (-(l : ℤ))) \ s.family i).card : ℝ) ≤
          1/20 * (b.rank (-(l : ℤ))).card :=
        (div_le_iff₀ hCard).mp (hRej.trans hδ')
      have hCheb := card_large_le (b.rank (-(l : ℤ))) (score (q i).coeff)
        (R := b.P / 2) (τ := 1/500) (by positivity) ((hMom l (hlP l hl)).trans (by
          apply mul_le_mul_of_nonneg_left _ hCard.le
          change 4 * S^2 ≤ _
          have := pow_le_pow_left₀ hSpos.le hSP 2
          nlinarith only [this, hPp]))
      exact accepted_tail_count _ _ _ _ _ hTail hRej' hCheb)
    (fun l hl X hX => by
      obtain ⟨hR, hD, h₁, h₂⟩ := mem_filter.mp hX
      have hoff : (b.offset X : ℝ) = -(l : ℝ) := by
        have := (mem_filter.mp hR).2
        rw [this]; push_cast; rfl
      obtain ⟨i₁, i₂⟩ := abs_le.mp hInt
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      apply precisionLoss_accepted hPp (by positivity) hD
      · unfold PrecisionScore.residual
        rw [hoff]
        linarith [hlu l hl]
      · unfold PrecisionScore.residual
        rw [hoff]
        linarith [(abs_le.mp h₂).1])
  have hE := hBand.trans hCost
  rw [hLcard] at hE
  have hE' : S / 400 * (1/200) * (c / b.P) * (S / 100 / b.P) ≤
      C₁ * ((q i).budget b / b.P) := by
    refine le_trans ?_ hE
    gcongr
    linarith
  have hE'' : S^2 * c ≤ 8000000 * C₁ * (q i).budget b * b.P := by
    have h := mul_le_mul_of_nonneg_right hE' (show 0 ≤ 8000000 * b.P^2 by positivity)
    have e₁ : S / 400 * (1/200) * (c / b.P) * (S / 100 / b.P) * (8000000 * b.P^2) = S^2 * c := by
      field_simp; ring
    have e₂ : C₁ * ((q i).budget b / b.P) * (8000000 * b.P^2) =
        8000000 * C₁ * (q i).budget b * b.P := by field_simp
    rwa [e₁, e₂] at h
  have : S^2 ≤ 8000000 * C₁ / c * (q i).budget b * b.P := by
    have := (le_div_iff₀ hc).mpr hE''
    calc _ ≤ _ := this
      _ = _ := by ring
  exact absurd hBudget (not_lt.mpr this)

end WindowLong
