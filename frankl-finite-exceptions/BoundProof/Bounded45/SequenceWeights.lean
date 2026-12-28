module

public import BoundProof.Bounded45.FixedLocalisation
public import BoundProof.Bounded45.BoundedWindow

@[expose] public section

/-! Convert the density localisation into finite weighted inequalities. -/

namespace Bounded45

open Filter Finset First45
open scoped Topology BigOperators

/-- Bounded ranks and bounded (t/r) leave only (O(r)) labels in the clipped
window. A uniform-layer Markov bound controls the cost of bounding the hit
count on each retained member before applying minimax. -/
theorem weights_of_localisation {s : FamilySequence} {θ T L V ε e γ H : ℝ} {J : ℕ}
    (hγ : 0 < γ) (hε : 0 < ε) (he : 0 < e) (hV : ε < V)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hden : ∀ᶠ i in atTop, V ≤ s.density i)
    (hloc : ∀ᶠ i in atTop, ∃ G ⊆ s.mirrored i,
      (∀ X ∈ G, ∃ j ≤ J, s.r i * j ≤ s.n i - s.t i ∧
        GoodG γ (s.r i) (s.n i) (s.n i - s.t i) (s.n i - s.t i - s.r i * j) H X) ∧
      (((s.mirrored i) \ G).card : ℝ) ≤ (ε / 2) * (s.n i).choose (s.d i)) :
    ∃ L' : ℕ, ∀ᶠ i in atTop, ∃ G ⊆ s.mirrored i, ∃ w : ℕ → ℝ,
      Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ x < s.n i - s.t i - s.r i * L', w x = 0) ∧
      (((s.mirrored i) \ G).card : ℝ) ≤ ε * (s.n i).choose (s.d i) ∧
      (V - ε) * (s.n i).choose (s.d i) ≤ (G.card : ℝ) ∧
      ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range (s.n i), w x) - s.t i) / s.r i + e := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_ge (H / γ)
  let A : ℝ := max T 1 * (max (L + 1) 0 + J + B)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let M : ℝ := max 1 (2 * A / ε)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hAM : A / M ≤ ε / 2 := by
    have hh : 2 * A / ε ≤ M := le_max_right _ _
    rw [div_le_iff₀ hε] at hh
    rw [div_le_iff₀ hM]
    linarith
  obtain ⟨r₀, hweights⟩ := weights_of_bounded_window hγ he hM.le J B hB
  refine ⟨J + B, ?_⟩
  filter_upwards [hdata, hden, hloc, tendsto_atTop.1 hr (max 4 r₀),
    hlambda.eventually_le_const (by linarith : L < L + 1), populationRatio_mem hr hdata]
    with i hi hdi hli hri hla hratio
  rcases hi with ⟨_, _, hkn, hlarge, _, _, hF, hshift, _⟩
  have hr₄ := (le_max_left _ _).trans hri
  have hr₀' : 0 < s.r i := by omega
  have ht : s.t i ≤ s.n i := by omega
  have hn' : 0 < s.n i := by omega
  let n := s.n i
  let d := s.d i
  let N := n - s.t i
  let lo := N - s.r i * (J + B)
  let Z := Ico lo n
  have hZd : Z ⊆ range n := fun x hx => mem_range.mpr (mem_Ico.mp hx).2
  have hd : d ≤ n := Nat.sub_le _ _
  have hFam : Fam (s.r i) (s.t i) n d (s.mirrored i) := fam_co ht hF hshift
  have hcardZ : (Z.card : ℝ) ≤ (s.r i : ℝ) * (max (L + 1) 0 + J + B) := by
    have hz : Z.card ≤ s.t i + s.r i * (J + B) := by
      rw [Nat.card_Ico]
      dsimp [lo, N, n]
      omega
    have hzR : (Z.card : ℝ) ≤ s.t i + (s.r i : ℝ) * (J + B) := by exact_mod_cast hz
    have hrR : (0 : ℝ) < s.r i := by exact_mod_cast hr₀'
    change (s.t i : ℝ) / s.r i ≤ L + 1 at hla
    have htR := (div_le_iff₀ hrR).1 (hla.trans (le_max_left (L + 1) 0))
    linarith
  have hmean : (d : ℝ) * Z.card / n ≤ A := by
    calc
      _ ≤ (d : ℝ) * ((s.r i : ℝ) * (max (L + 1) 0 + J + B)) / n := by gcongr
      _ = s.populationRatio i * (max (L + 1) 0 + J + B) := by
        simp only [FamilySequence.populationRatio, d, n, div_eq_mul_inv]
        ring
      _ ≤ A := mul_le_mul_of_nonneg_right (hratio.2.trans (le_max_left _ _)) (by positivity)
  let E := ((range n).powersetCard d).filter (fun X => M ≤ ((X ∩ Z).card : ℝ))
  have hE : (E.card : ℝ) ≤ ε / 2 * n.choose d := by
    have hmark := windowDiscard_le (d := d) hZd (by simpa only [card_range] using hd) hM
    simp only [card_range] at hmark
    exact hmark.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hmean hM.le).trans hAM) (Nat.cast_nonneg _))
  obtain ⟨G₀, hG₀, hgood, hmiss⟩ := hli
  let G := G₀ \ E
  have hGG : G ⊆ G₀ := sdiff_subset
  have hG := hGG.trans hG₀
  have hDcard : (s.mirrored i).card = (s.F i).card := card_image_of_injective _ co_inj
  have hlayer : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  have hDden : V * (n.choose d : ℝ) ≤ (s.mirrored i).card := by
    rw [hDcard]
    exact (le_div_iff₀ hlayer).mp hdi
  have hmiss' : (((s.mirrored i) \ G).card : ℝ) ≤ ε * (n.choose d : ℝ) := by
    have hcov : (s.mirrored i) \ G ⊆ ((s.mirrored i) \ G₀) ∪ E := by
      intro X hX
      simp only [G, Finset.mem_sdiff, Finset.mem_union] at hX ⊢
      tauto
    have hc : (((s.mirrored i) \ G).card : ℝ) ≤ (((s.mirrored i) \ G₀).card : ℝ) + E.card := by
      exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
    linarith only [hc, hmiss, hE]
  have hcount : (V - ε) * (n.choose d : ℝ) ≤ (G.card : ℝ) := by
    have heq : (((s.mirrored i) \ G).card : ℝ) + G.card = (s.mirrored i).card := by
      exact_mod_cast (card_sdiff_add_card_eq_card hG)
    linarith only [hDden, hmiss', heq]
  have hne : G.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (mul_pos (sub_pos.mpr hV) hlayer).trans_le hcount
  have hcut X (hX : X ∈ G) : ((X \ range lo).card : ℝ) ≤ M := by
    have hsub := hFam.sub X (hG hX)
    have heq : X \ range lo = X ∩ Z := by
      ext x
      simp only [Z, Finset.mem_sdiff, mem_range, not_lt, Finset.mem_inter, mem_Ico]
      exact ⟨fun h => ⟨h.1, h.2, mem_range.mp (hsub h.1)⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [heq]
    by_contra! h
    exact (Finset.mem_sdiff.mp hX).2 (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hFam.sub X (hG hX),
      hFam.card X (hG hX)⟩, h.le⟩)
  obtain ⟨w, hmono, hw, hsupp, htail⟩ := hweights ((le_max_right 4 r₀).trans hri) hr₀'
    (Nat.sub_add_cancel ht) hFam hG hne (fun X hX => hgood X (hGG hX)) hcut
  exact ⟨G, hG, w, hmono, hw, hsupp, hmiss', hcount, htail⟩

/-- The fixed-deficit benchmark and localisation supply a weight system
at each sufficiently late index and for every fixed positive tolerance. -/
theorem fixed_eventually_weights {s : FamilySequence} {θ T c L ε : ℝ} {d : ℕ}
    (hc₁ : 1 ≤ c) (hL : 0 < L) (hε : 0 < ε) (hsmall : 2 * ε < Chord.V d c L)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hd : ∀ᶠ i in atTop, s.d i = d) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) :
    ∀ᶠ i in atTop, ∃ G ⊆ s.mirrored i, ∃ w : ℕ → ℝ,
      Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (((s.mirrored i) \ G).card : ℝ) ≤ ε * (s.n i).choose (s.d i) ∧
      (Chord.V d c L - 2 * ε) * (s.n i).choose (s.d i) ≤ (G.card : ℝ) ∧
      ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range (s.n i), w x) - s.t i) / s.r i + ε := by
  have hε₀ : 0 < ε / 2 := by positivity
  have hden := (fixedBenchmark_lower hc₁ hL hr hlambda hdata hc hd).2 ε hε
  obtain ⟨γ, H, hγ, _, hloc⟩ := fixed_localisation hc₁ hL hε₀ hr hlambda hd hdata hc
  obtain ⟨_, h⟩ := weights_of_localisation hγ hε hε (by linarith : ε < Chord.V d c L - ε)
    hr hlambda hdata hden hloc
  filter_upwards [h] with i hi
  obtain ⟨G, hG, w, hmono, hw, _, hmiss, hcount, hbound⟩ := hi
  refine ⟨G, hG, w, hmono, hw, hmiss, ?_, hbound⟩
  convert hcount using 2
  ring

/-- The corresponding finite systems in the diverging-deficit case.
The support bound is retained for the first sampling limit. -/
theorem diverging_eventually_weights {s : FamilySequence} {θ T c L ε : ℝ}
    (hθ : 0 < θ) (hL : 0 < L) (hε : 0 < ε) (hsmall : 2 * ε < Chord.Vinf c L)
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hd : Tendsto s.d atTop atTop) (hdata : ∀ᶠ i in atTop, s.Eligible θ T i)
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) :
    ∃ L' : ℕ, ∀ᶠ i in atTop, ∃ G ⊆ s.mirrored i, ∃ w : ℕ → ℝ,
      Monotone w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ x < s.n i - s.t i - s.r i * L', w x = 0) ∧
      (((s.mirrored i) \ G).card : ℝ) ≤ ε * (s.n i).choose (s.d i) ∧
      (Chord.Vinf c L - 2 * ε) * (s.n i).choose (s.d i) ≤ (G.card : ℝ) ∧
      ∀ X ∈ G, (∑ x ∈ X, w x) ≤ ((∑ x ∈ range (s.n i), w x) - s.t i) / s.r i + ε := by
  have hε₀ : 0 < ε / 2 := by positivity
  have hden := (poissonBenchmark_lower hθ hL hr hlambda hd hdata hc).2 ε hε
  obtain ⟨J, γ, H, hγ, _, hloc⟩ := diverging_localisation hθ hL hε₀ hr hlambda hd hdata hc
  obtain ⟨L', h⟩ := weights_of_localisation hγ hε hε (by linarith : ε < Chord.Vinf c L - ε)
    hr hlambda hdata hden hloc
  refine ⟨L', ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨G, hG, w, hmono, hw, hsupp, hmiss, hcount, hbound⟩ := hi
  refine ⟨G, hG, w, hmono, hw, hsupp, hmiss, ?_, hbound⟩
  convert hcount using 2
  ring

end Bounded45
