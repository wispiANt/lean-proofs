module

public import Joined.Short.SecondRates
public import Joined.Short.SecondTilt

@[expose] public section

/-! Lemma 28.1: the second case, and the lemma. -/

open Finset Filter Window WindowRanks LastTools
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- Sizes of one part of rate `q`, with `k` selected labels and `q m₀ - z` designations. -/
theorem second_sizes {k m₀ α q θ θ₀ V S r : ℝ} {N z : ℕ} (hr : 8 ≤ r) (hα : 0 < α) (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1 / 8) (hθ₀ : θ₀ ≤ θ^2 / (3 * V)) (hV : 0 < V) (hk : 0 ≤ k) (hm₀ : 0 < m₀)
    (hq : 0 < q) (hq₁ : q ≤ 2 * α) (hq₂ : α ≤ 2 * q) (hrk : r * k ≤ 2 * m₀)
    (hαk : 1 ≤ θ * α * k) (hSk : S^2 ≤ θ₀ * k) (hz₁ : 1000 * (z : ℝ) ≤ r + 1000)
    (hN : (N : ℝ) = q * m₀ - z) :
    ((N : ℝ) + r) / m₀ ≤ 4 * α ∧ (1 - θ) * (q * m₀) ≤ N ∧ (N : ℝ) ≤ q * m₀ ∧
      V * r * S^2 ≤ θ^2 * m₀ := by
  have hr₀ : 0 < r := by linarith
  have hz₀ : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have h₁ : r ≤ 2 * θ * α * m₀ := by
    calc
      r = r * 1 := (mul_one _).symm
      _ ≤ r * (θ * α * k) := by gcongr
      _ = θ * α * (r * k) := by ring
      _ ≤ θ * α * (2 * m₀) := by gcongr
      _ = _ := by ring
  have h₂ : (z : ℝ) ≤ θ * (q * m₀) := by
    have : (z : ℝ) ≤ r / 4 := by linarith
    have h₃ : θ * α * m₀ ≤ θ * (2 * q) * m₀ := by gcongr
    linarith
  refine ⟨?_, by rw [hN]; linarith, by rw [hN]; linarith, ?_⟩
  · rw [div_le_iff₀ hm₀, hN]
    have h₃ : q * m₀ ≤ 2 * α * m₀ := by gcongr
    have h₄ : 2 * θ * α * m₀ ≤ 2 * α * m₀ := by
      have : 0 ≤ α * m₀ := by positivity
      nlinarith
    linarith
  · calc
      _ ≤ V * r * (θ₀ * k) := by gcongr
      _ = V * θ₀ * (r * k) := by ring
      _ ≤ V * (θ^2 / (3 * V)) * (2 * m₀) := by gcongr
      _ = 2 / 3 * (θ^2 * m₀) := by field_simp
      _ ≤ _ := by linarith [show 0 ≤ θ^2 * m₀ by positivity]

/-- The closing arithmetic: the gain of the tilt against the lower bound of the mean. -/
theorem second_arithmetic {G₁ G₂ Q₁ Q₂ I₁ I₂ E T B r α β θ ε ε' V m c₀ : ℝ} (hr₀ : 0 < r)
    (hα : 0 < α) (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 8) (hT : 0 ≤ T) (hβ₁ : (1 - θ) * α ≤ β)
    (hβ₂ : β ≤ 2 * α) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hGQ : G₁ + G₂ ≤ 2 * (Q₁ + Q₂)) (hQV : Q₁ + Q₂ ≤ V * r * T)
    (a₂ : (1 - 3 * θ) * α * G₁ - 30 * θ * α * Q₁ ≤ -I₁)
    (b₂ : (1 - 3 * θ) * β * G₂ - 30 * θ * β * Q₂ ≤ -I₂)
    (hd : m - (I₁ + I₂) / r ≤ ε' * B) (hmean : 0 ≤ m + α * E + ε' * B)
    (hE : E ≤ (1 + 3 * θ) * ((Q₁ + Q₂) / r) + θ * T) (hε' : 0 ≤ ε')
    (hB : B ≤ (1 + 1 / c₀) * (α * T)) (he : ε' * (1 + 1 / c₀) = ε / 4)
    (hθε : θ * (71 * V + 1) ≤ ε / 2) : G₁ + G₂ ≤ Q₁ + Q₂ + ε * r * T := by
  have hθα := mul_pos hθ hα
  have b₂' : (1 - 4 * θ) * α * G₂ - 60 * θ * α * Q₂ ≤ -I₂ := by
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right ?_ hG₂)
      (mul_le_mul_of_nonneg_right ?_ hQ₂)) b₂
    · calc
        (1 - 4 * θ) * α ≤ (1 - 3 * θ) * ((1 - θ) * α) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hβ₁ (by linarith)
    · nlinarith
  have a₂' : (1 - 4 * θ) * α * G₁ - 60 * θ * α * Q₁ ≤ -I₁ := by
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right ?_ hG₁)
      (mul_le_mul_of_nonneg_right ?_ hQ₁)) a₂ <;> nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Q₁ + Q₂ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = G₁ + G₂ := ⟨_, rfl⟩
  have k₁ := mul_le_mul_of_nonneg_left hE hα.le
  have k₂ := mul_le_mul_of_nonneg_left hB hε'
  rw [← mul_assoc, he] at k₂
  have k₄ : ((1 - 4 * θ) * α * G - 60 * θ * α * Q) / r ≤
      α * ((1 + 3 * θ) * (Q / r) + θ * T) + ε / 2 * (α * T) := by
    have h₁ : ((1 - 4 * θ) * α * G - 60 * θ * α * Q) / r ≤ -(I₁ + I₂) / r := by
      gcongr
      rw [hG, hQ]; linarith
    rw [neg_div] at h₁
    rw [← hQ] at k₁
    linarith
  have k₅ : (1 - 4 * θ) * G - 60 * θ * Q ≤ (1 + 3 * θ) * Q + (θ + ε / 2) * (r * T) := by
    rw [div_le_iff₀ hr₀] at k₄
    have e : (α * ((1 + 3 * θ) * (Q / r) + θ * T) + ε / 2 * (α * T)) * r =
        α * ((1 + 3 * θ) * Q + (θ + ε / 2) * (r * T)) := by field_simp; ring
    rw [e] at k₄
    refine le_of_mul_le_mul_left ?_ hα
    linarith
  rw [← hQ] at hQV hGQ ⊢
  rw [← hG] at hGQ ⊢
  have k₆ : θ * (71 * Q) ≤ θ * (71 * (V * r * T)) := by gcongr
  have k₇ := mul_le_mul_of_nonneg_right hθε (show 0 ≤ r * T by positivity)
  have k₈ := mul_le_mul_of_nonneg_left hGQ (show 0 ≤ 4 * θ by positivity)
  linarith

set_option maxHeartbeats 1600000 in
/-- The second case of Lemma 28.1, `α S² ≥ c₀`. -/
theorem biasedGain_of_summary (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : ClipSummary s K S M L μ c) {F : Filter ℕ} (hF : F ≤ atTop) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbig : ∀ᶠ i in F, c₀ ≤ (Split.pure (s.params i) (K i)).α * (S i)^2) :
    BiasedGain s K S c F := by
  classical
  intro A hA₁ δ hδ₀ hδ ε hε
  obtain ⟨V, hV, hsq⟩ := h.square
  obtain ⟨z, hz, hdes⟩ := h.designation
  let θ := min (1 / 8) (ε / (2 * (71 * V + 1)))
  have hθ : 0 < θ := by positivity
  have hθ₁ : θ ≤ 1 / 8 := min_le_left _ _
  have hθε : θ * (71 * V + 1) ≤ ε / 2 := by
    have : θ ≤ ε / (2 * (71 * V + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let ε' := ε / (4 * (1 + 1 / c₀))
  have hε' : 0 < ε' := by positivity
  let D := 1 / δ + 64 * V + 1
  have hD : 1 ≤ D := by dsimp only [D]; linarith [show 0 < 1 / δ by positivity]
  let θ₀ := min (θ / (12 * A)) (min (1 / (16 * A)) (min (θ^2 / (3 * V)) (1 / 2)))
  have hθ₀ : 0 < θ₀ := by positivity
  filter_upwards [hF hP, hF h.centred, hF hsq, hF hz, hF (h.mean_lower ε' hε'),
    hF (hdes D hD ε' hε'), hF (cutoff_second hs hc₁ hP hA hS hSH h.toLinearCutoff hθ
      (hθ₁.trans (by norm_num))), hF (basic_rates hs hc₁ hP hA hS hSH hθ₀), hbig,
    second_rates hs hc₁ hP hA hS hSH hF hc₀ hbig hθ]
    with i hPi hcen hsq hz hmean hdes hsec hR hbig hrat
  intro y
  let b := Split.pure (s.params i) (K i)
  let P := initialSegment (s.params i).n b.m
  let r := (s.params i).r
  obtain ⟨hr8, hα, hβ, hin, hout, ht, htu, hslope, hsmall, hSK, hSg, hm', hN'⟩ := hR
  obtain ⟨hab, hαK, hαg⟩ := hrat
  change (8 : ℝ) ≤ r at hr8
  change 0 < b.α at hα
  change 0 < b.β at hβ
  change (r : ℝ) * b.K = (1 - b.α) * b.m at hin
  change (r : ℝ) * b.g = (1 + b.β) * b.N at hout
  change ((s.params i).t : ℝ) = b.α * b.m at ht
  change ((s.params i).t : ℝ) + ((s.params i).u.toNat : ℝ) = b.β * b.N at htu
  change (b.α + b.β) * S i ≤ θ₀ at hslope
  change b.α + b.β ≤ θ₀ at hsmall
  change (S i)^2 ≤ θ₀ * b.K at hSK
  change (S i)^2 ≤ θ₀ * b.g at hSg
  change (0 : ℝ) < b.m at hm'
  change (0 : ℝ) < b.N at hN'
  change |b.β - b.α| ≤ θ * b.α at hab
  change 1 ≤ θ * b.α * b.K at hαK
  change 1 ≤ θ * b.α * b.g at hαg
  change c₀ ≤ b.α * (S i)^2 at hbig
  have hr₀ : (0 : ℝ) < r := by linarith
  have hSi := hS i
  have hS₀ : 0 < S i := by linarith
  have hA₀ : 0 < A := by linarith
  have hθ₀₁ : θ₀ ≤ θ / (12 * A) := min_le_left _ _
  have hθ₀₂ : θ₀ ≤ 1 / (16 * A) := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₀₃ : θ₀ ≤ θ^2 / (3 * V) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hθ₀₄ : θ₀ ≤ 1 / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ab₁, ab₂⟩ := abs_le.mp hab
  have hβα : b.β ≤ 2 * b.α := by nlinarith
  have hαβ : (1 - θ) * b.α ≤ b.β := by linarith
  have cP : P.card = b.m := card_initialSegment hPi.2.le
  have cQ : Pᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, cP]; rfl
  have cP' : (P.card : ℝ) = b.m := by rw [cP]
  have cQ' : (Pᶜ.card : ℝ) = b.N := by rw [cQ]
  have hneP : P.Nonempty := card_pos.mp (by rw [cP]; exact_mod_cast hm')
  have hneQ : Pᶜ.Nonempty := card_pos.mp (by rw [cQ]; exact_mod_cast hN')
  obtain ⟨z₁, z₂⟩ := signedCoeff_centred hcen
  have hsqA (A₀ : Row (s.params i).n) : ∑ x ∈ A₀, (y x)^2 ≤ V * r * (S i)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
    simpa only [y, signedCoeff_sq] using hsq
  let B := budgetTwo b (S i)
  have hB₀ : b.α * (S i)^2 ≤ B := by change _ ≤ 1 + _; linarith
  have hB₁ : B ≤ (1 + 1 / c₀) * (b.α * (S i)^2) := by
    have : 1 ≤ 1 / c₀ * (b.α * (S i)^2) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₀, one_mul]; exact hbig
    change 1 + b.α * (S i)^2 ≤ _
    linarith
  -- slopes
  have slope₁ {q : ℝ} (hq : 0 < q) (hq' : q ≤ b.α + b.β) : 12 * q * (A * S i) ≤ θ := by
    have h₁ : q * S i ≤ θ / (12 * A) :=
      ((mul_le_mul_of_nonneg_right hq' hS₀.le).trans hslope).trans hθ₀₁
    rw [le_div_iff₀ (by positivity)] at h₁; linarith
  have slope₂ : 16 * b.α * (A * S i) ≤ 1 := by
    have h₁ : b.α * S i ≤ 1 / (16 * A) :=
      ((mul_le_mul_of_nonneg_right (by linarith) hS₀.le).trans hslope).trans hθ₀₂
    rw [le_div_iff₀ (by positivity)] at h₁; linarith
  have hz₁ : 1000 * (z i : ℝ) ≤ r + 1000 := by exact_mod_cast hz.1
  let N₁ := (s.params i).t - z i
  let N₂ := (s.params i).t + (s.params i).u.toNat - z i
  have hN₁ : (N₁ : ℝ) = b.α * b.m - z i := by
    rw [← ht]; exact Nat.cast_sub hz.2
  have hN₂ : (N₂ : ℝ) = b.β * b.N - z i := by
    rw [← htu, ← Nat.cast_add]; exact Nat.cast_sub (hz.2.trans (Nat.le_add_right _ _))
  obtain ⟨p₁, p₂, p₃, p₄⟩ := second_sizes hr8 hα hθ hθ₁ hθ₀₃ hV (Nat.cast_nonneg _)
    hm' hα (by linarith) (by linarith) (by rw [hin]; nlinarith) hαK hSK hz₁ hN₁
  obtain ⟨q₁, q₂, q₃, q₄⟩ := second_sizes hr8 hα hθ hθ₁ hθ₀₃ hV (Nat.cast_nonneg _)
    hN' hβ hβα
    (by nlinarith) (by rw [hout]; nlinarith) hαg hSg hz₁ hN₂
  let f := cutBias δ (A * S i) y
  let w x := 1 - f x
  obtain ⟨a₁, a₂⟩ := second_tilt P hneP y z₁ (r := r) (N := N₁) (A := A) (S := S i) (V := V)
    (δ := δ) (θ := θ) (α := b.α) (α' := b.α) (B := B) (D := D) hA₁ hSi hV.le hδ₀ hδ hθ hθ₁
    hα hα (by rw [cP']; exact p₁) slope₂ (by linarith [slope₁ hα (by linarith),
      (show 0 < b.α * (A * S i) by positivity)])
    (by rw [cP']; exact p₂) (by rw [cP']; exact p₃)
    (by
      have : (N₁ : ℝ) ≤ P.card := by
        rw [cP']; exact p₃.trans (mul_le_of_le_one_left hm'.le (by linarith))
      exact_mod_cast this) (hsqA _) (by rw [cP']; exact p₄) hB₀ rfl
  obtain ⟨b₁, b₂⟩ := second_tilt Pᶜ hneQ y z₂ (r := r) (N := N₂) (A := A) (S := S i) (V := V)
    (δ := δ) (θ := θ) (α := b.α) (α' := b.β) (B := B) (D := D) hA₁ hSi hV.le hδ₀ hδ hθ hθ₁
    hα hβ (by rw [cQ']; exact q₁) slope₂ (by linarith [slope₁ hβ (by linarith),
      (show 0 < b.β * (A * S i) by positivity)])
    (by rw [cQ']; exact q₂) (by rw [cQ']; exact q₃)
    (by
      have : (N₂ : ℝ) ≤ Pᶜ.card := by
        rw [cQ']; exact q₃.trans (mul_le_of_le_one_left hN'.le (by linarith))
      exact_mod_cast this) (hsqA _) (by rw [cQ']; exact q₄) hB₀ rfl
  have hd := hdes w N₁ N₂ (Or.inl rfl) (Or.inl rfl) a₁ b₁
  rw [sum_partInclusion] at hd
  change μ i - (∑ x ∈ P, y x * wincl P w N₁ {x} + ∑ x ∈ Pᶜ, y x * wincl Pᶜ w N₂ {x}) / r ≤
    ε' * B at hd
  have fac := cutBias_facts hδ₀ hδ (show 1 ≤ A * S i by nlinarith) y
  have hGs : ∑ x ∈ P, y x * f x + ∑ x ∈ Pᶜ, y x * f x =
      ∑ x ∈ univ.filter (fun x => |y x| ≤ A * S i), y x * bias δ (y x) := by
    rw [sum_filter]
    refine (sum_add_sum_compl P _).trans (sum_congr rfl fun x _ => ?_)
    simp only [f, cutBias]; split_ifs <;> simp
  have hQs : ∑ x ∈ P, (y x)^2 + ∑ x ∈ Pᶜ, (y x)^2 = ∑ x, (y x)^2 := sum_add_sum_compl P _
  have hQc : ∑ x, (c i x)^2 = ∑ x, (y x)^2 := by simp only [y, signedCoeff_sq]
  rw [hQc, ← hQs] at hsec
  rw [← hGs, ← hQs]
  refine second_arithmetic hr₀ hα hθ hθ₁ (sq_nonneg (S i)) hαβ hβα
    (sum_nonneg fun x _ => (fac x).2.2.2.2.1) (sum_nonneg fun x _ => (fac x).2.2.2.2.1)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) ?_
    (hQs.trans_le (hsqA univ)) a₂ b₂ hd hmean hsec hε'.le hB₁ ?_ hθε
  · rw [hQs, mul_sum]
    exact (sum_add_sum_compl P _).trans_le (sum_le_sum fun x _ => (fac x).2.2.2.2.2)
  · dsimp only [ε']; field_simp

/-- **Lemma 28.1**, from Summary 27.2. -/
theorem lemma_28_1 (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : ClipSummary s K S M L μ c) : RoundedCoefficients s K S c := by
  have hL := large_of_linear hs hc₁ hP hA (Eventually.of_forall hS) hSH h.toLinearCutoff h.fourth
  intro ε hε
  by_contra hcon
  -- an ultrafilter on which the conclusion fails
  obtain ⟨F, hF, hbad⟩ : ∃ F : Ultrafilter ℕ, (F : Filter ℕ) ≤ atTop ∧ ∀ᶠ i in (F : Filter ℕ),
      ¬ ∑ x, (c i x - roundedCoeff (Split.pure (s.params i) (K i)).m (c i) x)^2 ≤
        ε * (s.params i).r * (S i)^2 := by
    let bad : Set ℕ := {i | ¬ ∑ x, (c i x -
      roundedCoeff (Split.pure (s.params i) (K i)).m (c i) x)^2 ≤ ε * (s.params i).r * (S i)^2}
    have hfreq : ∃ᶠ i in atTop, i ∈ bad := not_eventually.mp hcon
    have hne : ((atTop : Filter ℕ) ⊓ 𝓟 bad).NeBot := frequently_mem_iff_neBot.mp hfreq
    refine ⟨Ultrafilter.of (atTop ⊓ 𝓟 bad), (Ultrafilter.of_le _).trans inf_le_left, ?_⟩
    exact ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self bad)
  have good : ∀ᶠ i in (F : Filter ℕ),
      ∑ x, (c i x - roundedCoeff (Split.pure (s.params i) (K i)).m (c i) x)^2 ≤
        ε * (s.params i).r * (S i)^2 := by
    by_cases hsm : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in (F : Filter ℕ),
        (Split.pure (s.params i) (K i)).α * (S i)^2 ≤ δ
    · refine rounded_first hF (hF h.ceiling) hL (fun ε hε => ?_)
        (noNegative_of_summary hs hc₁ hP hA hS hSH h hF hsm) ε hε
      obtain ⟨δ, hδ, hi⟩ := h.integral ε hε
      filter_upwards [hF hi, hsm δ hδ] with i hi hα using hi hα
    · push Not at hsm
      obtain ⟨c₀, hc₀, hsm⟩ := hsm
      have hbig : ∀ᶠ i in (F : Filter ℕ), c₀ ≤ (Split.pure (s.params i) (K i)).α * (S i)^2 :=
        hsm.mono fun _ h => le_of_lt (by simpa using h)
      exact rounded_second hF hS (hF h.ceiling) h.square hL
        (biasedGain_of_summary hs hc₁ hP hA hS hSH h hF hc₀ hbig) ε hε
  obtain ⟨i, h₁, h₂⟩ := (good.and hbad).exists
  exact h₂ h₁

end WindowShort
