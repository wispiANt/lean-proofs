module

public import Joined.Short.Summary

@[expose] public section

/-! Lemma 28.1, first case: no moderately negative coefficients when `α S²` is small. -/

open Finset Filter Window WindowRanks LastTools
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- Second moment of the cutoff from its fourth moment. -/
theorem second_of_fourth (h : FourthMoment s K S M L) (hS : ∀ᶠ i in atTop, 1 ≤ S i) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) ≤ F * (S i)^2 := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨1 + F, by linarith, ?_⟩
  filter_upwards [h, hS] with i h hS
  let b := Split.pure (s.params i) (K i)
  have hS₀ : 0 < S i := by linarith
  have hpt (t : ℝ) : t^2 ≤ (S i)^2 * 1 + 1 / (S i)^2 * t^4 := by
    have e : (S i)^2 * 1 + 1 / (S i)^2 * t^4 - t^2 =
        ((S i)^2 - t^2 / 2)^2 / (S i)^2 + 3 / 4 * t^4 / (S i)^2 := by field_simp; ring
    have : 0 ≤ ((S i)^2 - t^2 / 2)^2 / (S i)^2 + 3 / 4 * t^4 / (S i)^2 := by positivity
    linarith
  have h₁ : expectation (univ : Finset (ChainOrders b)) (fun _ => (1 : ℝ)) = 1 := by
    unfold expectation
    rw [sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast univ_nonempty.card_pos.ne'
  refine (expectation_mono' fun o _ => hpt _).trans ?_
  rw [expectation_add', expectation_mul', expectation_mul', h₁]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / (S i)^2 by positivity)
  have e : 1 / (S i)^2 * (F * (S i)^4) = F * (S i)^2 := by field_simp
  linarith

theorem alpha_nonneg {a : Parameters} {K : ℕ} (h : 0 < width a K) : 0 ≤ (Split.pure a K).α := by
  have hm : (0 : ℝ) < (Split.pure a K).m := by exact_mod_cast h
  have e : (Split.pure a K).α = (a.t : ℝ) / (Split.pure a K).m := by
    unfold Split.α Split.a
    have : ((Split.pure a K).m : ℝ) = a.t + a.r * K := by
      change ((width a K : ℕ) : ℝ) = _; unfold width; push_cast; ring
    rw [eq_div_iff hm.ne', sub_mul, one_mul]
    change _ - (a.r : ℝ) * ((K : ℝ) / _) * _ = _
    rw [mul_assoc, div_mul_cancel₀ _ hm.ne', this]; ring
  rw [e]; positivity

set_option maxHeartbeats 1000000 in
/-- The adverse coefficients of one of the two parts, `inside` or not. -/
theorem adverse_part (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : ClipSummary s K S M L μ c) (inside : Bool) {A ε : ℝ} (hA₁ : 1 ≤ A) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let P := initialSegment (s.params i).n b.m
      b.α * (S i)^2 ≤ δ →
        ∑ x ∈ (if inside then P else Pᶜ), (adverse (A * S i) (signedCoeff b.m (c i)) x)^2 ≤
          ε * (s.params i).r * (S i)^2 := by
  classical
  obtain ⟨V, hV, hsq⟩ := h.square
  obtain ⟨F, hF, hsec⟩ := second_of_fourth h.fourth (Eventually.of_forall hS)
  obtain ⟨z, hz, hdes⟩ := h.designation
  let D := 6 * A + 36 * V + 1
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  let κ := 1 / (2000 * A * (4 + 2 * V))
  have hκ : 0 < κ := by positivity
  let η := κ * ε / 8
  have hη : 0 < η := by positivity
  let δ := min 1 (κ * ε / (4 * F))
  refine ⟨δ, by positivity, ?_⟩
  filter_upwards [hP, h.centred, hsq, hsec, h.mean_lower η hη, hdes D hD η hη,
    sampling_fractions hs hc₁ hP hA (Eventually.of_forall hS) hSH,
    hs.2.1.eventually_ge_atTop (⌈2000 * A⌉₊)] with i hPi hcen hsq hsec hmean hdes hfr hrA
  intro b P hα
  let y := signedCoeff b.m (c i)
  let r := (s.params i).r
  obtain ⟨hr₀, hK₂, hg₂, hm₀, hN₀, hK, hg, hρ₁, hρ₂, hκ₁, hκ₂⟩ := hfr
  change (0 : ℝ) < r at hr₀
  have hSi := hS i
  have hS₀ : 0 < S i := by linarith
  have hmR : (0 : ℝ) < b.m := by exact_mod_cast hm₀
  have hNR : (0 : ℝ) < b.N := by exact_mod_cast hN₀
  have cP : P.card = b.m := card_initialSegment hPi.2.le
  have cQ : Pᶜ.card = b.N := by rw [card_compl, Fintype.card_fin, cP]; rfl
  have hα₀ : 0 ≤ b.α := alpha_nonneg hm₀
  have hα' : b.α * (S i)^2 ≤ δ := hα
  -- number of marks
  let N := ⌊(r : ℝ) / (500 * A)⌋₊
  have hrA' : 2000 * A ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hrA)
  have hN₁ : (N : ℝ) ≤ r / (500 * A) := Nat.floor_le (by positivity)
  have hbig : 4 ≤ (r : ℝ) / (500 * A) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hN₂ : (r : ℝ) / (1000 * A) ≤ N := by
    have h₁ := Nat.lt_floor_add_one ((r : ℝ) / (500 * A))
    have e : (r : ℝ) / (1000 * A) = r / (500 * A) / 2 := by field_simp; norm_num
    rw [e]
    change _ < (N : ℝ) + 1 at h₁
    linarith
  have hN₃ : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hN₅ : 500 * N ≤ r := by
    have h₁ : (N : ℝ) ≤ r / 500 := hN₁.trans (by gcongr; linarith)
    rw [le_div_iff₀ (by norm_num)] at h₁
    exact_mod_cast (show 500 * (N : ℝ) ≤ r by linarith)
  obtain ⟨z₁, z₂⟩ := signedCoeff_centred hcen
  -- the sizes of a part with `k` selected labels
  have sizes {k D₀ : ℕ} (hk : 2 ≤ k) (hD₀ : 0 < D₀) (hkD : k ≤ D₀) (h₁ : (k : ℝ) / D₀ ≤ 3 / r)
      (h₂ : 1 / (4 * (r : ℝ)) ≤ (k : ℝ) * (D₀ - k) / (D₀ * (D₀ - 1))) :
      (r : ℝ) * k ≤ 3 * D₀ ∧ (D₀ : ℝ) ≤ 4 * r * k := by
    have hD' : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hkD' : (k : ℝ) ≤ D₀ := by exact_mod_cast hkD
    constructor
    · rw [div_le_div_iff₀ hD' hr₀] at h₁; linarith
    · have h₃ : (k : ℝ) * (D₀ - k) / (D₀ * (D₀ - 1)) ≤ k / D₀ := by
        rw [div_le_div_iff₀ (by nlinarith) hD']
        have : 0 ≤ (k : ℝ) * D₀ * (k - 1) := by
          have : 0 ≤ (k : ℝ) - 1 := by linarith
          positivity
        nlinarith
      have h₄ := h₂.trans h₃
      rw [div_le_div_iff₀ (by positivity) hD'] at h₄
      linarith
  have hsq' (A₀ : Row (s.params i).n) : ∑ x ∈ A₀, (y x)^2 ≤ V * r * (S i)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
    simpa only [y, signedCoeff_sq] using hsq
  have hNr : N ≤ r := by omega
  have cap {k D₀ : ℕ} (hk : 2 ≤ k) (h₁ : (r : ℝ) * k ≤ 3 * D₀) : N ≤ D₀ := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have : 500 * (N : ℝ) ≤ r := by exact_mod_cast hN₅
    exact_mod_cast (show (N : ℝ) ≤ D₀ by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  -- the budget
  have hB : budgetTwo b (S i) ≤ 2 := by
    unfold budgetTwo
    linarith [min_le_left 1 (κ * ε / (4 * F))]
  have hB₁ : 1 ≤ budgetTwo b (S i) := by
    unfold budgetTwo; linarith [mul_nonneg hα₀ (sq_nonneg (S i))]
  have hmono {n : ℕ} {A₀ : Row n} {w : Fin n → ℝ} (h : PartTilt A₀ r w N D (D / S i)) :
      PartTilt A₀ r w N D (D * budgetTwo b (S i) / S i) :=
    ⟨h.lower, h.osc, h.square.trans (by gcongr; nlinarith)⟩
  have hmean' : -(κ * ε / 2) ≤ μ i := by
    have h₁ : b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) ≤ κ * ε / 4 := by
      refine (mul_le_mul_of_nonneg_left hsec hα₀).trans ?_
      have : F * (b.α * (S i)^2) ≤ F * (κ * ε / (4 * F)) :=
        mul_le_mul_of_nonneg_left (hα'.trans (min_le_right _ _)) hF.le
      have e : F * (κ * ε / (4 * F)) = κ * ε / 4 := by field_simp
      rw [e] at this
      linarith
    have h₂ : η * budgetTwo b (S i) ≤ κ * ε / 4 := by
      refine (mul_le_mul_of_nonneg_left hB hη.le).trans (le_of_eq ?_)
      dsimp only [η]; ring
    change 0 ≤ μ i + b.α * _ + η * budgetTwo b (S i) at hmean
    linarith
  -- conclusion from the gain
  have finish {Q G : ℝ} (hQ : κ * Q / (S i)^2 ≤ -G)
      (hG : μ i - G / r ≤ η * budgetTwo b (S i)) : Q ≤ ε * r * (S i)^2 := by
    have h₂ : η * budgetTwo b (S i) ≤ κ * ε / 4 := by
      refine (mul_le_mul_of_nonneg_left hB hη.le).trans (le_of_eq ?_)
      dsimp only [η]; ring
    have h₃ : -G / r ≤ κ * ε := by
      have : 0 < κ * ε := by positivity
      rw [neg_div]; linarith
    rw [div_le_iff₀ hr₀] at h₃
    have h₄ := hQ.trans h₃
    rw [div_le_iff₀ (by positivity)] at h₄
    have : κ * Q ≤ κ * (ε * r * (S i)^2) := by linarith
    exact le_of_mul_le_mul_left this hκ
  cases inside
  · -- outside
    obtain ⟨q₁, q₂⟩ := sizes hg₂ hN₀ hg hρ₂ hκ₂
    have hne : Pᶜ.Nonempty := card_pos.mp (by rw [cQ]; exact hN₀)
    obtain ⟨t₁, t₂⟩ := first_tilt Pᶜ hne y z₂ (A := A) (S := S i) (V := V) (r := r) (k := b.g)
      hA₁ hSi hV.le (one_le_two.trans hg₂) (by exact_mod_cast hr₀) (by rw [cQ]; exact q₁)
      (by rw [cQ]; exact q₂) (hsq' _) hN₃ (by rw [cQ]; exact cap hg₂ q₁) hN₁ hN₂
    let w (x : Fin (s.params i).n) :=
      if x ∈ Pᶜ then 1 + (b.g : ℝ) / (S i)^2 * adverse (A * S i) y x else 1
    have hw (x) (hx : x ∈ Pᶜ) : w x = 1 + (b.g : ℝ) / (S i)^2 * adverse (A * S i) y x := if_pos hx
    have t₁' : PartTilt Pᶜ r w N D (D / S i) := by
      refine ⟨fun x hx => ?_, fun x hx z hz => ?_, ?_⟩
      · rw [hw x hx]; exact t₁.lower x hx
      · rw [hw x hx, hw z hz]; exact t₁.osc x hx z hz
      · rw [sum_congr rfl fun x hx => by rw [hw x hx]]; exact t₁.square
    have hinc (x : Fin (s.params i).n) : wincl Pᶜ w N {x} = wincl Pᶜ
        (fun x => 1 + (b.g : ℝ) / (S i)^2 * adverse (A * S i) y x) N {x} := by
      unfold wincl wmean es
      congr 1 <;> refine sum_congr rfl fun T hT => ?_
      · rw [prod_congr rfl fun x hx => hw x ((mem_powersetCard.mp hT).1 hx)]
      · exact prod_congr rfl fun x hx => hw x ((mem_powersetCard.mp hT).1 hx)
    have hd := hdes w 0 N (Or.inr (by omega)) (Or.inr hN₅)
      (partTilt_trivial _ _ _ hD fun x hx => if_neg fun h => mem_compl.mp h hx) (hmono t₁')
    rw [sum_partInclusion, sum_eq_zero fun x _ => by rw [wincl_zero, mul_zero], zero_add] at hd
    simp only [Bool.false_eq_true, if_false]
    refine finish (G := ∑ x ∈ Pᶜ, y x * wincl Pᶜ w N {x}) ?_ hd
    simp only [hinc]
    exact t₂
  · obtain ⟨q₁, q₂⟩ := sizes hK₂ hm₀ hK hρ₁ hκ₁
    have hne : P.Nonempty := card_pos.mp (by rw [cP]; exact hm₀)
    obtain ⟨t₁, t₂⟩ := first_tilt P hne y z₁ (A := A) (S := S i) (V := V) (r := r) (k := b.K)
      hA₁ hSi hV.le (one_le_two.trans hK₂) (by exact_mod_cast hr₀) (by rw [cP]; exact q₁)
      (by rw [cP]; exact q₂) (hsq' _) hN₃ (by rw [cP]; exact cap hK₂ q₁) hN₁ hN₂
    let w (x : Fin (s.params i).n) :=
      if x ∈ P then 1 + (b.K : ℝ) / (S i)^2 * adverse (A * S i) y x else 1
    have hw (x) (hx : x ∈ P) : w x = 1 + (b.K : ℝ) / (S i)^2 * adverse (A * S i) y x := if_pos hx
    have t₁' : PartTilt P r w N D (D / S i) := by
      refine ⟨fun x hx => ?_, fun x hx z hz => ?_, ?_⟩
      · rw [hw x hx]; exact t₁.lower x hx
      · rw [hw x hx, hw z hz]; exact t₁.osc x hx z hz
      · rw [sum_congr rfl fun x hx => by rw [hw x hx]]; exact t₁.square
    have hinc (x : Fin (s.params i).n) : wincl P w N {x} = wincl P
        (fun x => 1 + (b.K : ℝ) / (S i)^2 * adverse (A * S i) y x) N {x} := by
      unfold wincl wmean es
      congr 1 <;> refine sum_congr rfl fun T hT => ?_
      · rw [prod_congr rfl fun x hx => hw x ((mem_powersetCard.mp hT).1 hx)]
      · exact prod_congr rfl fun x hx => hw x ((mem_powersetCard.mp hT).1 hx)
    have hd := hdes w N 0 (Or.inr hN₅) (Or.inr (by omega)) (hmono t₁')
      (partTilt_trivial _ _ _ hD fun x hx => if_neg (mem_compl.mp hx))
    rw [sum_partInclusion, sum_eq_zero (s := (initialSegment (s.params i).n b.m)ᶜ)
      fun x _ => by rw [wincl_zero, mul_zero], add_zero] at hd
    simp only [if_true]
    refine finish (G := ∑ x ∈ P, y x * wincl P w N {x}) ?_ hd
    simp only [hinc]
    exact t₂

/-- The outcome of the first case of Lemma 28.1 along a filter on which `α S² → 0`. -/
theorem noNegative_of_summary (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : ClipSummary s K S M L μ c) {F : Filter ℕ} (hF : F ≤ atTop)
    (hα : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in F, (Split.pure (s.params i) (K i)).α * (S i)^2 ≤ δ) :
    NoNegative s K S c F := by
  intro A hA₁ ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := adverse_part hs hc₁ hP hA hS hSH h true hA₁ (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := adverse_part hs hc₁ hP hA hS hSH h false hA₁ (half_pos hε)
  filter_upwards [hF h₁, hF h₂, hα δ₁ hδ₁, hα δ₂ hδ₂] with i h₁ h₂ hα₁ hα₂
  have h₁ := h₁ hα₁
  have h₂ := h₂ hα₂
  simp only [if_true, Bool.false_eq_true, if_false] at h₁ h₂
  have e : ∑ x ∈ univ.filter (fun x => -(A * S i) ≤
      signedCoeff (Split.pure (s.params i) (K i)).m (c i) x ∧
      signedCoeff (Split.pure (s.params i) (K i)).m (c i) x ≤ -(1 / 2)),
        (signedCoeff (Split.pure (s.params i) (K i)).m (c i) x)^2 =
      ∑ x, (adverse (A * S i) (signedCoeff (Split.pure (s.params i) (K i)).m (c i)) x)^2 := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold adverse
    split_ifs <;> ring
  change ∑ x ∈ _, _ ≤ _
  rw [e, ← sum_add_sum_compl (initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m)]
  linarith

end WindowShort
