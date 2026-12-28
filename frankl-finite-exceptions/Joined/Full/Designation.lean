module

public import Joined.Full.Errors
public import Joined.Full.Fields

@[expose] public section

/-! 25.3(b) and the last sentence of 27.2: the designation bound. First a fixed number `q` of
groups, then `q → ∞` slowly. -/

open Finset Filter Window WindowTree WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowFull

variable {s : Sequence} {K : ℕ → ℕ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ} {c₁ : ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- The bound for one index, with `z = 8 r / q + 1` slots of each kind left free. -/
def DesignatedAt (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (μ : ℕ → ℝ)
    (c : (i : ℕ) → Fin (s.params i).n → ℝ) (q : ℕ) (D E : ℝ) (i : ℕ) : Prop :=
  let a := s.params i
  let b := Split.pure a (K i)
  let P := initialSegment a.n b.m
  let τ := D * budgetTwo b (S i) / S i
  let z := 8 * a.r / q + 1
  z ≤ a.t ∧ 1000000 ≤ a.r ∧
  ∀ (w : Fin a.n → ℝ) (N₁ N₂ : ℕ), N₁ ≤ a.t - z → N₂ ≤ a.t + a.u.toNat - z →
    PartTilt P a.r w N₁ D τ → PartTilt Pᶜ a.r w N₂ D τ →
    μ i - (∑ x, signedCoeff b.m (c i) x * partInclusion b w N₁ N₂ x) / a.r ≤
      E * budgetTwo b (S i)

theorem designated_fixed (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : ClipFields s K S M L μ c)
    (hML : Tendsto (fun i => (M i : ℝ) / L i) atTop atTop) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hR : ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      (L i : ℝ) * b.reject (s.family i) (L i) ≤ C₀ * budgetTwo b (S i))
    (q : ℕ) (hq : 8000 < q) (D : ℝ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, DesignatedAt s K S μ c q D ((8 + 640 * C₀) / q + ε) i := by
  obtain ⟨C, c', κ, κ', δ₀, k₀, hC, hc', hκ, hκ', hδ₀, hcore⟩ := core_index q hq
  obtain ⟨V, hV, hpre⟩ := fields_prefix hs hc₁ hP hA hS hSH h
  have hD₀ : 0 < D := by linarith
  let A := tiltConstant D
  have hA₀ : 0 < A := tiltConstant_pos hD₀
  let T₀ := Real.sqrt (2 * A) * D * 2
  have hT₀ : 0 ≤ T₀ := by positivity
  let B₀ := ⌈4 / κ⌉₊
  have hB₀ : 2 ≤ (κ/2) * B₀ := by
    have h₁ : 4 / κ ≤ B₀ := Nat.le_ceil _
    rw [div_le_iff₀ hκ] at h₁
    linarith
  obtain ⟨η₁, hη₁, hsmall⟩ := small_missing (h := 2.01) T₀ hκ hκ' hδ₀ (by norm_num)
  obtain ⟨η₂, hη₂, hfail⟩ := failure_eventual C c' T₀ A D C₀ B₀ q hC hc' hA₀.le hD₀.le hC₀
    (by omega) (ε / 3) (by positivity)
  obtain ⟨η₃, hη₃, hrows⟩ := rows_eventual A D V hA₀.le hD₀.le hV.le (ε / 3) (by positivity)
  have hL₁ : ∀ᶠ i in atTop, 1 ≤ L i := by
    filter_upwards [h.wide 1] with i hw
    have : (1 : ℝ) < L i := by linarith [hS i]
    exact_mod_cast this.le
  have hclip : ∀ᶠ i in atTop, 4 * q * L i ≤ M i := by
    filter_upwards [hL₁, hML.eventually_ge_atTop (4 * q : ℝ)] with i hl hm
    have hl' : (1 : ℝ) ≤ L i := by exact_mod_cast hl
    rw [le_div_iff₀ (by linarith)] at hm
    exact_mod_cast hm
  filter_upwards [rooms_eventually hs hc₁ hP hA hS h hML q k₀ hq 2.01, hpre, hR,
    curvature_eventually hA h q 2.01 hclip (ε / 3) (by positivity),
    missing_eventually hs hc₁ hP hA hS h (min η₁ η₂) (by positivity),
    slots_eventually hs hc₁ hP hA hS hSH (min (1/24) η₃) (by positivity),
    fields_residual hs hc₁ hP hA h η₃ hη₃] with i hroom hpre hR hcur hmiss hslot hres
  let a := s.params i
  let b := Split.pure a (K i)
  let B := budgetTwo b (S i)
  obtain ⟨hm₁, hm₂⟩ := hmiss
  obtain ⟨hα, hαS, hρ₁, hρ₂, hfr⟩ := hslot
  obtain ⟨hcen, hres₀, hres⟩ := hres
  have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
  have hB : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg hα (sq_nonneg _))
  have hBS : B / S i ≤ 2 := by
    rw [div_le_iff₀ hS₀]
    change 1 + b.α * (S i)^2 ≤ _
    have := mul_le_mul_of_nonneg_right hαS hS₀.le
    nlinarith [hS i]
  have hrr : 1000000 ≤ a.r := by
    have := hroom.rows
    have : 8000 * 8000 ≤ q * q := Nat.mul_le_mul hq.le hq.le
    change q * q ≤ a.r at *
    omega
  refine ⟨hroom.z_le, hrr, fun w N₁ N₂ hN₁ hN₂ hw₁ hw₂ => ?_⟩
  have hmpos : (0 : ℝ) < b.m := by
    have h : 0 < b.m := Nat.add_pos_left (hs.1 i).1.2.1 _
    exact_mod_cast h
  have hN₁' : N₁ ≤ a.t := hN₁.trans (Nat.sub_le _ _)
  have hN₂' : N₂ ≤ a.t + a.u.toNat := hN₂.trans (Nat.sub_le _ _)
  have r₁ : 24 * (((N₁ : ℝ) + a.r) / b.m) ≤ 1 := by
    have h₁ : ((N₁ : ℝ) + a.r) / b.m ≤ ((a.t : ℝ) + a.r) / b.m := by gcongr
    have h₂ := hρ₁.trans (min_le_left _ _)
    linarith
  have r₂ : 24 * (((N₂ : ℝ) + a.r) / b.N) ≤ 1 := by
    have h₁ : ((N₂ : ℝ) + a.r) / b.N ≤ (((a.t + a.u.toNat : ℕ) : ℝ) + a.r) / b.N := by gcongr
    have h₂ := hρ₂.trans (min_le_left _ _)
    linarith
  have hroot : Real.sqrt (A * (D * B / S i)^2 + A * (D * B / S i)^2) ≤ T₀ := by
    rw [tilt_root hA₀.le hD₀.le (by linarith) hS₀]
    exact mul_le_mul_of_nonneg_left hBS (by positivity)
  have hδ₀' : 0 ≤ b.reject (s.family i) (L i) := reject_nonneg _ _
  have main := hcore hroom (hs.1 i).2.2.2.2.2.1 (hs.1 i).2.2.2.2.1 (by norm_num) (by norm_num) hB₀
    hcen hD₀ hN₁ hN₂ hw₁ hw₂ r₁ r₂ hres₀ hres hpre hroot
    (hsmall _ hδ₀' (hm₁.trans (min_le_left _ _)))
  have f₁ := hfail (L i) _ B (S i) hδ₀' (hm₁.trans (min_le_right _ _)) hS₀ hB hR
    (hm₂.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hS₀.le))
  have f₂ := hrows b a.t (a.t + a.u.toNat) N₁ N₂ B (S i) hS₀ (by linarith) hBS hN₁' hN₂'
    (hfr.trans (min_le_right _ _))
  have f₃ : (((8 : ℕ) : ℝ)) / q ≤ 8 / q * B := by
    push_cast
    exact le_mul_of_one_le_right (by positivity) hB
  have f₄ : ε / 3 ≤ ε / 3 * B := le_mul_of_one_le_right (by positivity) hB
  have e : ((8 + 640 * C₀) / q + ε) * B =
      8 / q * B + ε / 3 * B + (640 * C₀ / q + ε / 3) * B + ε / 3 * B := by ring
  change _ ≤ ((8 + 640 * C₀) / q + ε) * B
  rw [e]
  refine main.trans ?_
  linarith

/-- A slow diagonal for eventual statements. -/
theorem slow_diagonal (P : ℕ → ℕ → Prop) (h : ∀ n, ∀ᶠ i in atTop, P n i) :
    ∃ ν : ℕ → ℕ, Tendsto ν atTop atTop ∧ ∀ᶠ i in atTop, P (ν i) i := by
  classical
  have h' (n : ℕ) : ∃ N : ℕ, ∀ i ≥ N, P n i := eventually_atTop.mp (h n)
  choose N hN using h'
  refine ⟨fun i => Nat.findGreatest (fun k => N k ≤ i) i, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨max k (N k), fun i hi => ?_⟩
    exact Nat.le_findGreatest ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)
  · refine eventually_atTop.mpr ⟨N 0, fun i hi => hN _ i ?_⟩
    exact Nat.findGreatest_spec (P := fun k => N k ≤ i) (Nat.zero_le i) hi

theorem partTilt_mono {n : ℕ} {A : Row n} {r N : ℕ} {w : Fin n → ℝ} {D D' τ τ' : ℝ}
    (hD : 0 < D) (hDD : D ≤ D') (hτ : 0 ≤ τ) (hττ : τ ≤ τ') (h : PartTilt A r w N D τ) :
    PartTilt A r w N D' τ' :=
  ⟨fun x hx => (one_div_le_one_div_of_le hD hDD).trans (h.lower x hx),
    fun x hx y hy => (h.osc x hx y hy).trans hDD,
    h.square.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hττ 2) (Nat.cast_nonneg _))⟩

theorem designation (hc₁ : 0 < c₁) : Stmt_designation c₁ := by
  intro s K S M L μ c hs hP hA hS hSH h hML ⟨C₀, hC₀, hR⟩
  have hfix (n : ℕ) := designated_fixed hs hc₁ hP hA hS hSH h hML hC₀ hR (8001 + n) (by omega)
    ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (1 / ((n : ℝ) + 1))
    (by positivity)
  obtain ⟨ν, hν, hd⟩ := slow_diagonal _ hfix
  have hαpos := pure_width_rates_pos hs hP
  refine ⟨fun i => 8 * (s.params i).r / (8001 + ν i) + 1, ?_, fun D hD ε hε => ?_⟩
  · filter_upwards [hd] with i hd
    refine ⟨?_, hd.1⟩
    have : 8 * (s.params i).r / (8001 + ν i) ≤ 8 * (s.params i).r / 8000 :=
      Nat.div_le_div_left (by omega) (by norm_num)
    change 1000 * (8 * (s.params i).r / (8001 + ν i) + 1) ≤ _
    omega
  · filter_upwards [hd, hν.eventually_ge_atTop ⌈max D ((9 + 640 * C₀) / ε)⌉₊, hαpos] with i hd hn hα
    obtain ⟨hz, hr, hd⟩ := hd
    let b := Split.pure (s.params i) (K i)
    have hn' : max D ((9 + 640 * C₀) / ε) ≤ ν i := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hD' : D ≤ (ν i : ℝ) + 1 := by linarith [(le_max_left _ _).trans hn']
    have hε' : (9 + 640 * C₀) / ε ≤ ν i := (le_max_right _ _).trans hn'
    have hν₀ : (0 : ℝ) ≤ ν i := Nat.cast_nonneg _
    have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
    have hB : 0 ≤ budgetTwo b (S i) :=
      add_nonneg zero_le_one (mul_nonneg hα.1.le (sq_nonneg _))
    have hrt : (s.params i).r ≤ 100 * (s.params i).t := (hs.1 i).2.1
    have hz' : 8 * (s.params i).r / (8001 + ν i) ≤ (s.params i).r / 1000 := by
      calc
        _ ≤ 8 * (s.params i).r / 8000 := Nat.div_le_div_left (by omega) (by norm_num)
        _ = _ := by omega
    intro b' P τ w N₁ N₂ h₁ h₂ w₁ w₂
    have hτ : 0 ≤ τ := div_nonneg (mul_nonneg (by linarith) hB) hS₀.le
    have hττ : τ ≤ ((ν i : ℝ) + 1) * budgetTwo b (S i) / S i :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hB) hS₀.le
    refine (hd w N₁ N₂ ?_ ?_ (partTilt_mono (by linarith) hD' hτ hττ w₁)
      (partTilt_mono (by linarith) hD' hτ hττ w₂)).trans ?_
    · change N₁ = _ - (8 * (s.params i).r / (8001 + ν i) + 1) ∨ _ at h₁
      omega
    · change N₂ = _ - (8 * (s.params i).r / (8001 + ν i) + 1) ∨ _ at h₂
      omega
    · refine mul_le_mul_of_nonneg_right ?_ hB
      have hν₁ : (0 : ℝ) < (ν i : ℝ) + 1 := by linarith
      calc
        _ ≤ (8 + 640 * C₀) / ((ν i : ℝ) + 1) + 1 / ((ν i : ℝ) + 1) := by
          gcongr
          push_cast
          linarith
        _ = (9 + 640 * C₀) / ((ν i : ℝ) + 1) := by ring
        _ ≤ ε := by
          rw [div_le_iff₀ hε] at hε'
          rw [div_le_iff₀ hν₁]
          nlinarith

/-- All fields of `ClipEstimates` from the others. -/
theorem clip_estimates (hc₁ : 0 < c₁) (hs : s.Base) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : ClipFields s K S M L μ c)
    (hML : Tendsto (fun i => (M i : ℝ) / L i) atTop atTop) (hR : RejectionBudget s K S L) :
    ClipEstimates s K S M L μ c :=
  h.estimates (designation hc₁ s K S M L μ c hs hP hA hS hSH h hML hR)

end WindowFull
