module

public import Joined.Long.DesignFields
public import Joined.Long.LocalFields

@[expose] public section

/-! The free pair estimate of §33.5 from fields with the local cutoff. The expansion into
external factors and the offset zero of the disjoint averages are theorems here. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- The conditions of §33.5 on the free experiment. `sup` are the averages of the second
passing probability over supersets, `dis` the averages of the tests over disjoint rows. -/
structure LocalRecovery (D : CutoffExperiment) (G : (i : ℕ) → LocalFields (D.a i))
    (χ χ' : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (τ : ℕ → ℤ → ℝ) (A C κ c₁ : ℝ) (S R e : ℕ → ℝ) : Prop where
  valid : D.Valid c₁
  rates : Rates S R fun i => ((D.b i).K : ℝ)
  rows : Tendsto (fun i => ((D.a i).r : ℝ)) atTop atTop
  cutoffs : ∀ᶠ i in atTop, Cutoffs χ χ' (u i) A
  outer : Tendsto (fun i => u i 0) atTop (𝓝 1)
  good : ∀ᶠ i in atTop, (G i).Good (D.b i) C κ (S i) (R i)
  bounded : ∀ᶠ i in atTop, ∀ o v, |((D.tests i).cutoff o v : ℝ)| ≤ R i / 2
  coeff_le : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C
  energy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2
  error : Tendsto e atTop (𝓝 0)
  /-- Offset zero for the averages over supersets. -/
  central : ∀ᶠ i in atTop, ∃ base : ℝ, 𝔼 o : ChainOrders (D.b i),
    (∑ j, ((G i).sup j).value (D.b i) ((chainOfOrders o).row 0) - base -
      score (D.coeff i) ((chainOfOrders o).row 0))^2 ≤ e i * (S i)^2
  near : ∀ᶠ i in atTop, NearIdentity (τ i) (R i / 2) (e i)
  /-- The first stop. -/
  recovers : D.Recovers τ fun i => (G i).value (D.b i) (D.coeff i) (D.b i).P (R i) χ (u i)

theorem rate_bound {r K m p : ℝ} (hr : 0 < r) (hK : 0 < K) (hm : 9 * K ≤ m) (hp0 : 0 ≤ p)
    (hp : p ≤ 2 * K) (h : r * (K / m) ≤ 2) :
    K / (m - p) * (p / (m - K)) ≤ 16 / r^2 := by
  have hm0 : 0 < m := by linarith
  have h0 : r * K ≤ 2 * m := by rwa [← mul_div_assoc, div_le_iff₀ hm0] at h
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
  have h1 : K * p ≤ 2 * K^2 := by nlinarith only [hp, hK]
  have h2 : (r * K)^2 ≤ (2 * m)^2 := pow_le_pow_left₀ (by positivity) h0 2
  have h3 : m^2 ≤ 2 * ((m - p) * (m - K)) := by nlinarith only [hp, hm, hK, hp0]
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg r), h2, h3]

theorem disjointRate_le {r : ℝ} {K m p : ℕ} (hr : 0 < r) (hK : 0 < K) (hm : 9 * K ≤ m)
    (hp : p ≤ 2 * K) (h : r * ((K : ℝ) / m) ≤ 2) : disjointRate m K p ≤ 16 / r^2 := by
  unfold disjointRate
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  exact rate_bound hr (by exact_mod_cast hK) (by exact_mod_cast hm) (Nat.cast_nonneg _)
    (by exact_mod_cast hp) h

theorem average_nonneg {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L)
    (hf : f.Valid) (φ : ChainOrders b → Fin f.count → ℝ) (h : ∀ o v, 0 ≤ φ o v) :
    0 ≤ f.average φ := by
  unfold PrivateRankTests.average expectation
  exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun v _ =>
    mul_nonneg (hf.1 v) (h o v)) (Nat.cast_nonneg _)

theorem average_mono {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L)
    (hf : f.Valid) (φ ψ : ChainOrders b → Fin f.count → ℝ) (h : ∀ o v, φ o v ≤ ψ o v) :
    f.average φ ≤ f.average ψ := by
  unfold PrivateRankTests.average expectation
  exact div_le_div_of_nonneg_right (sum_le_sum fun o _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h o v) (hf.1 v)) (Nat.cast_nonneg _)

/-- The local fields satisfy the conditions of the extended 24.4 after expansion. -/
theorem LocalRecovery.factor {D : CutoffExperiment} {G : (i : ℕ) → LocalFields (D.a i)}
    {χ χ' : ℝ → ℝ} {u : ℕ → ℝ → ℝ} {τ : ℕ → ℤ → ℝ} {A C κ c₁ : ℝ} {S R e : ℕ → ℝ}
    (h : LocalRecovery D G χ χ' u τ A C κ c₁ S R e) (hA : 1 ≤ A) (hC : 1 ≤ C) (hκ : 0 < κ)
    (hc₁ : 0 < c₁) :
    ∃ (F : (i : ℕ) → FactorFields (D.a i)) (e' : ℕ → ℝ),
      FactorRecovery D F τ (65 * A^2 * C) κ c₁ S R e' := by
  let n (i : ℕ) : ℕ := i + ⌈R i⌉₊ + 1
  have hn (i) : 0 < n i := Nat.succ_pos _
  let ρ (i : ℕ) : ℝ := 8 / (D.a i).r
  have hρ0 (i) : 0 ≤ ρ i := by positivity
  have hρ : Tendsto ρ atTop (𝓝 0) := h.rows.const_div_atTop 8
  have he0 : ∀ᶠ i in atTop, 0 ≤ e i := by
    filter_upwards [h.central, h.rates.one_le] with i hcen hS
    obtain ⟨base, hbase⟩ := hcen
    exact nonneg_of_mul_nonneg_left ((expect_nonneg fun _ _ => sq_nonneg _).trans hbase)
      (by nlinarith only [hS.1])
  -- the constants of the groups
  have hex : ∀ᶠ i in atTop, ∃ (base : ℝ) (μ : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ), ∀ ν,
      ((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i) base μ).centralError
        (D.b i) (D.coeff i) ν ≤ (e i + (ρ i * C)^2 + |u i 0 - 1|) * (S i)^2 := by
    filter_upwards [h.valid.size, h.valid.rate, h.cutoffs, h.good, h.central,
      h.rows.eventually_gt_atTop 0, h.valid.central.eventually_gt_atTop 0, h.rates.one_le]
      with i hs hr hcut hg hcen hr0 hK hS
    obtain ⟨base, hbase⟩ := hcen
    have hK' : 0 < (D.b i).K := by exact_mod_cast hK
    have hg' : 0 < (D.b i).g := by
      have : (0:ℝ) < (D.b i).g := (mul_pos hc₁ hK).trans_le hs.2.1
      exact_mod_cast this
    have hS2 : 0 < (S i)^2 := by nlinarith only [hS.1]
    have he : 0 ≤ e i := nonneg_of_mul_nonneg_left
      ((expect_nonneg fun _ _ => sq_nonneg _).trans hbase) hS2
    obtain ⟨μ, hμ⟩ := expand_central hcut hA (hn i) hg (D.coeff i) (D.b i).P base hs.1 hs.2.2.1
      hs.2.2.2 hK' hg' (hρ0 i) fun p q hp hq => by
        have h1 := disjointRate_le hr0 hK' hs.2.2.1 hp hr.1.2
        have h2 := disjointRate_le hr0 hg' hs.2.2.2 hq hr.2.2
        have h3 : (ρ i)^2 = 2 * (16 / ((D.a i).r : ℝ)^2 + 16 / ((D.a i).r : ℝ)^2) := by
          unfold ρ; rw [div_pow]; ring
        rw [h3]; linarith
    refine ⟨base, μ, fun ν => ?_⟩
    refine Fin.cases ?_ (fun ν => ?_) ν
    · refine le_trans (le_of_eq ?_) (hbase.trans ?_)
      · refine expect_congr rfl fun o _ => ?_
        change ((∑ j, ((G i).sup j).value (D.b i) ((chainOfOrders o).row 0)) - base - 1 * _)^2 = _
        rw [one_mul]
      · nlinarith only [mul_nonneg (abs_nonneg (u i 0 - 1)) hS2.le, mul_nonneg (sq_nonneg (ρ i * C)) hS2.le]
    · refine (hμ ν).trans ?_
      nlinarith only [mul_nonneg he hS2.le, mul_nonneg (abs_nonneg (u i 0 - 1)) hS2.le]
  have hch (i) : ∃ p : ℝ × (Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ), (∃ (base : ℝ) (μ : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ), ∀ ν,
      ((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i) base μ).centralError
        (D.b i) (D.coeff i) ν ≤ (e i + (ρ i * C)^2 + |u i 0 - 1|) * (S i)^2) → ∀ ν,
      ((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i) p.1 p.2).centralError
        (D.b i) (D.coeff i) ν ≤ (e i + (ρ i * C)^2 + |u i 0 - 1|) * (S i)^2 := by
    by_cases hi : ∃ (base : ℝ) (μ : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ), ∀ ν,
      ((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i) base μ).centralError
        (D.b i) (D.coeff i) ν ≤ (e i + (ρ i * C)^2 + |u i 0 - 1|) * (S i)^2
    · obtain ⟨base, μ, hμ⟩ := hi
      exact ⟨(base, μ), fun _ => hμ⟩
    · exact ⟨(0, 0), fun h => absurd h hi⟩
  choose p hp using hch
  have hC9 : C ≤ 65 * A^2 * C := by nlinarith only [hA, hC, mul_le_mul_of_nonneg_right (show 1 ≤ A^2 by nlinarith only [hA]) (show 0 ≤ C by linarith)]
  have hsl (i) (t : ℤ) : ∑ ν, ((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i)
      (p i).1 (p i).2).weight ν * (((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i)
      (p i).1 (p i).2).factor ν 0 t * ((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i)
      (p i).1 (p i).2).slope ν) = u i 0 := by
    refine (Fin.sum_univ_succ (n := (2 * n i + 2) * (2 * n i + 2)) _).trans ?_
    change 1 * (u i 0 * 1) + ∑ k : Fin ((2 * n i + 2) * (2 * n i + 2)), _ * (_ * 0) = _
    simp
  refine ⟨fun i => (G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i) (p i).1 (p i).2,
    fun i => e i + (ρ i * C)^2 + |u i 0 - 1|, ?_⟩
  constructor
  · exact h.valid
  · exact h.rates
  · filter_upwards [h.cutoffs, h.good, h.rates.one_le] with i hcut hg hS
    exact expand_good hcut hA (hn i) hC (by linarith [hS.1, hS.2]) hg _ _ _ _
  · exact h.bounded
  · filter_upwards [h.coeff_le] with i hi x using (hi x).trans hC9
  · filter_upwards [h.energy] with i hi
    refine hi.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC9 (by positivity)
  · simpa using (h.error.add ((hρ.mul_const C).pow 2)).add (h.outer.sub_const 1).abs
  · filter_upwards [hex] with i hi using hp i hi
  · filter_upwards [he0] with i hi t
    rw [hsl i t]
    linarith [sq_nonneg (ρ i * C)]
  · filter_upwards [h.near, he0] with i hi he s t hs ht
    refine (hi s t hs ht).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith [sq_nonneg (ρ i * C), abs_nonneg (u i 0 - 1)]
  · intro ε hε
    refine squeeze_zero' ?_ ?_ (h.recovers (ε / 2) (by linarith))
    · filter_upwards [h.valid.valid] with i hv
      exact average_nonneg _ hv _ fun _ _ => by dsimp only; split_ifs <;> norm_num
    · have hlim : Tendsto (fun i : ℕ => 3 * A^3 * C * (1 / ((i:ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 * A^3 * C)
      filter_upwards [h.valid.valid, h.cutoffs, h.good, h.rates.one_le, h.bounded,
        h.valid.boxRoom hc₁ hκ h.rates, hlim.eventually
        (gt_mem_nhds (show (0:ℝ) < ε / 2 by linarith))] with i hv hcut hg hS hbd hbox hsmall
      refine average_mono _ hv _ _ fun o v => ?_
      have herr := expand_error (b := D.b i) hcut hA (hn i) (fun j X => (hg.test_le j X).2)
        (D.coeff i) (D.b i).P (p i).1 (show 0 < R i by linarith [hS.1, hS.2]) (p i).2
        ((chainOfOrders o).row ((D.tests i).cutoff o v)) (by
          have h1 := abs_le.mp (cut_floor_half (hbd o v))
          rw [row_offset_chain hbox.m_le o (by have := hbox.inner; omega)
            (by have := hbox.inside; omega)]
          exact (hbd o v).trans (by linarith [hS.1, hS.2]))
      have hn1 : (i:ℝ) + 1 ≤ n i := by
        have : i + 1 ≤ n i := by change i + 1 ≤ i + ⌈R i⌉₊ + 1; omega
        exact_mod_cast this
      have hnR : R i ≤ n i := (Nat.le_ceil _).trans (by
        exact_mod_cast (show ⌈R i⌉₊ ≤ i + ⌈R i⌉₊ + 1 by omega))
      have hn0 : (0:ℝ) < n i := by exact_mod_cast hn i
      have h1 : A * ((G i).count * (3 * A * (A / (n i : ℝ)^2))) ≤ 3 * A^3 * C * (1 / ((i:ℝ) + 1)) := by
        have h2 : ((G i).count : ℝ) ≤ C * n i :=
          hg.count_le.trans (mul_le_mul_of_nonneg_left hnR (by linarith))
        calc A * ((G i).count * (3 * A * (A / (n i : ℝ)^2))) ≤ A * (C * n i * (3 * A * (A / (n i : ℝ)^2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by linarith)
          _ = 3 * A^3 * C * (1 / (n i : ℝ)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hn1)
              (by positivity)
      dsimp only
      split_ifs with h3 h4 h4
      · exact le_rfl
      · exfalso
        rw [not_lt] at h4
        have h5 := abs_sub_le (τ i ((D.tests i).cutoff o v))
          ((G i).value (D.b i) (D.coeff i) (D.b i).P (R i) χ (u i)
            ((chainOfOrders o).row ((D.tests i).cutoff o v)))
          (((G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i) (p i).1 (p i).2).value (D.b i)
            (D.coeff i) (D.b i).P ((chainOfOrders o).row ((D.tests i).cutoff o v)))
        linarith
      · exact zero_le_one
      · exact le_rfl

/-- The experiment on the free labels of the designs `H i`, with local fields. -/
def DesignLocalRecovery (s : Sequence) (K : ℕ → ℕ) (q : (i : ℕ) → PrecisionScore (s.params i).n)
    (H : (i : ℕ) → DesignSets (s.params i).n) : Prop :=
  ∃ (D : CutoffExperiment) (G : (i : ℕ) → LocalFields (D.a i)) (χ χ' : ℝ → ℝ) (u : ℕ → ℝ → ℝ)
    (τ : ℕ → ℤ → ℝ)
    (A C κ c₁ : ℝ) (S R e : ℕ → ℝ),
    1 ≤ A ∧ 1 ≤ C ∧ 0 < κ ∧ 0 < c₁ ∧ LocalRecovery D G χ χ' u τ A C κ c₁ S R e ∧
    ∀ᶠ i in atTop,
      let I := initialSegment (s.params i).n (Split.pure (s.params i) (K i)).m
      S i ≤ C * (q i).scale ∧ ((D.a i).r : ℝ) ≤ C * (s.params i).r ∧
      ∀ M ∈ [I \ (H i).1, Iᶜ \ (H i).2], ∃ (φ : Fin (s.params i).n → Fin (D.a i).n) (μ : ℝ),
        Set.InjOn φ M ∧ ∀ x ∈ M, D.coeff i (φ x) = (q i).coeff x - μ

/-- What remains of Lemma 33.5: outside a fraction `ε` of the designs, the first stop is
recovered by the local fields, and the averages over supersets have the central score as
their linear part. -/
def Stmt_33_5_local (δ₀ : ℝ) : Prop :=
  ∀ s K q, LongCounterexample δ₀ s K q → Tendsto (slopeCost s K q) atTop (𝓝 0) →
    ∃ z : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ good : (i : ℕ) → Finset (DesignSets (s.params i).n),
      (∀ᶠ i in atTop, ((designSets (s.params i) (K i) (z i) \ good i).card : ℝ) ≤
        ε * (designSets (s.params i) (K i) (z i)).card) ∧
      ∀ H : (i : ℕ) → DesignSets (s.params i).n,
        (∀ᶠ i in atTop, H i ∈ designSets (s.params i) (K i) (z i) ∧ H i ∈ good i) →
        DesignLocalRecovery s K q H

theorem DesignLocalRecovery.recovery {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} {H : (i : ℕ) → DesignSets (s.params i).n}
    (hpos : ∀ᶠ i in atTop, 0 < (q i).scale) (h : DesignLocalRecovery s K q H) :
    DesignRecovery s K q H := by
  obtain ⟨D, G, χ, χ', u, τ, A, C, κ, c₁, S, R, e, hA, hC, hκ, hc₁, hR, hmap⟩ := h
  obtain ⟨F, e', hF⟩ := hR.factor hA hC hκ hc₁
  have hC9 : C ≤ 65 * A^2 * C := by
    nlinarith only [hC, mul_le_mul_of_nonneg_right (show 1 ≤ A^2 by nlinarith only [hA])
      (show 0 ≤ C by linarith)]
  refine ⟨D, F, τ, 65 * A^2 * C, κ, c₁, S, R, e', hC.trans hC9, hκ, hc₁, hF, ?_⟩
  filter_upwards [hmap, hpos] with i hi hq
  exact ⟨hi.1.trans (mul_le_mul_of_nonneg_right hC9 hq.le),
    hi.2.1.trans (mul_le_mul_of_nonneg_right hC9 (Nat.cast_nonneg _)), hi.2.2⟩

theorem fields_of_local {δ₀ : ℝ} (h : Stmt_33_5_local δ₀) : Stmt_33_5_fields δ₀ := by
  intro s K q hs hc
  obtain ⟨z, hz⟩ := h s K q hs hc
  refine ⟨z, fun ε hε => ?_⟩
  obtain ⟨good, hbad, hgood⟩ := hz ε hε
  refine ⟨good, hbad, fun H hH => (hgood H hH).recovery ?_⟩
  filter_upwards [design_room hs] with i hi using (hi 0).2.2.2.1

/-- Theorem X2 from the mean bound (33.2) at the two tilts and the local fields of §33.5. -/
theorem long_transition_of_local_fields {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20)
    (hfull : Stmt_mean_full δ₀) (hmark : Stmt_mean_marked δ₀)
    (hlocal : Stmt_33_5_local δ₀) : Stmt_X2 δ₀ :=
  long_transition_of_fields hδ hδ' hfull hmark (fields_of_local hlocal)

end WindowLong
