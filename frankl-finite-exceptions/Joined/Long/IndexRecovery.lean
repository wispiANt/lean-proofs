module

public import Joined.Long.IndexTrial
public import Joined.Long.StopAssembly

@[expose] public section

/-! `LocalRecovery` from the finite conditions `IndexTrial.Fits` along a sequence. This contains the
clipping of the stop, the choice of the cutoffs `χ`, `u` and of the range `N = ⌈3R⌉`. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

section
variable (X : ℕ → IndexTrial) (R : ℕ → ℝ)

/-- The experiment whose cutoff is the first cutoff clipped at `⌊R/2⌋`. -/
noncomputable def clipExperiment : CutoffExperiment :=
  ⟨fun i => (X i).a, fun i => (X i).b, fun i => ⌊R i/2⌋₊, fun i => (⌊R i/2⌋₊ : ℤ),
    fun i => reclip (X i).first ⌊R i/2⌋₊ ⌊R i/2⌋₊ ⌊R i/2⌋₊, fun i => (X i).coeff⟩

/-- The tests at which the first row of the trial stops. -/
def firstFamily : TestFamily (clipExperiment X R) :=
  ⟨fun i => (X i).M, fun i => (X i).L, fun i => (X i).first, fun i => (X i).v⟩

/-- The tests of the second row, with twice the room below. -/
noncomputable def secondFamily : TestFamily (clipExperiment X R) :=
  ⟨fun i => 2 * (X i).M + 1, fun i => (X i).L,
    fun i => reclip (X i).second (X i).M (2 * (X i).M + 1) (X i).L, fun i => (X i).v'⟩

end

theorem even_eighth_le {x y : ℝ} (h : |x| ≤ |y|) : x^8 ≤ y^8 := by
  have := pow_le_pow_left₀ (abs_nonneg _) h 8
  rwa [Even.pow_abs (by decide), Even.pow_abs (by decide)] at this

/-- The second test of the gain is the test of the second family. -/
theorem second_test {a : Parameters} {b : Split a} {M L : ℕ} {f : PrivateRankTests b M (L:ℤ)}
    (hf : f.Valid) (u : Fin f.count) : (fun (l : ℤ) (A : Row a.n) => l < -(M : ℤ) ∨
      (l ≤ L ∧ f.test u l A = true)) =
    fun l A => (reclip f M (2*M+1) (L:ℤ)).test u l A = true := by
  obtain ⟨-, -, -, -, -, -, c7, -, -, c10, -, -⟩ := hf.2.2 u
  funext l A
  refine propext (Iff.trans ?_ (reclip_test f M (2*M+1) (L:ℤ) u l A).symm)
  have h1 : f.test u (-(M:ℤ)) A = true := by
    have h2 := c10 A
    dsimp only at h2
    by_contra h3
    rw [if_neg h3] at h2; norm_num at h2
  constructor
  · rintro (h | h)
    · exact Or.inl h.le
    · exact Or.inr h
  · rintro (h | h)
    · rcases h.lt_or_eq with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h1⟩
    · exact Or.inr h

set_option maxHeartbeats 1600000 in
/-- **The first stop from finite conditions.** The clip `H = ⌊R/2⌋` costs `P(|T| > R/2)` and the second
moment of `T` beyond `R/2`, both small by the moments of order eight and `S = o(R)`. -/
theorem index_local_recovery (X : ℕ → IndexTrial) {S R η e : ℕ → ℝ} {B C c₁ c : ℝ} (hc₁ : 0 < c₁)
    (hB : 1 ≤ B) (hCB : 16 * B + 3 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hw : ∀ i t, (X i).weight t ∈ Set.Icc (0:ℝ) 2) (hlow : ∀ i t, |t| ≤ 4 → c ≤ (X i).weight t)
    (hrows : Tendsto (fun i => ((X i).a.r : ℝ)) atTop atTop)
    (hrate : Rates S R fun i => ((X i).b.K : ℝ)) (hη : Tendsto η atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hX : ∀ᶠ i in atTop, (X i).Fits (S i) (R i) B C c₁ (η i) (e i)) :
    ∃ (G : (i : ℕ) → LocalFields (X i).a) (χ χ' : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (τ : ℕ → ℤ → ℝ) (A : ℝ)
      (e' : ℕ → ℝ), 1 ≤ A ∧ LocalRecovery (clipExperiment X R) G χ χ' u τ A C (1/4) c₁ S R e' := by
  obtain ⟨χ, χ', β, A, hA, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := cutoff_choice
  have hC : 19 ≤ C := by linarith
  let D := clipExperiment X R
  have hm : ∀ i, (D.b i).m ≤ (D.a i).n := fun i => (X i).hm
  let u₀ : (i : ℕ) → Fin (D.tests i).count := fun i => (X i).v
  let W := firstFamily X R
  let E := secondFamily X R
  let N : ℕ → ℕ := fun i => ⌈3*R i⌉₊
  let H : ℕ → ℕ := fun i => ⌊R i/2⌋₊
  have hRtop := hrate.R_top
  have hratio := hrate.ratio
  -- sizes of the ranges
  have base : ∀ᶠ i in atTop, 2 ≤ R i ∧ 1 ≤ S i ∧ (H i : ℝ) ≤ R i / 2 ∧ 1 ≤ H i ∧ 3 * R i ≤ N i ∧
      (N i : ℝ) < 3 * R i + 1 := by
    filter_upwards [hRtop.eventually_ge_atTop 2, hrate.one_le] with i h1 h2
    refine ⟨h1, h2.1, Nat.floor_le (by linarith), Nat.le_floor (by push_cast; linarith),
      Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have ranges : ∀ᶠ i in atTop, 6 * H i ≤ N i ∧ N i ≤ (X i).L := by
    filter_upwards [base, hX] with i hb h
    refine ⟨?_, h.range⟩
    have : (6:ℝ) * H i ≤ N i := by linarith [hb.2.2.1, hb.2.2.2.2.1]
    exact_mod_cast this
  have valid : D.Valid c₁ := by
    refine ⟨hrate.K_top, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hX] with i h using ⟨(X i).hm, h.outside, h.room_in, h.room_out⟩
    · filter_upwards [hX] with i h using ⟨h.rate_in, h.rate_out⟩
    · filter_upwards [hX, ranges] with i h hr
      have h1 := h.clip; have h2 := h.clip_K; have h3 := h.clip_g
      have h4 := h.room_in; have h5 := h.room_out
      have h6 : (reclip (X i).first (H i) (H i) (H i)).Valid :=
        reclip_valid h.first_valid (by omega) le_rfl (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      exact h6
    · filter_upwards [hX] with i h using h.centered
  have cut : ∀ᶠ i in atTop, ∀ o, (D.tests i).cutoff o (u₀ i) =
      max (-(H i : ℤ)) (min (W.stop i o) (H i)) := by
    filter_upwards [hX, ranges] with i h hr o
    have h1 := h.clip
    have h2 := reclip_cutoff h.first_valid (M₁ := H i) (M' := H i) (L' := H i) (by omega) le_rfl
      (by omega) (by omega) o (X i).v
    exact h2
  have single : ∀ᶠ i in atTop, ∀ w, w = u₀ i := by
    filter_upwards [hX] with i h using h.single
  have bounded : ∀ᶠ i in atTop, ∀ o w, |(D.tests i).cutoff o w| ≤ (H i : ℤ) := by
    filter_upwards [cut, single] with i h h1 o w
    rw [h1 w, h o]; exact (clamp_facts _ _).1
  have coeff_le : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C := by
    filter_upwards [hX] with i h using h.coeff_le
  have energy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2 := by
    filter_upwards [hX] with i h using h.energy
  have moment : ∀ᶠ i in atTop, 𝔼 o, (W.stop i o : ℝ)^8 ≤ (B * S i)^8 := by
    filter_upwards [hX] with i h using h.first_moment
  have pow_ratio (n : ℕ) (hn : n ≠ 0) (k : ℝ) :
      Tendsto (fun i => k * (S i / R i)^n) atTop (𝓝 0) := by
    simpa [hn] using (hratio.pow n).const_mul k
  have hbal := balance_of_scales (S := S) (R := R) (C := C) valid hc₁ (by linarith) hrate (by
      filter_upwards [hrows.eventually_ge_atTop 2] with i h
      exact_mod_cast h) (by
      filter_upwards [hX] with i h using ⟨h.free_in, h.free_out⟩)
  have near0 : ∀ᶠ i in atTop, FlatMask χ (N i) (R i) := by
    filter_upwards [base, ranges] with i hb hr
    refine ⟨H i, by exact_mod_cast hb.2.2.2.1, by push_cast; omega, fun z hz => q7 _ ?_,
      fun t ht => ?_⟩
    · have hz' : |(z:ℝ)| ≤ 2 * H i := by exact_mod_cast hz
      rw [abs_div, abs_of_pos (by linarith : 0 < R i), div_le_one (by linarith)]
      linarith [hb.2.2.1]
    · have h1 : (t.natAbs : ℝ) ≤ R i / 2 := by rwa [Nat.cast_natAbs, Int.cast_abs]
      have h2 : t.natAbs ≤ H i := Nat.le_floor h1
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have T : TrialStop D hm u₀ W (fun i => (X i).weight) χ β (limitMass D hm χ) (fun _ => stepRate) N H
      (fun i => (X i).M) E.test c R := by
    refine trialStop_of_sizes hm q0 q6 q7 q9 valid hc₁ (by linarith) single hrate coeff_le
      energy bounded ?_ ?_ hbal ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw hc hc1 hlow ?_
    · filter_upwards [base] with i hb; linarith [hb.1, hb.2.2.1]
    · filter_upwards [base] with i hb; nlinarith [hb.1, hb.2.2.2.2.2]
    · filter_upwards [hX] with i h using h.first_valid
    · filter_upwards [hX, ranges] with i h hr
      have h1 := h.clip; have h2 := h.clip_K; have h3 := h.clip_g
      have h4 := h.room_in; have h5 := h.room_out
      exact ⟨⟨by change 2 * (N i + (X i).M) ≤ (X i).b.K; omega,
        by change N i + (X i).M ≤ (X i).b.g; omega⟩,
        by change 2 * (X i).b.K + N i ≤ (X i).b.m; omega,
        by change 2 * (X i).b.g + N i ≤ (X i).b.N; omega, by change 4 ≤ (X i).b.K; omega⟩
    · filter_upwards [hX] with i h o
      have h1 := h.clip
      have h2 := clippedCutoff_bounds (-((X i).M : ℤ)) (X i).L (by omega) fun j =>
        (X i).first.test (X i).v j ((chainOfOrders o).row j) = true
      change |(X i).first.cutoff o (X i).v| ≤ _
      exact abs_le.mpr ⟨h2.1, h2.2.trans (by omega)⟩
    · filter_upwards [hX, ranges] with i h hr
      have h1 := h.clip; omega
    · filter_upwards [cut] with i h o ho
      rw [h o]; exact (clamp_facts _ _).2.2.1 ho
    · refine squeeze_zero' (Eventually.of_forall fun i => expect_nonneg fun o _ => ?_) ?_
        (pow_ratio 8 (by norm_num) ((2*B)^8))
      · split_ifs <;> norm_num
      · filter_upwards [base, moment] with i hb hmo
        have hR0 : 0 < R i := by linarith [hb.1]
        refine (escape_mean (W.stop i) hR0 hmo).trans (le_of_eq ?_)
        field_simp
    · refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
        (by simpa using hrate.square.const_mul 18)
      filter_upwards [base, hrate.K_top.eventually_ge_atTop 1] with i hb hK
      have hK0 : (0:ℝ) < (X i).b.K := by linarith
      change _ / ((X i).b.K : ℝ) ≤ _
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hK0.le
      have h1 : 2 * (N i : ℝ) + 1 ≤ 9 * R i := by linarith [hb.1, hb.2.2.2.2.2]
      have h2 : 2 * (H i : ℝ) + 1 ≤ 2 * R i := by linarith [hb.1, hb.2.2.1]
      calc _ ≤ 9 * R i * (2 * R i) := mul_le_mul h1 h2 (by positivity) (by linarith [hb.1])
        _ = _ := by ring
    · exact Eventually.of_forall fun _ => step_rate_antitone
    · filter_upwards [base] with i hb z t ht hz
      have h1 := (q6 _).2 hz
      have hR0 : 0 < R i := by linarith [hb.1]
      rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at h1
      have h2 : |(t:ℝ)| ≤ H i := by exact_mod_cast ht
      have h3 : |(z:ℝ)| + |(t:ℝ)| ≤ N i := by linarith [hb.2.2.1, hb.2.2.2.2.1]
      exact_mod_cast h3
    · filter_upwards [base, near0] with i hb hn t ht
      have h1 := flat_near (fun x => (q6 x).1) hn t 0 ?_ ?_
      · have h0 : maskedTime (fun z => χ (z / R i)) stepRate (N i) 0 = 0 := by
          simp [maskedTime]
        rw [h0] at h1
        have h2 : maskedTime (fun z => χ (z / R i)) stepRate (N i) t = t := by
          have := abs_nonpos_iff.mp (h1.trans_eq (zero_mul _))
          push_cast at this; linarith
        rw [h2]; linarith [abs_nonneg (t:ℝ)]
      · have h2 : |(t:ℝ)| ≤ H i := by exact_mod_cast ht
        linarith [hb.2.2.1]
      · simp; linarith [hb.1]
  have hgain : Tendsto (fun i => trialGain (D.b i) (W.tests i) (W.v i) (hm i) (D.coeff i) (D.b i).P
      ((X i).weight) (E.test i) (N i)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hη
    · refine Eventually.of_forall fun i => sum_nonneg fun z _ => expect_nonneg fun o _ => ?_
      classical
      have := split_probability_mem (univ.filter fun o' : ChainOrders (D.b i) =>
        aggregateRow (D.b i) (hm i) o' z = aggregateRow (D.b i) (hm i) o z)
        ⟨o, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        (fun o' => (X i).weight (score (D.coeff i) ((chainOfOrders o').row ((W.tests i).cutoff o' (W.v i))) /
          (D.b i).P - score (D.coeff i) (aggregateRow (D.b i) (hm i) o' z \
            (chainOfOrders o').row ((W.tests i).cutoff o' (W.v i))) / (D.b i).P))
        (fun o' => E.test i (z - (W.tests i).cutoff o' (W.v i)) (aggregateRow (D.b i) (hm i) o z \
          (chainOfOrders o').row ((W.tests i).cutoff o' (W.v i)))) fun _ _ => (hw i _).1
      unfold trialProbability
      convert mul_nonneg this.1 (sub_nonneg.mpr this.2)
    · filter_upwards [hX] with i h
      have h1 := h.gain
      rw [second_test h.second_valid] at h1
      exact h1
  obtain ⟨cuts, outer⟩ := limit_cutoffs hm hA q1 q2 q3 q4 q5 (fun x => (q6 x).1) q7 q8 q9 q10 valid
    (by linarith : (0:ℝ) ≤ C) hrate energy
  have clampR {i : ℕ} (h : ∀ o, (D.tests i).cutoff o (u₀ i) = max (-(H i : ℤ)) (min (W.stop i o) (H i)))
      (o) : |((D.tests i).cutoff o (u₀ i) : ℝ)| ≤ |(W.stop i o : ℝ)| := by
    have := (clamp_facts (W.stop i o) (H i)).2.1
    rw [h o]; exact_mod_cast this
  refine Exists.elim (first_stop_local T hgain (A := 6*A) (C := C) (κ := 1/4) (B := B) (S := S)
    (by linarith) (by norm_num) hc₁ hB hCB valid ?_ hrate hrows cuts outer ?_ coeff_le energy ?_ ?_
    moment ?_ ?_ near0) fun e' hR => ⟨_, _, _, _, _, 6*A, _, by linarith, hR⟩
  · filter_upwards [hX] with i h
    have h1 := h.clip; have h2 := h.clip_K; have h3 := h.clip_g
    have h4 := h.room_in; have h5 := h.room_out
    have h6 : (reclip (X i).second (X i).M (2*(X i).M+1) (X i).L).Valid :=
      reclip_valid h.second_valid le_rfl (by omega) le_rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    exact h6
  · filter_upwards [bounded, base] with i h hb o w
    have : |((D.tests i).cutoff o w : ℝ)| ≤ H i := by exact_mod_cast h o w
    exact this.trans hb.2.2.1
  · have hch : ∀ i, ∃ x : ℝ, (X i).Fits (S i) (R i) B C c₁ (η i) (e i) →
        𝔼 o : ChainOrders (X i).b, (((X i).first.cutoff o (X i).v : ℝ) - x -
          score (X i).coeff ((chainOfOrders o).row 0))^2 ≤ e i * (S i)^2 := fun i => by
      by_cases h : (X i).Fits (S i) (R i) B C c₁ (η i) (e i)
      · obtain ⟨x, hx⟩ := h.linear; exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose x hx using hch
    refine ⟨x, squeeze_zero' (Eventually.of_forall fun i => div_nonneg
      (expect_nonneg fun o _ => sq_nonneg _) (sq_nonneg _)) ?_ (by
        simpa using (he.const_mul 2).add (pow_ratio 6 (by norm_num) (2 * (2^6 * B^8))))⟩
    filter_upwards [hX, base, cut, moment] with i h hb hcut hmo
    have hS0 : 0 < S i := by linarith [hb.2.1]
    have hR0 : 0 < R i := by linarith [hb.1]
    rw [div_le_iff₀ (by positivity)]
    have h1 := clamp_mean (W.stop i) hR0 hmo
    have h2 := hx i h
    calc _ ≤ 𝔼 o : ChainOrders (X i).b, (2 * (((X i).first.cutoff o (X i).v : ℝ) - x i -
          score (X i).coeff ((chainOfOrders o).row 0))^2 +
          2 * ((max (-(⌊R i/2⌋₊ : ℤ)) (min (W.stop i o) ⌊R i/2⌋₊) : ℤ) - (W.stop i o : ℝ))^2) := by
          refine expect_le_expect fun o _ => ?_
          rw [hcut o]
          change _ ≤ 2 * ((W.stop i o : ℝ) - x i - score (D.coeff i) ((chainOfOrders o).row 0))^2 + _
          set V : ℝ := ((max (-(H i : ℤ)) (min (W.stop i o) (H i)) : ℤ) : ℝ)
          change _ ≤ _ + 2 * (V - W.stop i o)^2
          nlinarith only [sq_nonneg ((V - W.stop i o) -
            ((W.stop i o : ℝ) - x i - score (D.coeff i) ((chainOfOrders o).row 0)))]
      _ ≤ 2 * (e i * (S i)^2) + 2 * ((2 / R i)^6 * (B * S i)^8) := by
          rw [expect_add_distrib, ← mul_expect, ← mul_expect]
          exact add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num))
            (mul_le_mul_of_nonneg_left h1 (by norm_num))
      _ = _ := by field_simp
  · filter_upwards [cut, moment] with i h hmo
    exact (expect_le_expect fun o _ => even_eighth_le (clampR h o)).trans hmo
  · filter_upwards [hX] with i h
    refine le_trans (le_of_eq (expect_congr rfl fun o _ => ?_)) h.second_moment
    have h1 := h.clip
    have h2 := reclip_cutoff h.second_valid (M₁ := (X i).M) (M' := 2*(X i).M+1) (L' := (X i).L) le_rfl
      (by omega) le_rfl (by omega) o (X i).v'
    have h3 : -((X i).M : ℤ) ≤ (X i).second.cutoff o (X i).v' ∧
        (X i).second.cutoff o (X i).v' ≤ (X i).L := clippedCutoff_bounds _ _ (by omega) _
    have h4 : (secondFamily X R).stop i o = (X i).second.cutoff o (X i).v' :=
      h2.trans (by rw [min_eq_left h3.2, max_eq_right h3.1])
    change (((secondFamily X R).stop i o : ℤ) : ℝ)^8 = _
    rw [h4]
  · filter_upwards [hX, ranges, base] with i h hr hb
    have h1 := h.clip
    have c1 : (6:ℝ) * ((X i).M + 1) ≤ (X i).b.K := by exact_mod_cast h.clip_K
    have c2 : (6:ℝ) * ((X i).M + 1) ≤ (X i).b.g := by exact_mod_cast h.clip_g
    have c3 : (9:ℝ) * (X i).b.K ≤ (X i).b.m := by exact_mod_cast h.room_in
    have c4 : (9:ℝ) * (X i).b.g ≤ (X i).b.N := by exact_mod_cast h.room_out
    have c5 : (N i : ℝ) ≤ (X i).M := by exact_mod_cast hr.2.trans h1
    have c6 : 3 * R i ≤ (X i).M := hb.2.2.2.2.1.trans c5
    refine ⟨⟨by linarith [hb.1], ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · change (N i : ℝ) + R i + 1/4 * ((X i).b.K : ℝ) ≤ (X i).b.K; linarith
    · change (N i : ℝ) + R i + 1/4 * ((X i).b.g : ℝ) ≤ (X i).b.g; linarith
    · change 2 * ((X i).b.K : ℝ) + N i + R i + 1/4 * ((X i).b.K : ℝ) ≤ (X i).b.m; linarith
    · change 2 * ((X i).b.g : ℝ) + N i + R i + 1/4 * ((X i).b.g : ℝ) ≤ (X i).b.N; linarith
    · change N i + (X i).M ≤ 2 * (X i).M + 1; omega
    · change N i < 2 * (X i).M + 1; omega
    · nlinarith [hb.1, hb.2.2.2.2.2]

end WindowLong
