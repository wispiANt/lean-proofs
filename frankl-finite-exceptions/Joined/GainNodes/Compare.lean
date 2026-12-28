module

public import Joined.GainNodes.Transfer

@[expose] public section

/-! The two experiments with explicit errors. -/

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton WindowPair.finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

open WindowPair (trialLaw trialSum stateU PairWindow)

variable {N d k : ℕ} {v : Fin N → ℝ} {τ H R z u : ℝ} {P₁ P₂ E : Finset (Fin N) → Prop}
  {f : Finset (Fin N) → ℝ}

theorem countMean_le {Ψ : Path N → Path N → ℝ} (hΨ : Obs R Ψ) {κ : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1) (hk : 3*d+k = N) (n : ℕ) :
    |countMean d k Ψ z v κ u n| ≤ 1 := by
  haveI : Nonempty (WindowPair.PPos d k ≃ Fin N) :=
    ⟨Fintype.equivOfCardEq (by rw [WindowPair.card_PPos,hk,Fintype.card_fin])⟩
  unfold countMean slotMean
  refine (WindowPair.av_abs _).trans ((WindowPair.av_mono fun e => ?_).trans_eq
    (WindowPair.av_const (1:ℝ)))
  haveI := slot_prob hκ hu hv h e
  haveI (i : Fin d) : IsProbabilityMeasure (if i ∈ univ.filter fun i : Fin d => i.val < n then
      slotLaw v κ u e i else Measure.dirac (noMarks u)) := by split_ifs <;> infer_instance
  have hp : IsProbabilityMeasure (WindowPair.flaggedLaw (slotLaw v κ u e) (noMarks u)
      (univ.filter fun i : Fin d => i.val < n)) := by
    unfold WindowPair.flaggedLaw; infer_instance
  have := norm_integral_le_of_norm_le_const (μ := WindowPair.flaggedLaw (slotLaw v κ u e)
    (noMarks u) (univ.filter fun i : Fin d => i.val < n)) (C := 1)
      (f := fun x => Ψ (pathX pA pB e x) (pathY pA pB pO e x z)) (ae_of_all _ fun x =>
      hΨ.abs_le (pathX pA pB e x) (pathY pA pB pO e x z))
  simpa using this

theorem lev_two (d : ℕ) : lev d 1 1 = (d:ℝ)/20 := by
  unfold lev nodeRate; push_cast; ring

/-- The counts and the rates of the two experiments. -/
theorem counts_compare {Ψ : Path N → Path N → ℝ} (hΨ : Obs R Ψ)
    (w : PairWindow d k N v 10 τ (rowRate d) R u) (hs : 80*τ*u ≤ 1) :
    |(∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
        countMean d k Ψ z v 10 u n)-
      ∑ n : Fin (⌊lev d 1 1+lev d 1 1⌋₊+1), resetCountMass (lev d 1 1) n*
        countMean d k Ψ z v (d/lev d 1 1) u n| ≤ 8*Real.exp (-(d:ℝ)/80) := by
  have hd : (0:ℝ) < d := by exact_mod_cast w.d0
  have hl : 0 < lev d 1 1 := by rw [lev_two]; positivity
  have e₁ : rowRate d = lev d 1 1+lev d 1 1 := by rw [lev_two]; unfold rowRate; ring
  have e₂ : (d:ℝ)/lev d 1 1 = 2*10 := by rw [lev_two]; field_simp; norm_num
  rw [e₁,e₂]
  refine (reset_thin hl (countMean_le hΨ (by norm_num) w.u0.le w.hv (by linarith) w.card)
    fun n hn => countMean_thin hΨ (by norm_num) w.u0.le w.hv (by linarith) z ?_).trans
      (le_of_eq ?_)
  · refine hn.trans (Nat.floor_le_of_le ?_)
    rw [lev_two]; linarith
  · rw [lev_two]; congr 2; ring

open Classical in
/-- **The laws agree on the window of the pair.** -/
theorem split_compare (h : NodeOK N d 1 1 v τ H) (w : PairWindow d k N v 10 τ (rowRate d) R u)
    (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (k₁ : RowCoin c₁ d f) (k₂ : RowCoin c₂ d f)
    (hf : RowTest v f) (hz : |z| ≤ 2*R) (hL : u ≤ 2*H) (hs : 80*τ*u ≤ 1) :
    |(WindowHomogeneous.pairLaw h.geo H c₁ c₂).real
        {x | z ≤ winS h.geo R c₁ c₂ x ∧ E (poolU h.geo x z)}-
      (trialLaw d k v 10 (rowRate d) u).real {ω | z ≤ trialSum R f ω ∧ E (stateU ω.1 z)}| ≤
        8*Real.exp (-(d:ℝ)/80) := by
  have hd : (0:ℝ) < d := by exact_mod_cast w.d0
  have hRu : R ≤ u := by linarith [w.R0,w.Ru]
  have e₂ : (d:ℝ)/lev d 1 1 = 20 := by rw [lev_two]; field_simp
  have hfl : ⌊rowRate d+rowRate d⌋₊ ≤ d := Nat.floor_le_of_le (by unfold rowRate; linarith)
  rw [hom_split h w.card c₁ c₂ k₁ k₂ hf w.R0 hRu (hz.trans w.Ru) hL (by rw [e₂]; linarith),
    pair_obs w (hf.up d) hf.range hz,pair_side w.l0 hfl (splitObs_obs w.R0 hf.range E z)
      w.κ0.le w.u0.le w.hv w.clip hRu (hz.trans w.Ru),abs_sub_comm]
  exact counts_compare (splitObs_obs w.R0 hf.range E z) w hs

open Classical in
theorem union_compare (h : NodeOK N d 1 1 v τ H) (w : PairWindow d k N v 10 τ (rowRate d) R u)
    (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (hz : |z| ≤ 2*R) (hL : u ≤ 2*H)
    (hs : 80*τ*u ≤ 1) :
    |(WindowHomogeneous.pairLaw h.geo H c₁ c₂).real {x | E (poolU h.geo x z)}-
      (trialLaw d k v 10 (rowRate d) u).real {ω | E (stateU ω.1 z)}| ≤
        8*Real.exp (-(d:ℝ)/80) := by
  have hd : (0:ℝ) < d := by exact_mod_cast w.d0
  have hRu : R ≤ u := by linarith [w.R0,w.Ru]
  have e₂ : (d:ℝ)/lev d 1 1 = 20 := by rw [lev_two]; field_simp
  have hfl : ⌊rowRate d+rowRate d⌋₊ ≤ d := Nat.floor_le_of_le (by unfold rowRate; linarith)
  rw [hom_union h w.card c₁ c₂ w.R0 hRu (hz.trans w.Ru) hL (by rw [e₂]; linarith),
    pair_union w,pair_side w.l0 hfl (unionObs_obs w.R0 E)
      w.κ0.le w.u0.le w.hv w.clip hRu (hz.trans w.Ru),abs_sub_comm]
  exact counts_compare (unionObs_obs w.R0 E) w hs

/-- The probability that a row leaves the window `[-R,R]`. -/
def leaveErr (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (d : ℕ) (R : ℝ) : ℝ :=
  c₁.pass d 1 R+(1-c₁.pass d 1 (-R))+(c₂.pass d 1 R+(1-c₂.pass d 1 (-R)))+4*readErr d 1 1

/-- The window `[-H,H]` of the tree against the window `[-R,R]`. -/
theorem window_compare (h : NodeOK N d 1 1 v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂)
    (hR : 0 ≤ R) (hH : R < H) (hz : |z| ≤ 2*R) :
    |(WindowHomogeneous.pairLaw h.geo H c₁ c₂).real
        {x | z ≤ WindowHomogeneous.cutS h.geo H c₁ c₂ x ∧ E (poolU h.geo x z)}-
      (WindowHomogeneous.pairLaw h.geo H c₁ c₂).real
        {x | z ≤ winS h.geo R c₁ c₂ x ∧ E (poolU h.geo x z)}| ≤ leaveErr c₁ c₂ d R := by
  haveI := pairLaw_prob h c₁ c₂
  set μ := WindowHomogeneous.pairLaw h.geo H c₁ c₂ with hμ
  have m := WindowHomogeneous.cut_measurable h c₁ c₂
  have t := cut_tails h c₁ c₂
  simp only [Nat.cast_one,one_mul] at t
  let T := WindowHomogeneous.cutA h.geo H c₁ c₂
  let Q := WindowHomogeneous.cutB h.geo H c₁ c₂
  have low {X : mSpace N d 1 1 (c₁.C × c₂.C) → ℝ} (hX : Measurable X) (w : ℝ) :
      μ.real {x | X x < w} = 1-measuredCutoffTail μ X w := by
    have := probReal_compl_eq_one_sub (μ := μ) (hX (measurableSet_Ici (a := w)))
    rw [← show ({x | X x < w} : Set _) = (X ⁻¹' Set.Ici w)ᶜ by ext x; simp] at this
    exact this
  have r₁ : R ∈ Set.Ioc (-H) H := ⟨by linarith,hH.le⟩
  have r₂ : -R ∈ Set.Ioc (-H) H := ⟨by linarith,by linarith⟩
  have hsz : 5*(1*d) ≤ 3*N := by have := h.geo.facts; omega
  have b₂ : 0 ≤ readErr d 1 1 ∧ 0 ≤ c₂.pass d 1 R ∧ c₂.pass d 1 (-R) ≤ 1 :=
    ⟨by unfold readErr; positivity,
      c₂.pass_nonneg h.win h.geo.b_pos (abs_le.mpr ⟨by rw [Nat.cast_one]; linarith,by rw [Nat.cast_one]; linarith⟩),
      c₂.pass_le_one h.win h.geo.b_pos hsz (abs_le.mpr ⟨by rw [Nat.cast_one]; linarith,by rw [Nat.cast_one]; linarith⟩)⟩
  let B₁ := {x | T x < -R}
  let B₂ := {x | R ≤ T x}
  let B₃ := {x | z+R ≤ R ∧ Q (z+R) x < -R}
  let B₄ := {x | -R ≤ z-R ∧ R ≤ Q (z-R) x}
  have p₁ : μ.real B₁ ≤ 1-c₁.pass d 1 (-R)+readErr d 1 1 := by
    rw [low m.1]; linarith [(abs_le.mp (t.1 _ r₂)).1]
  have p₂ : μ.real B₂ ≤ c₁.pass d 1 R+readErr d 1 1 := by
    have := (abs_le.mp (t.1 _ r₁)).2
    change measuredCutoffTail μ T R ≤ _; linarith
  have hz' := abs_le.mp hz
  have p₃ : μ.real B₃ ≤ 1-c₂.pass d 1 (-R)+readErr d 1 1 := by
    by_cases hc : z+R ≤ R
    · have : B₃ = {x | Q (z+R) x < -R} := by ext x; simp [B₃,hc]
      rw [this,low (m.2 _)]
      linarith [(abs_le.mp (t.2 (z+R) ⟨by linarith,by linarith⟩ _ r₂)).1]
    · have : B₃ = ∅ := by ext x; simp [B₃,hc]
      rw [this,measureReal_empty]; linarith [b₂.2.2,b₂.1]
  have p₄ : μ.real B₄ ≤ c₂.pass d 1 R+readErr d 1 1 := by
    by_cases hc : -R ≤ z-R
    · have : B₄ = {x | R ≤ Q (z-R) x} := by ext x; simp [B₄,hc]
      rw [this]
      have := (abs_le.mp (t.2 (z-R) ⟨by linarith,by linarith⟩ _ r₁)).2
      change measuredCutoffTail μ (Q (z-R)) R ≤ _; linarith
    · have : B₄ = ∅ := by ext x; simp [B₄,hc]
      rw [this,measureReal_empty]; linarith [b₂.2.1,b₂.1]
  have hB : μ.real (B₁ ∪ B₂ ∪ (B₃ ∪ B₄)) ≤ leaveErr c₁ c₂ d R := by
    have s₁ := measureReal_union_le (μ := μ) (B₁ ∪ B₂) (B₃ ∪ B₄)
    have s₂ := measureReal_union_le (μ := μ) B₁ B₂
    have s₃ := measureReal_union_le (μ := μ) B₃ B₄
    unfold leaveErr; linarith
  have key : ∀ᵐ x ∂μ, x ∉ B₁ ∪ B₂ ∪ (B₃ ∪ B₄) →
      (z ≤ WindowHomogeneous.cutS h.geo H c₁ c₂ x ↔ z ≤ winS h.geo R c₁ c₂ x) := by
    filter_upwards [reg_ae (C := c₁.C × c₂.C) (α := pairCoin c₁ c₂) h] with x hx hn
    simp only [Set.mem_union,not_or] at hn
    obtain ⟨⟨n₁,n₂⟩,n₃,n₄⟩ := hn
    have eA : T x = parentClipCutoff (fun s => c₁.F x.1.2.1 (poolA h.geo x s)) (-H) H := by
      change parentClipCutoff _ (-(((1:ℕ):ℝ)*H)) (((1:ℕ):ℝ)*H) = _
      rw [Nat.cast_one,one_mul]
    have eB (s : ℝ) : Q s x =
        parentClipCutoff (fun t => c₂.F x.1.2.2 (poolB h.geo x s t)) (-H) H := by
      change parentClipCutoff _ (-(((1:ℕ):ℝ)*H)) (((1:ℕ):ℝ)*H) = _
      rw [Nat.cast_one,one_mul]
    rw [← winS_full]
    refine hx.window (c₂.shift _) hR hH hz ?_ ?_ (fun hc => ?_) fun hc => ?_
    · rw [← eA]; exact not_lt.mp n₁
    · rw [← eA]; exact not_le.mp n₂
    · rw [← eB]; exact not_lt.mp fun hh => n₃ ⟨hc,hh⟩
    · rw [← eB]; exact not_le.mp fun hh => n₄ ⟨hc,hh⟩
  have sub {A B : Set (mSpace N d 1 1 (c₁.C × c₂.C))} {D : Set (mSpace N d 1 1 (c₁.C × c₂.C))}
      (hs : ∀ᵐ x ∂μ, x ∉ D → x ∈ A → x ∈ B) : μ.real A ≤ μ.real B+μ.real D := by
    refine le_trans ?_ (measureReal_union_le B D)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hs] with x hx hA
    by_cases hD : x ∈ D
    · exact Or.inr hD
    · exact Or.inl (hx hD hA)
  rw [abs_le]
  constructor
  · have := sub (A := {x | z ≤ winS h.geo R c₁ c₂ x ∧ E (poolU h.geo x z)})
      (B := {x | z ≤ WindowHomogeneous.cutS h.geo H c₁ c₂ x ∧ E (poolU h.geo x z)})
      (D := B₁ ∪ B₂ ∪ (B₃ ∪ B₄)) (key.mono fun x hx hn hA => ⟨(hx hn).mpr hA.1,hA.2⟩)
    linarith
  · have := sub (B := {x | z ≤ winS h.geo R c₁ c₂ x ∧ E (poolU h.geo x z)})
      (A := {x | z ≤ WindowHomogeneous.cutS h.geo H c₁ c₂ x ∧ E (poolU h.geo x z)})
      (D := B₁ ∪ B₂ ∪ (B₃ ∪ B₄)) (key.mono fun x hx hn hA => ⟨(hx hn).mp hA.1,hA.2⟩)
    linarith

end
end GainNodes
