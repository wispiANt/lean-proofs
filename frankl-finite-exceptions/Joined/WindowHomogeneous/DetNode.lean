module

public import Joined.WindowHomogeneous.PoolCalc
public import Joined.WindowMerge.MergeScales

@[expose] public section

/-! 18.7 at a node of size above `A`: two children that pass on certificates `P₁`, `P₂`, and a
shifted parent test `P` with `P₁(S)`, `P₂(T)` ⇒ `P(S∪T)` or `Bad(S∪T)`. The parent test, cut off
by a deterministic cap, is again a `Child`, with the mean and moments of 14.3. -/

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
open WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- `Var X+(E|X-EX|^h)^{2/h}/100+1`. -/
def spread {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (h : ℝ) : ℝ :=
  (∫ x, (X x-∫ y, X y ∂μ)^2 ∂μ)+(∫ x, |X x-∫ y, X y ∂μ|^h ∂μ)^(2/h)/100+1

/-- The conclusion of `uniform_merge_scales` at one index, with `γ = 1/120`, `C = 2`. -/
def ScaleOK (h τ H d : ℝ) : Prop :=
  ∀ (m r l l₁ l₂ W : ℝ) (A B N : ℕ),
    1 ≤ m → 5*m ≤ 3*r → (N:ℝ) = r*d →
    (A:ℝ)+B ≤ (6/5)*m*d → 1/120*(m*d) ≤ l → 1/120*(m*d) ≤ l₁ → 1/120*(m*d) ≤ l₂ →
    0 ≤ W → W ≤ 2*m*H →
    let ρ := Real.sqrt (((A:ℝ)/(N-B:ℕ))*((B:ℝ)/(N-A:ℕ)))
    let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
    let e := 3*ε+2*ρ*Real.sqrt ε
    let k := 320*(d/l)*τ
    let p : ℝ := 17/8
    let coeff (u : ℝ) := 16*(u-1)*Real.sqrt (2*ρ)+8*k*(W/(u^(1/p)*(1-(u-1)/(p-1))^(1-1/p)))
    let loss (u : ℝ) := 4*u*(u-1)*(2*W)^(u-2)*e*W^2
    let extra := if r ≤ 10485760*m then (64:ℝ) else 0
    coeff 2 ≤ 1/16+extra ∧ coeff h ≤ 1/16+extra ∧ k*(2+4/(h-2))^2*W ≤ 1/16 ∧
    loss 2 ≤ 1 ∧ loss h ≤ 1 ∧
    ∀ w ∈ Set.Icc 0 W, ε*w ≤ 1/(2*(m*d)) ∧
      4*w^2*ε+(2*h*w^h*ε)^(2/h)/100 ≤ 1

variable {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}

/-- `e(z)` of 18.7: the bad pools, and a child near its bottom. -/
def nodeErr (c₁ : Child N d v P₁ H a) (c₂ : Child N d v P₂ H b) (Bad : Finset (Fin N) → Prop)
    (z : ℝ) : ℝ :=
  poolProb d (a+b) v z Bad+
    ((1-c₁.pass (-(a*H)/2)+(Real.exp (-nodeRate d (a+b)/12)+Real.exp (-c₁.l/12)))+
      (1-c₂.pass (-(b*H)/2)+(Real.exp (-nodeRate d (a+b)/12)+Real.exp (-c₂.l/12))))

theorem nodeErr_continuous (c₁ : Child N d v P₁ H a) (c₂ : Child N d v P₂ H b)
    (Bad : Finset (Fin N) → Prop) : Continuous (nodeErr c₁ c₂ Bad) :=
  (poolProb_continuous _ _ _ _).add continuous_const

theorem cost_mono {u z x h : ℝ} {e E : ℝ → ℝ} (hu : -x ≤ u) (huz : u ≤ z) (hz : z ≤ x)
    (hE : Continuous E) (hE₀ : ∀ t ∈ Set.Icc (-x) x, 0 ≤ E t) (he : IntervalIntegrable e volume u z)
    (he₁ : ∀ t ∈ Set.Icc u z, e t ≤ E t) (hh : 0 ≤ h) :
    ∫ t in u..z, (1+|t|)^h*e t ≤ ∫ t in -x..x, (1+|t|)^h*E t := by
  have hc : Continuous fun t : ℝ => (1+|t|)^h :=
    (continuous_const.add continuous_abs).rpow_const fun t => Or.inr hh
  calc
    _ ≤ ∫ t in u..z, (1+|t|)^h*E t := by
      refine intervalIntegral.integral_mono_on huz (he.continuousOn_mul hc.continuousOn)
        ((hc.mul hE).intervalIntegrable _ _) fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (he₁ t ht) (by positivity)
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_interval hu huz hz ?_
        ((hc.mul hE).intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (by positivity) (hE₀ t ⟨ht.1.le,ht.2⟩)

theorem tail_min {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → ℝ) {c z : ℝ}
    (h : z ≤ c) : measuredCutoffTail μ (fun x => min (T x) c) z = measuredCutoffTail μ T z := by
  unfold measuredCutoffTail
  congr 1; ext x
  simp only [Set.mem_setOf_eq,le_min_iff,h,and_true]

theorem tail_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ) : Antitone (measuredCutoffTail μ T) := fun _ _ h =>
  measureReal_mono fun _ hx => h.trans hx

set_option maxHeartbeats 4000000 in
theorem det_node (g : Geo N d a b) (w : ScoreWin N d v τ H) (hH : 0 < H) {r h : ℝ}
    (hr : (N:ℝ) = r*d) (hh : 2 < h) (hhp : h < 17/8) (hsc : ScaleOK h τ H d)
    (c₁ : Child N d v P₁ H a) (c₂ : Child N d v P₂ H b)
    (h₁ : -(a*H)/2 ≤ c₁.hi) (h₂ : -(b*H)/2 ≤ c₂.hi)
    (P Bad : Finset (Fin N) → Prop) (hP : RightShift v P)
    (hQ : ∀ S T, Disjoint S T → P₁ S → P₂ T → P (S ∪ T) ∨ Bad (S ∪ T))
    (hcost : (∫ t in -((a+b:ℕ)*H)..((a+b:ℕ)*H), (1+|t|)^h*nodeErr c₁ c₂ Bad t) ≤ 1)
    (herr : ∀ t ∈ Set.Icc (-((a+b:ℕ)*H)) ((a+b:ℕ)*H), 0 ≤ nodeErr c₁ c₂ Bad t) :
    ∃ s : ℝ, |s-∫ x, c₁.X x ∂c₁.μ-∫ x, c₂.X x ∂c₂.μ| ≤
        (50*12800*(2+4/(h-2))^2+1)*τ/(a+b:ℕ)*(spread c₁.μ c₁.X h+spread c₂.μ c₂.X h) ∧
      ∃ c : Child N d v P H (a+b),
        s-(∫ t in -((a+b:ℕ)*H)..((a+b:ℕ)*H), nodeErr c₁ c₂ Bad t) ≤ ∫ x, c.X x ∂c.μ ∧
        |∫ x, c.X x ∂c.μ-s| ≤ 1 ∧ (∀ z, c.pass z = poolProb d (a+b) v z P) ∧
        spread c.μ c.X h ≤ (3/2)*(1+if r ≤ 10485760*(a+b:ℕ) then (64:ℝ) else 0)*
          (spread c₁.μ c₁.X h+spread c₂.μ c₂.X h)+50000001*((a+b:ℕ):ℝ)^(8/5:ℝ) := by
  classical
  have M := merge_num g w c₁.l_ge c₂.l_ge
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := g.facts
  have p₁ := pairsOf_mul d a
  have p₂ := pairsOf_mul d b
  haveI : NeZero (pairsOf d a) := ⟨by omega⟩
  haveI : NeZero (pairsOf d b) := ⟨by omega⟩
  haveI := g.order
  have hd : (0:ℝ) < d := by exact_mod_cast w.d_pos
  have ha : (0:ℝ) < a := by exact_mod_cast g.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast g.b_pos
  have hτ : 0 ≤ τ := by have := M.sigma; linarith
  set m : ℕ := a+b with hm
  have hmr : (m:ℝ) = a+b := by rw [hm]; push_cast; ring
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (by have := g.a_pos; omega : 1 ≤ m)
  have hm₀ : 0 < m := by have := g.a_pos; omega
  set l := nodeRate d m with hl
  set κ := (d:ℝ)/l with hκ
  have hκ₀ : 0 ≤ κ := div_nonneg hd.le M.l_pos.le
  have hmH : (0:ℝ) < m*H := by positivity
  have haH : 0 < a*H := by positivity
  have hbH : 0 < b*H := by positivity
  have hsumH : (m:ℝ)*H = a*H+b*H := by rw [hmr]; ring
  have e₁ := c₁.hi_le
  have e₂ := c₂.hi_le
  have tz (z : ℝ) : -l*κ*z = -z*d := rate_tilt M.l_pos z
  have sA := slotA_injOn (I := InRest d a) g.floor_lt.le
  have sB := slotA_injOn (I := InRest d b) g.floor_lt'.le
  let o : ℕ → ReservoirOutside (pairsOf d a) (pairsOf d b) (Fin 0) (Fin 0) (FarRest N d a b) :=
    fun i => .inl (slotA (pairsOf d a) (Fin 0) i)
  have sO : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ) := fun x hx y hy he =>
    slotA_injOn (I := Fin 0) g.floor_lt.le hx hy (Sum.inl_injective he)
  have hcap₁ := c₁.tail
  have hcap₂ := c₂.tail
  simp only [← tz] at hcap₁ hcap₂
  have hclip₁ : ∀ z ∈ Set.Ioc (-(a*H)) c₁.hi,
      |2*τ*(-l*κ*z)| ≤ l/18 ∧ |2*τ*(-l*κ*z)| ≤ c₁.l/18 := fun z hz => by
    have := M.clip z 0 (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
      (by rw [abs_zero]; exact hmH.le)
    simp only [mul_zero,abs_zero,add_zero] at this
    exact ⟨this.2.1,this.2.2.1⟩
  have hclip₂ : ∀ z ∈ Set.Ioc (-(b*H)) c₂.hi,
      |2*τ*(-l*κ*z)| ≤ l/18 ∧ |2*τ*(-l*κ*z)| ≤ c₂.l/18 := fun z hz => by
    have := M.clip 0 z (by rw [abs_zero]; exact hmH.le)
      (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    simp only [mul_zero,abs_zero,zero_add] at this
    exact ⟨this.2.1,this.2.2.2⟩
  have lo₁ : -(a*H) ≤ c₁.hi := c₁.lo_le
  have lo₂ : -(b*H) ≤ c₂.hi := c₂.lo_le
  have cc₁ := g.child_cards c₁.sizeI c₁.sizeO
  have cc₂ := g.child_cards' c₂.sizeI c₂.sizeO
  have hPT := parent_tail (K := pairsOf d m) (I := InRest d m) (O := OutRest N d m) c₁.α c₂.α
    c₁.α_nonneg c₂.α_nonneg c₁.α_sum c₂.α_sum v κ (-(m*H)) (m*H) l P (-(a*H)+-(b*H))
    (c₁.hi+c₂.hi) (slotA _ (InRest d a)) (slotA _ (InRest d b)) o sA sB sO (by linarith)
    (by linarith) hmH.le (by linarith) (by linarith) M.l_pos hκ₀
    (by rw [hl,nodeRate_floor]; have := pairsOf_mul d m; omega) g.cards.1 g.cards.2 hP M.jump
  have hMS := merge_survival (K := pairsOf d m) (I := InRest d m) (O := OutRest N d m) c₁.α c₂.α
    c₁.α_nonneg c₂.α_nonneg c₁.α_sum c₂.α_sum v κ (-(m*H)) (m*H) l c₁.F c₂.F
    (fun S => P S ∨ Bad S) (-(a*H)) c₁.hi (-(b*H)) c₂.hi (-(a*H)/2) (-(b*H)/2)
    (slotA _ (InRest d a)) (slotA _ (InRest d b)) o sA sB sO lo₁ lo₂
    (by linarith) hmH.le M.l_pos hκ₀ (by linarith) (by linarith)
    (by rw [hl,nodeRate_floor]; have := pairsOf_mul d m; omega) g.cards.1 g.cards.2 c₁.shift
    c₂.shift (fun q q' S T hST hS hT => hQ S T hST (c₁.cert q S hS) (c₂.cert q' T hT)) M.jump
  have hCT := child_tails (K₃ := c₁.K) (K₄ := c₂.K) (I₃ := c₁.I) (I₄ := c₂.I) (O₃ := c₁.O)
    (O₄ := c₂.O) c₁.α c₂.α c₁.α_nonneg c₂.α_nonneg c₁.α_sum c₂.α_sum (2*τ) M.sigma v κ
    (-(m*H)) (m*H) l c₁.l c₂.l c₁.F c₂.F (-(a*H)) c₁.hi (-(b*H)) c₂.hi (slotA _ (InRest d a))
    (slotA _ (InRest d b)) o sA sB sO lo₁ lo₂ (by linarith) hmH.le (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) M.l_pos
    (lt_of_lt_of_le (by unfold nodeRate; positivity) c₁.l_ge)
    (lt_of_lt_of_le (by unfold nodeRate; positivity) c₂.l_ge) hκ₀
    (g.floor_lt.trans_le c₁.K_ge) (g.floor_lt'.trans_le c₂.K_ge) c₁.l_floor c₂.l_floor
    cc₁.1 cc₂.1 cc₁.2 cc₂.2 hclip₁ hclip₂ c₁.shift c₂.shift M.gap M.jump
  set u := -(a*H)+-(b*H) with hu
  set z₁ := c₁.hi+c₂.hi with hz₁
  have huz : u ≤ z₁ := by linarith
  have hux : -((m:ℝ)*H) ≤ u := by linarith
  have hzx : z₁ ≤ m*H := by linarith
  obtain ⟨hTm,hTI,hTt⟩ := hPT
  obtain ⟨hX,hY⟩ := hCT
  let wt (r : MergeRef (pairsOf d a) (pairsOf d b) (InRest d a) (InRest d b) (Fin 0) (Fin 0)
    (FarRest N d a b) (Fin N) l × (c₁.C × c₂.C)) := mergeRefWeight l r.1*(c₁.α r.2.1*c₂.α r.2.2)
  let ν (r : MergeRef (pairsOf d a) (pairsOf d b) (InRest d a) (InRest d b) (Fin 0) (Fin 0)
    (FarRest N d a b) (Fin N) l × (c₁.C × c₂.C)) := Measure.pi (fun i => startOneTripleMeasure
      (paddedScores (mergeRefSlots l (slotA _ (InRest d a)) (slotA _ (InRest d b)) o sA sB sO
        r.1.1) r.1.2 v i) κ (-(m*H)) (m*H))
  haveI hν (r) : IsProbabilityMeasure (ν r) := by
    haveI hνi (i) : IsProbabilityMeasure (startOneTripleMeasure
      (paddedScores (mergeRefSlots l (slotA _ (InRest d a)) (slotA _ (InRest d b)) o sA sB sO
        r.1.1) r.1.2 v i) κ (-(m*H)) (m*H)) :=
      start_one_triple_probability _ _ _ _ (by linarith) hκ₀
        (padded_unmarked _ r.1.2 v κ _ _ M.jump i)
    unfold ν; infer_instance
  have hw₀ (r) : 0 ≤ wt r :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg l M.l_pos.le r.1.1) (Nat.cast_nonneg _))
      (mul_nonneg (c₁.α_nonneg _) (c₂.α_nonneg _))
  have hsum : ∑ r, wt r = 1 :=
    private_weight_sum _ c₁.α c₂.α (merge_ref_weight_sum l) c₁.α_sum c₂.α_sum
  let ζ := finitePathMixture wt ν
  haveI : IsProbabilityMeasure ζ := finite_path_mixture_prob wt ν hw₀ hsum
  let T := fun x : Sigma fun r : MergeRef (pairsOf d a) (pairsOf d b) (InRest d a) (InRest d b)
      (Fin 0) (Fin 0) (FarRest N d a b) (Fin N) l × (c₁.C × c₂.C) =>
        Fin (r.1.1.val+1) → StartOneTriple => parentClipCutoff
      (fun t => P (splitU (mergeRefSlots l (slotA _ (InRest d a)) (slotA _ (InRest d b)) o sA sB sO
        x.1.1.1) x.1.1.2 Sum.inl (Sum.inr ∘ Sum.inl) x.2 t)) u z₁
  let X := fun x : Sigma fun r : MergeRef (pairsOf d a) (pairsOf d b) (InRest d a) (InRest d b)
      (Fin 0) (Fin 0) (FarRest N d a b) (Fin N) l × (c₁.C × c₂.C) =>
        Fin (r.1.1.val+1) → StartOneTriple => parentClipCutoff
      (fun s => c₁.F x.1.2.1 (splitA (mergeRefSlots l (slotA _ (InRest d a)) (slotA _ (InRest d b))
        o sA sB sO x.1.1.1) x.1.1.2 Sum.inl x.2 s)) (-(a*H)) c₁.hi
  let Y := fun (s : ℝ) (x : Sigma fun r : MergeRef (pairsOf d a) (pairsOf d b) (InRest d a)
      (InRest d b) (Fin 0) (Fin 0) (FarRest N d a b) (Fin N) l × (c₁.C × c₂.C) =>
        Fin (r.1.1.val+1) → StartOneTriple) => parentClipCutoff
      (fun t => c₂.F x.1.2.2 (splitB (mergeRefSlots l (slotA _ (InRest d a)) (slotA _ (InRest d b))
        o sA sB sO x.1.1.1) x.1.1.2 (Sum.inr ∘ Sum.inl) x.2 s t)) (-(b*H)) c₂.hi
  let W x := X x+Y (X x) x
  let E := nodeErr c₁ c₂ Bad
  have hE : Continuous E := nodeErr_continuous c₁ c₂ Bad
  let err (z : ℝ) := min (measuredCutoffTail ζ W z) (E z)
  have hWT (z : ℝ) (hz : z ∈ Set.Icc u z₁) : measuredCutoffTail ζ W z-E z ≤
      measuredCutoffTail ζ T z := by
    rcases hz.1.eq_or_lt with h | h
    · have h₃ : measuredCutoffTail ζ T z = 1 := by
        unfold measuredCutoffTail
        rw [show {x | z ≤ T x} = Set.univ from Set.eq_univ_of_forall fun x => h ▸ (hTI x).1]
        exact probReal_univ
      have h₄ : measuredCutoffTail ζ W z ≤ 1 := measureReal_le_one
      have h₅ := herr z ⟨by linarith,by linarith [hz.2]⟩
      rw [h₃]; linarith
    · have hzz : |z| ≤ m*H := abs_le.mpr ⟨by linarith,by linarith [hz.2]⟩
      have h₃ := hMS z h.le (by linarith) (by linarith [hz.2])
      have h₄ := hTt z ⟨h,hz.2⟩
      have h₅ := (abs_le.mp (hX (-(a*H)/2) ⟨by linarith,h₁⟩)).1
      have h₆ := (abs_le.mp (hY (max (-(a*H)) (min (z-(-(b*H))) c₁.hi)) ⟨le_max_left _ _,
        max_le lo₁ (min_le_right _ _)⟩ (-(b*H)/2) ⟨by linarith,h₂⟩)).1
      simp only [tz] at h₃ h₄ h₅ h₆
      have h₇ := poolProb_or w hm₀ hzz P Bad
      have h₃' : measuredCutoffTail ζ W z ≤ poolProb d m v z (fun S => P S ∨ Bad S)+
        (1-measuredCutoffTail ζ X (-(a*H)/2))+
        (1-measuredCutoffTail ζ (Y (max (-(a*H)) (min (z-(-(b*H))) c₁.hi))) (-(b*H)/2)) := h₃
      have h₄' : measuredCutoffTail ζ T z = poolProb d m v z P := h₄
      have h₅' : -(Real.exp (-l/12)+Real.exp (-c₁.l/12)) ≤
        measuredCutoffTail ζ X (-(a*H)/2)-c₁.pass (-(a*H)/2) := h₅
      have h₆' : -(Real.exp (-l/12)+Real.exp (-c₂.l/12)) ≤ measuredCutoffTail ζ
        (Y (max (-(a*H)) (min (z-(-(b*H))) c₁.hi))) (-(b*H)/2)-c₂.pass (-(b*H)/2) := h₆
      rw [h₄']
      change _-nodeErr c₁ c₂ Bad z ≤ _
      unfold nodeErr
      linarith
  have hErr : IntervalIntegrable err volume u z₁ := by
    have k₁ := ((tail_antitone ζ W).antitoneOn (Set.uIcc u z₁)).intervalIntegrable (μ := volume)
    have k₂ := hE.intervalIntegrable (μ := volume) u z₁
    rw [intervalIntegrable_iff] at k₁ k₂ ⊢
    exact k₁.inf k₂
  have herr₀ (t) (ht : t ∈ Set.Icc u z₁) : 0 ≤ err t :=
    le_min measureReal_nonneg (herr t ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmrr : 5*(m:ℝ) ≤ 3*r := by
    have h₃ : 5*((m:ℝ)*d) ≤ 3*(N:ℝ) := by exact_mod_cast g.size
    rw [hr] at h₃
    exact le_of_mul_le_mul_right (by linarith) hd
  have hcA : Fintype.card (PoolPositions (pairsOf d a) (InRest d a) (Fin 0)) =
      a*d+pairsOf d a := by simp only [Fintype.card_sum,Fintype.card_fin]; omega
  have hcB : Fintype.card (PoolPositions (pairsOf d b) (InRest d b) (Fin 0)) =
      b*d+pairsOf d b := by simp only [Fintype.card_sum,Fintype.card_fin]; omega
  have key : (1:ℝ)/120*(m*d) ≤ l := by
    rw [hl]; unfold nodeRate; nlinarith [mul_pos (by linarith : (0:ℝ) < m) hd]
  have hmd : (m:ℝ)*d ≤ 3*(a*d) ∧ (m:ℝ)*d ≤ 3*(b*d) := by
    constructor <;> [exact_mod_cast (by omega : m*d ≤ 3*(a*d));
      exact_mod_cast (by omega : m*d ≤ 3*(b*d))]
  have k₁ : (1:ℝ)/120*(m*d) ≤ c₁.l := by
    refine le_trans ?_ c₁.l_ge; unfold nodeRate; linarith [hmd.1]
  have k₂ : (1:ℝ)/120*(m*d) ≤ c₂.l := by
    refine le_trans ?_ c₂.l_ge; unfold nodeRate; linarith [hmd.2]
  have hS := hsc m r l c₁.l c₂.l (2*m*H)
    (Fintype.card (PoolPositions (pairsOf d a) (InRest d a) (Fin 0)))
    (Fintype.card (PoolPositions (pairsOf d b) (InRest d b) (Fin 0))) N hm₁ hmrr hr
    (by
      rw [hcA,hcB]
      have : 5*((a*d+pairsOf d a)+(b*d+pairsOf d b)) ≤ 6*(m*d) := by omega
      have : (5:ℝ)*(((a*d+pairsOf d a:ℕ):ℝ)+((b*d+pairsOf d b:ℕ):ℝ)) ≤ 6*(m*d) := by
        exact_mod_cast this
      linarith) key k₁ k₂ (by positivity) le_rfl
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩ := hS
  have hstep := cap_step_any_clip (K₃ := c₁.K) (K₄ := c₂.K) (I₃ := c₁.I) (I₄ := c₂.I)
    (O₃ := c₁.O) (O₄ := c₂.O) (O₁ := Fin 0) (O₂ := Fin 0) (Z := FarRest N d a b)
    c₁.μ c₂.μ c₁.X c₂.X c₁.meas c₂.meas ζ T (fun _ => 0) err m
    (if r ≤ 10485760*(m:ℝ) then (64:ℝ) else 0) hm₁ (by split_ifs <;> norm_num)
    c₁.α c₂.α c₁.α_nonneg c₂.α_nonneg c₁.α_sum c₂.α_sum (2*τ) M.sigma v κ (-(m*H)) (m*H)
    l c₁.l c₂.l c₁.F c₂.F (-(a*H)) c₁.hi (-(b*H)) c₂.hi (2*m*H) h τ (by linarith) (by linarith)
    hux hzx lo₁ lo₂ (by positivity) (by linarith) (by linarith) hh hhp hτ w.bound
    (slotA _ (InRest d a)) (slotA _ (InRest d b)) o M.l_pos
    (lt_of_lt_of_le (by unfold nodeRate; positivity) c₁.l_ge)
    (lt_of_lt_of_le (by unfold nodeRate; positivity) c₂.l_ge) hκ₀ (by linarith) hmH.le
    (by linarith) (by linarith) (by linarith) hclip₁ hclip₂
    (g.floor_lt.trans_le c₁.K_ge) (g.floor_lt'.trans_le c₂.K_ge) c₁.l_floor c₂.l_floor
    cc₁.1 cc₂.1 cc₁.2 cc₂.2 c₁.mem c₂.mem hcap₁ hcap₂ 12800 (by norm_num)
    (by
      have hk : κ = 40/(m:ℝ) := M.kappa
      rw [hk]; exact le_of_eq (by ring))
    (fun s hs t ht => by
      have := M.clip s t (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩)
        (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      exact this)
    c₁.l_floor' c₂.l_floor' sA sB sO (by rw [hcA,Fintype.card_fin]; omega)
    (by rw [hcB,Fintype.card_fin]; omega) c₁.shift c₂.shift M.gap M.jump hTm
    (Filter.Eventually.of_forall hTI) intervalIntegrable_const hErr (fun _ _ => le_rfl) herr₀
    (fun t ht => ⟨by
      have := min_le_left (measuredCutoffTail ζ W t) (E t)
      change 0 ≤ measuredCutoffTail ζ W t+(0-err t); simp only [err]; linarith,by
      change measuredCutoffTail ζ W t+(0-err t) ≤ measuredCutoffTail ζ T t
      have h₃ := hWT t ht
      have h₄ : 0 ≤ measuredCutoffTail ζ T t := measureReal_nonneg
      simp only [err]
      rcases min_cases (measuredCutoffTail ζ W t) (E t) with h | h <;> rw [h.1] <;> linarith⟩)
    (by
      simp only [zero_add]
      exact (cost_mono hux huz hzx hE herr hErr (fun t _ => min_le_right _ _)
        (by linarith)).trans hcost)
    (fun t ht => ⟨(s₆ t ht).1.trans M.tau,(s₆ t ht).2⟩)
    (by simpa only [Fintype.card_fin] using s₁) (by simpa only [Fintype.card_fin] using s₂)
    s₃ (by simpa only [Fintype.card_fin] using s₄) (by simpa only [Fintype.card_fin] using s₅)
  obtain ⟨q₁,cap,hcap,q₂,q₃,q₄⟩ := hstep
  have hcu : u ≤ cap := hcap.1
  have hcz : cap ≤ z₁ := hcap.2
  have hu' : u = -((m:ℝ)*H) := by rw [hu,hsumH]; ring
  have hint : (∫ t in u..z₁, (0-err t)) = -∫ t in u..z₁, err t := by
    simp only [zero_sub,intervalIntegral.integral_neg]
  have hle : ∫ t in u..z₁, err t ≤ ∫ t in -((m:ℝ)*H)..(m*H), E t := by
    have := cost_mono (h := 0) hux huz hzx hE herr hErr (fun t _ => min_le_right _ _) le_rfl
    simpa only [Real.rpow_zero,one_mul] using this
  refine ⟨∫ x, W x ∂ζ,q₁,⟨_,_,ζ,inferInstance,fun x => min (T x) cap,hTm.min measurable_const,cap,
    by linarith,by linarith,Filter.Eventually.of_forall fun x => ⟨by
      rw [← hu']; exact le_min (hTI x).1 hcu,min_le_right _ _⟩,Unit,inferInstance,fun _ => 1,
    fun _ => zero_le_one,by simp,fun _ => P,fun _ => hP,fun _ _ h => h,pairsOf d m,InRest d m,
    OutRest N d m,inferInstance,inferInstance,inferInstance,inferInstance,?_,?_,l,le_rfl,?_,?_,
    le_rfl,?_⟩,?_,?_,fun z => by simp [Child.pass,poolProb,hl],?_⟩
  · have := pairsOf_mul d m
    rw [Fintype.card_fin]; omega
  · have := pairsOf_mul d m
    rw [Fintype.card_fin]; omega
  · rw [hl,nodeRate_floor]; have := pairsOf_mul d m; omega
  · rw [hl,nodeRate_floor]; have := pairsOf_mul d m; omega
  · intro z hz
    rw [tail_min ζ T hz.2]
    have := hTt z ⟨by rw [hu']; exact hz.1,hz.2.trans hcz⟩
    simp only [tz] at this
    simpa using this
  · change _ ≤ ∫ x, min (T x) cap ∂ζ
    rw [q₂,hint]
    change _ ≤ ∫ x, W x ∂ζ+_
    linarith
  · change |∫ x, min (T x) cap ∂ζ-∫ x, W x ∂ζ| ≤ 1
    rw [q₂]; exact q₃
  · change (∫ x, (min (T x) cap-∫ y, min (T y) cap ∂ζ)^2 ∂ζ)+
      (∫ x, |min (T x) cap-∫ y, min (T y) cap ∂ζ|^h ∂ζ)^(2/h)/100+1 ≤ _
    rw [q₂]; exact q₄

end
end WindowHomogeneous
