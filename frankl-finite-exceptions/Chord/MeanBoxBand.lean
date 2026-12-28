module

public import Chord.MeanBoxParam
public import Chord.ChordMeanSlopeFromPointwise
public import Chord.LowerEOriginIdentify

@[expose] public section

/-! From the tests of a band to both slope estimates there. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- The expression of the pointwise lemma. -/
theorem value_eq {T : Test} {pos : Bool} {d : ℕ} {a m δ M V : ℝ} (ha : 0 < a) :
    let s := if pos then a else -a
    let j := curveJ m δ s
    let w := curveW d m V s
    let p : CurveParameters := (m,δ,V)
    value T pos a m (if pos then δ else 1-δ) M V (d : ℝ)⁻¹ =
      (if T.lo then 1 else -1)*(j*kernelMomentMean m s/s-M-(T.b/1048576 : ℝ)*(w+j-1/2)/(V*s))+
        curveAffineCorrection d p (T.A₀/1048576) (T.A₁/1048576) s := by
  intro s j w p
  have hr := ratio_pos ha (tilt pos m*a)
  have hY := Y_pos ha
  have hj : j = (if pos then δ else 1-δ)*(a*ratio a (tilt pos m*a))+excess a (tilt pos m*a) := by
    unfold j curveJ s
    rw [kernelRatio_eq pos m ha,excess,damp]
    have hE := Real.exp_pos (-a)
    cases pos
    · simp only [Bool.false_eq_true,ite_false]
      have h₁ : Real.exp (-a)-1 = -Y a := by unfold Y; ring
      rw [h₁]
      have h₂ : Real.exp (-a) = 1-Y a := by unfold Y; ring
      rw [h₂]; field_simp; ring
    · simp only [ite_true]
      have h₁ : 1/(Real.exp a-1) = Real.exp (-a)/Y a := by
        have h₂ : Real.exp a*Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
        have h₃ : Real.exp a-1 = Real.exp a*Y a := by unfold Y; linear_combination h₂
        rw [h₃,div_eq_div_iff (mul_pos (Real.exp_pos _) hY).ne' hY.ne']
        linear_combination (-Y a)*h₂
      rw [h₁]; ring
  have hw : w = (1+(d : ℝ)⁻¹)*(V*(grow a (tilt pos m*a)/(1+(d : ℝ)⁻¹*V*grow a (tilt pos m*a)))) := by
    unfold w curveW curveTau curveDenominator s
    rw [g_eq,← grow,one_div,div_eq_mul_inv V,mul_comm V (d : ℝ)⁻¹]; ring
  have hR : kernelMomentMean m s/s = moment a (tilt pos m*a) := moment_eq pos m ha
  have hk := kernelRatio_eq pos m ha
  have hs : |s| = a := by cases pos <;> simp [s,abs_of_pos ha]
  have hks : kernelRatio m s/s = ratio a (tilt pos m*a) := by
    unfold s; rw [hk]; cases pos <;> simp <;> field_simp
  have hka : |kernelRatio m s| = a*ratio a (tilt pos m*a) := by
    unfold s; rw [hk]; cases pos <;> simp [abs_of_pos ha,abs_of_pos hr]
  have hc : curveAffineCorrection d p (T.A₀/1048576) (T.A₁/1048576) s =
      ((T.A₀/1048576 : ℝ)+T.A₁/1048576*a)*(w-(1-j+ratio a (tilt pos m*a)))-T.A₁/1048576*(a*ratio a (tilt pos m*a)) := by
    unfold curveAffineCorrection; rw [hs]; change _*(w-(1-j+kernelRatio m s/s))-_*|kernelRatio m s| = _
    rw [hks,hka]
  rw [hc,mul_div_assoc,hR]
  unfold value; dsimp only; unfold Z
  rw [← hj,← hw]
  clear_value j w
  have hsign : (if T.lo then 1 else -1)*(-((T.b/1048576 : ℝ)*(w+j-1/2)/(V*s))) =
      (if T.lo = pos then -1 else 1)*((T.b/1048576 : ℝ)*(w+j-1/2)/(V*a)) := by
    unfold s
    cases T.lo <;> cases pos <;> simp <;> ring
  linear_combination -hsign

/-- What the kernel checks for one band. -/
structure Checked (u v : ℕ) (low up : List Piece) : Prop where
  pieces : bandCheck v low up = true
  class₁ : v ≤ 1792 ∨ 1792 ≤ u
  class₂ : v ≤ 6912 ∨ 6912 ≤ u
  point (pos : Bool) : ∀ t ∈ expand pos v low up, ∀ {a m f M V h : ℝ}, 0 < a → 0 < m → (u : ℝ)/16384 ≤ m →
    m ≤ (v : ℝ)/16384 → Param t m f M V h → 0 ≤ value t pos a m f M V h

theorem checked_of {u v : ℕ} {low up : List Piece} {TP TN : List Test} (h : bandCheck v low up = true)
    (h₁ : v ≤ 1792 ∨ 1792 ≤ u) (h₂ : v ≤ 6912 ∨ 6912 ≤ u)
    (eP : TP = expand true v low up) (eN : TN = expand false v low up)
    (cP : cover true 20 0 16384 u v TP = true) (cN : cover false 20 0 16384 u v TN = true)
    (tP : tails true u v TP = true) (tN : tails false u v TN = true) : Checked u v low up := by
  refine ⟨h,h₁,h₂,fun pos t ht a m f M V k ha hm hu hv P => ?_⟩
  have hv' : v ≤ 8192 := Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  cases pos
  · exact value_nonneg hv' cN tN ha hm hu hv (eN ▸ ht) P
  · exact value_nonneg hv' cP tP ha hm hu hv (eP ▸ ht) P

variable {u v : ℕ} {low up : List Piece}

theorem Checked.lower (C : Checked u v low up) {d : ℕ} (hd : 0 < d) {L m V : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hu : (u : ℝ)/16384 < m) (hv : m ≤ (v : ℝ)/16384)
    (hG : chordLevelDeficit d m (V/(d : ℝ)) L ∈ Icc (2/3-(2/5)*m) (109/100))
    (hV : (1+chordLevelDeficit d m (V/(d : ℝ)) L)*(1-m) ≤ V) (hcap : (d : ℝ)⁻¹*V ≤ m*(1-m))
    (hs : (d : ℝ)⁻¹ ≤ chordRangeMeanStep m) :
    458/1000-(23/100)*chordLevelDeficit d m (V/(d : ℝ)) L-(8/100)*m ≤ -levelDifferential d L m V (1,0) := by
  have hB := C.pieces
  simp only [bandCheck,Bool.and_eq_true] at hB
  have hv8 : v ≤ 8192 := Nat.le_of_ble_eq_true hB.2
  have hvr : (v : ℝ) ≤ 8192 := by exact_mod_cast hv8
  set δ := chordLevelDeficit d m (V/(d : ℝ)) L with hδ
  have hst : ((699050-(128*v/5+1) : ℕ) : ℝ) ≤ 1048576*δ := by
    have h₁ := cl (128*v) (d := 5) (by norm_num)
    rw [Nat.cast_sub (by omega)]; push_cast at h₁ ⊢; linarith [hG.1]
  obtain ⟨p,hp,h₀,h₁,-⟩ := chain_sound (e := 1142948) (x := 1048576*δ) (by push_cast; linarith [hG.2]) hB.1.1 hst
  have h1m : 0 < 1-m := by linarith
  have hδ0 : 0 < 1+δ := by linarith [hG.1]
  have hV0 : 0 < V := (mul_pos hδ0 h1m).trans_le hV
  have hV' : (1+(p.d₀ : ℝ)/1048576)*(1-m) ≤ V :=
    (mul_le_mul_of_nonneg_right (by linarith) h1m.le).trans hV
  have h := finiteChordLevel_meanSlope_bound_of_normalized_pointwise hd (direction := 1) (β := p.b/1048576)
    (M := 458/1000-(23/100)*δ-(8/100)*m) ⟨hm,by linarith⟩ hV0 hL
    (fun pos => ((if pos then p.p₀ else p.q₀ : ℕ) : ℝ)/1048576) (fun pos => ((if pos then p.p₁ else p.q₁ : ℕ) : ℝ)/1048576) ?_
  · linarith
  · dsimp only; rw [← hδ]; intro pos a ha
    have P (x : ℕ) := param_low (pos := pos) (e := p.d₀) (d := x) (A₀ := if pos then p.p₀ else p.q₀)
      (A₁ := if pos then p.p₁ else p.q₁) (b := p.b) hm hv hV' hcap (by positivity : 0 ≤ (d : ℝ)⁻¹) hs
    have mem (t : Test) (ht : t ∈ ends true pos v p) : t ∈ expand pos v low up :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,ht⟩)
    have q := value_between (M := fun δ => 458/1000-(23/100)*δ-(8/100)*m) (k := 458/1000-(8/100)*m) (l := -(23/100))
      (δ := δ) (fun _ => by ring) rfl rfl rfl rfl (by linarith) (by linarith)
      (C.point pos _ (mem _ List.mem_cons_self) ha hm hu.le hv (P p.d₀))
      (C.point pos _ (mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ha hm hu.le hv (P p.d₁))
    rw [value_eq ha] at q
    exact q

theorem Checked.upper (C : Checked u v low up) {d : ℕ} (hd : 0 < d) {L m V : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hu : (u : ℝ)/16384 < m) (hv : m ≤ (v : ℝ)/16384)
    (hG : chordLevelDeficit d m (V/(d : ℝ)) L ∈ Icc ((2-m)/3) (28/25))
    (hV : (196/100+chordLevelDeficit d m (V/(d : ℝ)) L)*(1-m-chordRangeWidth m) ≤ V)
    (hcap : (d : ℝ)⁻¹*V ≤ chordRangeVarianceCap m) (hs : (d : ℝ)⁻¹ ≤ chordRangeMeanStep m) :
    -levelDifferential d L m V (1,0) ≤ 39/100-(2/100)*chordLevelDeficit d m (V/(d : ℝ)) L+(11/100)*m := by
  have hB := C.pieces
  simp only [bandCheck,Bool.and_eq_true] at hB
  have hv8 : v ≤ 8192 := Nat.le_of_ble_eq_true hB.2
  have hvr : (v : ℝ) ≤ 8192 := by exact_mod_cast hv8
  set δ := chordLevelDeficit d m (V/(d : ℝ)) L with hδ
  have hst : (((2097152-64*v)/3 : ℕ) : ℝ) ≤ 1048576*δ := by
    have h₁ := fl (2097152-64*v) 3
    rw [Nat.cast_sub (by omega)] at h₁; push_cast at h₁ ⊢; linarith [hG.1]
  obtain ⟨p,hp,h₀,h₁,hd₁⟩ := chain_sound (e := 1174406) (x := 1048576*δ) (by push_cast; linarith [hG.2]) hB.1.2 hst
  have h1m : 0 < 1-m-chordRangeWidth m := by unfold chordRangeWidth; split_ifs <;> linarith
  have hδ0 : 0 < 196/100+δ := by linarith [hG.1]
  have hV0 : 0 < V := (mul_pos hδ0 h1m).trans_le hV
  have hd₀ : p.d₀ ≤ 2097152 := by
    have : (p.d₀ : ℝ) ≤ p.d₁ := h₀.trans h₁
    exact le_trans (by exact_mod_cast this) hd₁
  have hV' : (196/100+(p.d₀ : ℝ)/1048576)*(1-m-chordRangeWidth m) ≤ V :=
    (mul_le_mul_of_nonneg_right (by linarith) h1m.le).trans hV
  have h := finiteChordLevel_meanSlope_bound_of_normalized_pointwise hd (direction := -1) (β := p.b/1048576)
    (M := 39/100-(2/100)*δ+(11/100)*m) ⟨hm,by linarith⟩ hV0 hL
    (fun pos => ((if pos then p.p₀ else p.q₀ : ℕ) : ℝ)/1048576) (fun pos => ((if pos then p.p₁ else p.q₁ : ℕ) : ℝ)/1048576) ?_
  · linarith
  · dsimp only; rw [← hδ]; intro pos a ha
    have P {x : ℕ} (hx : x ≤ 2097152) := param_up (pos := pos) (e := p.d₀) (d := x) (A₀ := if pos then p.p₀ else p.q₀)
      (A₁ := if pos then p.p₁ else p.q₁) (b := p.b) hm hu hv hv8 C.class₁ C.class₂ hx hV' hcap
      (by positivity : 0 ≤ (d : ℝ)⁻¹) hs
    have mem (t : Test) (ht : t ∈ ends false pos v p) : t ∈ expand pos v low up :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,ht⟩)
    have ea (x : ℕ) : (mkTest false pos v p.d₀ x (if pos then p.p₀ else p.q₀) (if pos then p.p₁ else p.q₁) p.b).lo = false ∧
        (mkTest false pos v p.d₀ x (if pos then p.p₀ else p.q₀) (if pos then p.p₁ else p.q₁) p.b).A₀ = (if pos then p.p₀ else p.q₀) ∧
        (mkTest false pos v p.d₀ x (if pos then p.p₀ else p.q₀) (if pos then p.p₁ else p.q₁) p.b).A₁ = (if pos then p.p₁ else p.q₁) ∧
        (mkTest false pos v p.d₀ x (if pos then p.p₀ else p.q₀) (if pos then p.p₁ else p.q₁) p.b).b = p.b := by
      unfold mkTest; simp only [Bool.false_eq_true,ite_false]
      by_cases h₁ : v ≤ 1792 <;> by_cases h₂ : v ≤ 6912 <;> simp only [h₁,h₂,ite_true,ite_false] <;> exact ⟨trivial,trivial,trivial,trivial⟩
    obtain ⟨a₀,a₁,a₂,a₃⟩ := ea p.d₀
    obtain ⟨b₀,b₁,b₂,b₃⟩ := ea p.d₁
    have q := value_between (M := fun δ => 39/100-(2/100)*δ+(11/100)*m) (k := 39/100+(11/100)*m) (l := -(2/100))
      (δ := δ) (fun _ => by ring) (a₀.trans b₀.symm) (a₁.trans b₁.symm) (a₂.trans b₂.symm) (a₃.trans b₃.symm)
      (by linarith) (by linarith)
      (C.point pos _ (mem _ List.mem_cons_self) ha hm hu.le hv (P hd₀))
      (C.point pos _ (mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ha hm hu.le hv (P hd₁))
    rw [value_eq ha,a₀,a₁,a₂,a₃] at q
    exact q

end Chord.AnalyticKernel.MeanBox
