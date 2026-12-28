module

public import Joined.WindowPair.Sides
public import Joined.WindowPair.SwapLaw
public import Joined.WindowPair.TimeMoment

@[expose] public section

/-! The moments of one pair of rows, uniform in the pair. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

/-- A pair of rows with its window, the bound `n` for the times and a test of §16. -/
structure PairRows (d k N n : ℕ) [NeZero d] (v : Fin N → ℝ) (τ R : ℝ) (f : Finset (Fin N) → ℝ) :
    Prop where
  setup : RowSetup d (d+k) N v τ R
  win : PairWindow d k N v 10 τ (rowRate d) R (n:ℝ)
  step : 8*10*τ*(n:ℝ) ≤ 1/4096
  shift : ShiftUp d v f
  test : LeafTest v f

/-- The law of the pair. -/
noncomputable abbrev pairLaw (d k n : ℕ) [NeZero d] {N : ℕ} (v : Fin N → ℝ) :
    Measure (Trial d k N (rowRate d)) := trialLaw d k v 10 (rowRate d) (n:ℝ)

noncomputable def timeK : ℝ := 2^8+2^8*(24*288^4)*200
noncomputable def scoreK : ℝ := 40320*3*(4*Real.exp 36)

variable {d k N n : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R : ℝ} {f : Finset (Fin N) → ℝ}

theorem PairRows.R1 (h : PairRows d k N n v τ R f) : 0 < R := by linarith [h.setup.large]

theorem PairRows.prob (h : PairRows d k N n v τ R f) : IsProbabilityMeasure (pairLaw d k n v) :=
  h.win.prob

theorem PairRows.read (h : PairRows d k N n v τ R f) :
    CutoffRead d (d+k) v R f (pairLaw d k n v) (fun ω => ω.1.1.1.val)
      (fun ω => stateA ω.1 0) (cutA R f) :=
  pair_read h.win h.shift (fun U _ => h.test.low U) fun U _ => h.test.high U

theorem PairRows.mT (h : PairRows d k N n v τ R f) :
    Measurable (cutA (d := d) (k := k) (l := rowRate d) R f) := cutA_measurable h.R1.le

theorem PairRows.bT (h : PairRows d k N n v τ R f) (ω : Trial d k N (rowRate d)) :
    |cutA R f ω| ≤ R := cutA_le h.R1.le ω

theorem PairRows.Rn (h : PairRows d k N n v τ R f) : R ≤ n := by
  have := h.R1; have := h.win.Ru; linarith

theorem PairRows.T_exp (h : PairRows d k N n v τ R f) :
    ∫ ω, Real.exp (1/288*cutA R f ω^2) ∂pairLaw d k n v ≤ 200 := read_exp h.setup h.test h.read

theorem PairRows.Q_exp (h : PairRows d k N n v τ R f) :
    ∫ ω, Real.exp (1/288*cutB R f ω 0^2) ∂pairLaw d k n v ≤ 200 := by
  have := law_swap h.win (f := f) (K := fun p => Real.exp (1/288*p.1^2)) (by fun_prop)
    (D := Real.exp (1/288*R^2)) fun a b ha _ => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  exact this.trans_le h.T_exp

theorem PairRows.T8 (h : PairRows d k N n v τ R f) :
    ∫ ω, (1+|cutA R f ω|)^8 ∂pairLaw d k n v ≤ timeK := by
  have := h.prob
  have hi : Integrable (fun ω => Real.exp (1/288*cutA R f ω^2)) (pairLaw d k n v) :=
    integrable_of_abs_le (B := Real.exp (1/288*R^2)) ((h.mT.pow_const 2).const_mul _).exp fun ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bT ω) 2
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
    ((integrable_const (2^8)).add (hi.const_mul (2^8*(24*288^4))))
    (Eventually.of_forall fun ω => eighth_exp (cutA R f ω))).trans ?_
  have e : (∫ ω, ((2:ℝ)^8+2^8*(24*288^4)*Real.exp (1/288*cutA R f ω^2)) ∂pairLaw d k n v) =
      2^8+2^8*(24*288^4)*∫ ω, Real.exp (1/288*cutA R f ω^2) ∂pairLaw d k n v := by
    rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul]; simp
  refine (le_of_eq e).trans ?_
  unfold timeK
  have := h.T_exp
  linarith

theorem PairRows.start_eq (h : PairRows d k N n v τ R f) (g : ℝ → ℝ) :
    ∫ ω, g (setScore v (stateA ω.1 0)) ∂pairLaw d k n v =
      setMean d (d+k) fun U => g (∑ i ∈ U, v i) :=
  (h.read.start' fun _ U => g (∑ i ∈ U, v i)).trans (cntMean_one _)

theorem PairRows.V8 (h : PairRows d k N n v τ R f) :
    ∫ ω, (1+|setScore v (stateA ω.1 0)|)^8 ∂pairLaw d k n v ≤ scoreK := by
  rw [h.start_eq fun x => (1+|x|)^8]
  have hτ := h.setup.scores.pos
  have hs := h.setup.small
  have e (θ : ℝ) (hθ : |θ| = 1) : setMean d (d+k) (fun U => Real.exp (θ*∑ i ∈ U, v i)) ≤
      2*Real.exp 36 := by
    have h₁ := rowMean_exp h.setup.scores (s := 0) (θ := θ) (by simp) (by simp)
      (by rw [hθ]; linarith) (by simp)
    have h₂ : θ^2 = 1 := by rw [← sq_abs,hθ,one_pow]
    simp only [add_zero,h₂,mul_one] at h₁
    have := h.setup.scores.nonempty
    rwa [setMean_zero] at h₁
  have h₁ := e 1 (by simp)
  have h₂ := e (-1) (by simp)
  refine (setMean_mono fun U => eighth_two (∑ i ∈ U, v i)).trans ?_
  rw [setMean_mul,setMean_add]
  simp only [one_mul] at h₁
  simp only [neg_mul,one_mul] at h₂
  unfold scoreK
  linarith

theorem fourth_le_eighth (x : ℝ) : x^4 ≤ (1+|x|)^8 := by
  have h₀ := abs_nonneg x
  rw [← Even.pow_abs (by decide : Even 4)]
  calc |x|^4 ≤ (1+|x|)^4 := pow_le_pow_left₀ h₀ (by linarith) 4
    _ ≤ (1+|x|)^8 := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem four_three (a b c : ℝ) : (a+b+c)^4 ≤ 27*(a^4+b^4+c^4) := by
  have h₁ (x y : ℝ) : 2*(x*y) ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
  have h₂ : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by nlinarith [h₁ a b,h₁ b c,h₁ a c]
  have h₃ : (a^2+b^2+c^2)^2 ≤ 3*(a^4+b^4+c^4) := by
    nlinarith [sq_nonneg (a^2-b^2),sq_nonneg (b^2-c^2),sq_nonneg (a^2-c^2)]
  have h₄ := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  calc (a+b+c)^4 = ((a+b+c)^2)^2 := by ring
    _ ≤ 9*(a^2+b^2+c^2)^2 := by linarith
    _ ≤ _ := by linarith

/-- `E err⁴` for the row `A` at `T`. -/
noncomputable def errK : ℝ := readConst 200 (1/288)

theorem errK_nonneg : 0 ≤ errK := readConst_nonneg (by norm_num)

theorem PairRows.errA (h : PairRows d k N n v τ R f) :
    ∫ ω, (setScore v (stateA ω.1 (cutA R f ω))-setScore v (stateA ω.1 0)+cutA R f ω)^4
      ∂pairLaw d k n v ≤ errK*τ^2 :=
  scoreA_fourth h.setup h.win h.mT (fun ω => (h.bT ω).trans h.Rn) (by norm_num) (by norm_num) h.T_exp

/-- One constant for all fourth moments. -/
noncomputable def momK : ℝ := 27*(timeK+scoreK+errK)

theorem momK_large : 0 ≤ timeK ∧ 0 ≤ scoreK ∧ timeK ≤ momK ∧ scoreK ≤ momK ∧ 1 ≤ momK := by
  have h₁ : 1 ≤ timeK := by unfold timeK; norm_num
  have h₂ : 0 ≤ scoreK := by unfold scoreK; positivity
  have h₃ := errK_nonneg
  unfold momK
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

variable (h : PairRows d k N n v τ R f)
include h

theorem PairRows.int {X : Trial d k N (rowRate d) → ℝ} (mX : Measurable X) {B : ℝ}
    (hB : ∀ ω, |X ω| ≤ B) (j : ℕ) : Integrable (fun ω => X ω^j) (pairLaw d k n v) := by
  have := h.prob
  exact integrable_of_abs_le (B := B^j) (mX.pow_const j) fun ω => by
    change |X ω^j| ≤ _; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) j

theorem PairRows.mA {s : Trial d k N (rowRate d) → ℝ} (hs : Measurable s) :
    Measurable fun ω => setScore v (stateA ω.1 (s ω)) :=
  (setScore_measurable v).comp (stateA_measurable measurable_fst hs)

theorem PairRows.bA (U : Finset (Fin N)) : |setScore v U| ≤ N*τ :=
  setScore_le h.win.hv h.win.τ0.le U

theorem PairRows.T4 : ∫ ω, cutA R f ω^4 ∂pairLaw d k n v ≤ timeK := by
  have := h.prob
  exact (integral_mono (h.int h.mT h.bT 4) (h.int (X := fun ω => 1+|cutA R f ω|) (B := 1+R) (measurable_const.add
    (continuous_abs.measurable.comp h.mT)) (fun ω => by rw [abs_of_nonneg (by positivity)]; linarith [h.bT ω]) 8)
    fun ω => fourth_le_eighth _).trans h.T8

theorem PairRows.V4 : ∫ ω, setScore v (stateA ω.1 0)^4 ∂pairLaw d k n v ≤ scoreK := by
  have := h.prob
  have m := h.mA (measurable_const (a := (0:ℝ)))
  exact (integral_mono (h.int m (fun ω => h.bA _) 4) (h.int (X := fun ω => 1+|setScore v (stateA ω.1 0)|) (B := 1+N*τ)
    (measurable_const.add (continuous_abs.measurable.comp m)) (fun ω => by rw [abs_of_nonneg (by positivity)]; linarith [h.bA (stateA ω.1 0)]) 8)
    fun ω => fourth_le_eighth _).trans h.V8

theorem PairRows.sum_four {X Y W : Trial d k N (rowRate d) → ℝ} (mX : Measurable X)
    (mY : Measurable Y) (mW : Measurable W) {B : ℝ} (bX : ∀ ω, |X ω| ≤ B) (bY : ∀ ω, |Y ω| ≤ B)
    (bW : ∀ ω, |W ω| ≤ B) : ∫ ω, (X ω+Y ω+W ω)^4 ∂pairLaw d k n v ≤
      27*((∫ ω, X ω^4 ∂pairLaw d k n v)+(∫ ω, Y ω^4 ∂pairLaw d k n v)+
        ∫ ω, W ω^4 ∂pairLaw d k n v) := by
  have iX := h.int mX bX 4; have iY := h.int mY bY 4; have iW := h.int mW bW 4
  have iXY : Integrable (fun ω => X ω^4+Y ω^4) (pairLaw d k n v) := iX.add iY
  rw [← integral_add iX iY,← integral_add iXY iW,← integral_const_mul]
  refine integral_mono (h.int (B := 3*B) ((mX.add mY).add mW) (fun ω => ?_) 4)
    ((iXY.add iW).const_mul 27) fun ω => four_three _ _ _
  exact (abs_add_three _ _ _).trans (by linarith [bX ω,bY ω,bW ω])

/-- `EV_A(T)⁴ = O(1)`. -/
theorem PairRows.VT4 : ∫ ω, setScore v (stateA ω.1 (cutA R f ω))^4 ∂pairLaw d k n v ≤ momK := by
  have mV := h.mA h.mT
  have m₀ := h.mA (measurable_const (a := (0:ℝ)))
  have hN : 0 ≤ N*τ := by have := h.win.τ0; positivity
  have hR := h.R1
  have hτ : τ^2 ≤ 1 := by
    have := h.win.τ0; have := h.setup.small; nlinarith
  have h₁ := h.sum_four (X := fun ω => setScore v (stateA ω.1 0)) (Y := fun ω => -cutA R f ω)
    (W := fun ω => setScore v (stateA ω.1 (cutA R f ω))-setScore v (stateA ω.1 0)+cutA R f ω)
    m₀ h.mT.neg ((mV.sub m₀).add h.mT) (B := 2*(N*τ)+R) (fun ω => by linarith [h.bA (stateA ω.1 0)])
    (fun ω => by rw [abs_neg]; linarith [h.bT ω]) fun ω =>
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by
        linarith [h.bA (stateA ω.1 0),h.bA (stateA ω.1 (cutA R f ω))])) (h.bT ω))
  have e (ω : Trial d k N (rowRate d)) : setScore v (stateA ω.1 0)+-cutA R f ω+
      (setScore v (stateA ω.1 (cutA R f ω))-setScore v (stateA ω.1 0)+cutA R f ω) =
        setScore v (stateA ω.1 (cutA R f ω)) := by ring
  have e' (ω : Trial d k N (rowRate d)) : (-cutA R f ω)^4 = cutA R f ω^4 := by ring
  simp only [e,e'] at h₁
  have h₂ := h.errA
  have h₃ : errK*τ^2 ≤ errK := mul_le_of_le_one_right errK_nonneg hτ
  have := h.T4; have := h.V4
  unfold momK
  linarith

theorem PairRows.Z4 : ∫ ω, trialZ R f v ω^4 ∂pairLaw d k n v ≤ momK := by
  have m₀ := h.mA (measurable_const (a := (0:ℝ)))
  have hN : 0 ≤ N*τ := by have := h.win.τ0; positivity
  have hR := h.R1
  have h₁ := h.sum_four (X := fun ω => setScore v (stateA ω.1 0)) (Y := fun ω => -cutA R f ω)
    (W := fun _ => 0) m₀ h.mT.neg measurable_const (B := N*τ+R)
    (fun ω => by linarith [h.bA (stateA ω.1 0)]) (fun ω => by rw [abs_neg]; linarith [h.bT ω])
    fun ω => by rw [abs_zero]; positivity
  have e (ω : Trial d k N (rowRate d)) : (setScore v (stateA ω.1 0)+-cutA R f ω+0)^4 =
      trialZ R f v ω^4 := by unfold trialZ; ring
  have e' (ω : Trial d k N (rowRate d)) : (-cutA R f ω)^4 = cutA R f ω^4 := by ring
  simp only [e,e',ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero] at h₁
  have := h.T4; have := h.V4; have := errK_nonneg
  unfold momK
  linarith

theorem PairRows.ZB4 : ∫ ω, trialZB R f v ω 0^4 ∂pairLaw d k n v ≤ momK := by
  have := law_swap h.win (f := f) (K := fun p => (p.1-p.2)^4) (by fun_prop)
    (D := (R+N*τ)^4) fun a b ha hb => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ha hb)) 4
  exact this.trans_le h.Z4
end WindowPair
