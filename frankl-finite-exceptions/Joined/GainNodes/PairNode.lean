module

public import Joined.GainNodes.FirstNode
public import Joined.GainNodes.PairErr

@[expose] public section

/-! **Part (a): the `NodeStep` of a pair of single rows**, with gain `pairGain` of integral `𝖦`. -/

open MeasureTheory WindowMerge Window Window.Location Set Filter Topology WindowHomogeneous
open WindowPair (trialSum trialU leafLaw leafGain PairWindow)
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton WindowPair.finsetMeasurable
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {s : HomogeneousSequence} {ε R η δ : ℝ} {B i : ℕ}

theorem poolProb_false {N : ℕ} (d n : ℕ) (v : Fin N → ℝ) (z : ℝ) :
    poolProb d n v z (fun _ => False) = 0 := by
  unfold poolProb; simp [tiltedPoolExpect,poolExpect]

/-- A coin of a single row: pass and miss of the leaf, and the coin on each row. -/
def RowLeaf (s : HomogeneousSequence) (R η δ : ℝ)
    (c : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)) : Prop :=
  ∀ i, IsLeaf s R η δ i (c i) ∧ RowCoin (c i) (s.d i) (leafRow s η δ i)

theorem exists_rowLeaf (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1) :
    ∃ c, RowLeaf s R η δ c := by
  classical
  choose c hc using fun i => leaf_coin (t.good i) hη hηδ hδ
  refine ⟨c,fun i => ⟨⟨fun z => ?_,fun z => ?_⟩,fun U hU => ?_⟩⟩
  · have hz := t.sizes hB i
    rw [(c i).pass_row]
    exact rowE_congr (t.d_large i) hz.1 hz.2 fun U hU => (hc i U True hU).1
  · have hz := t.sizes hB i
    rw [(c i).miss_row]
    refine rowE_congr (t.d_large i) hz.1 hz.2 fun U hU => ?_
    exact (hc i U (0 ≤ ∑ x ∈ U, s.coeff i x) hU).2
  · exact (hc i U True hU).1

variable {c₁ c₂ : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)}

/-- The error at a pair, constant on the clip. -/
def pairConst (s : HomogeneousSequence) (R η δ : ℝ)
    (c₁ c₂ : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)) (i : ℕ) : ℝ :=
  open Classical in 2*endErr (c₁ i) (c₂ i) (s.d i) 1 1 (clip s R i)+
    if PairOK s R i then 4*pairDist (c₁ i) (c₂ i) (s.d i) (winR 36 (s.tau i)) else 0

def pairErr (s : HomogeneousSequence) (R η δ : ℝ)
    (c₁ c₂ : ∀ i, CoinTest (s.N i) (s.coeff i) (rowsPass s η δ i 1)) (i : ℕ) : ℝ → ℝ :=
  onClip (2*clip s R i) fun _ => pairConst s R η δ c₁ c₂ i

theorem pairDist_nonneg {N d : ℕ} {v : Fin N → ℝ} {τ H r : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
    (h : NodeOK N d 1 1 v τ H) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (hR : 0 ≤ r)
    (hH : r < H) : 0 ≤ pairDist c₁ c₂ d r :=
  add_nonneg (leaveErr_nonneg h c₁ c₂ hR hH) (by positivity)

theorem pairConst_nonneg (h : SeqOK s.N s.d s.r 1 1 s.coeff s.tau (clip s R)) (i : ℕ) :
    0 ≤ pairConst s R η δ c₁ c₂ i := by
  have h₁ := endErr_nonneg (h.node i) (c₁ i) (c₂ i)
  unfold pairConst
  split_ifs with k
  · have := pairDist_nonneg (h.node i) (c₁ i) (c₂ i) k.2.1.R0 k.2.2.2.2
    linarith
  · linarith

/-- The distance of the experiments is at most a power of `τ` and the Poisson error. -/
theorem pairDist_le (hs : s.Valid ε) (hR : 96 ≤ R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) (h₁ : RowLeaf s R η δ c₁) (h₂ : RowLeaf s R η δ c₂) :
    ∀ᶠ i in atTop, PairOK s R i → pairDist (c₁ i) (c₂ i) (s.d i) (winR 36 (s.tau i)) ≤
      16*(s.tau i)^2+12*readErr (s.d i) 1 1 := by
  filter_upwards [WindowPair.eventually_rows hs one_pos le_rfl le_rfl,eventually_scores hs]
    with i k hi hok
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  have w := hok.2.1
  have ht₀ := t.tau_pos i
  have ht₁ : s.tau i ≤ 1 := by linarith [t.quarter i]
  have e₁ := k.2.2.1
  set r := winR 36 (s.tau i) with hr
  have hr₁ : 1 ≤ r := by
    have hL : 1 ≤ Real.sqrt (Real.log (1/s.tau i)) := by
      rw [Real.one_le_sqrt,Real.le_log_iff_exp_le (one_div_pos.mpr ht₀),le_div_iff₀ ht₀]
      have h₃ := Real.exp_one_lt_d9
      have h₄ := t.quarter i
      nlinarith
    rw [hr]; unfold winR; linarith
  have hH := hok.2.2.2.2
  have e₂ : Real.exp (-(r-1)^2/144) ≤ (s.tau i)^2 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) e₁
    nlinarith [sq_nonneg (r-1)]
  have p := leaf_tails (z := r) (i := i) t hB hη hηδ hδ hr₁ hH.le
  have q₁ := (h₁ i).1.1
  have q₂ := (h₂ i).1.1
  have e₃ : Real.exp (-(s.d i:ℝ)/80) ≤ readErr (s.d i) 1 1 := by
    have : Real.exp (-(s.d i:ℝ)/80) ≤ Real.exp (-lev (s.d i) 1 1/12) := by
      rw [lev_two]; refine Real.exp_le_exp.mpr ?_
      have : (0:ℝ) ≤ s.d i := Nat.cast_nonneg _
      linarith
    unfold readErr
    linarith [Real.exp_pos (-nodeRate (s.d i) 1/12)]
  unfold pairDist leaveErr
  rw [q₁,q₁,q₂,q₂]
  linarith [p.1,p.2]

/-- The error is small against `τ` with the fourth power of the clip. -/
theorem pairConst_small (hs : s.Valid ε) (hR : 96 ≤ R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) (h : SeqOK s.N s.d s.r 1 1 s.coeff s.tau (clip s R))
    (h₁ : RowLeaf s R η δ c₁) (h₂ : RowLeaf s R η δ c₂) :
    Tendsto (fun i => (2*clip s R i)^4*pairConst s R η δ c₁ c₂ i/s.tau i) atTop (𝓝 0) := by
  have f₁ := leaf_fail hs hR t hB hη hηδ hδ fun i => (h₁ i).1
  have f₂ := leaf_fail hs hR t hB hη hηδ hδ fun i => (h₂ i).1
  have g₁ := endErr_small h (R := R) (fun _ => rfl) c₁ c₂ f₁ f₂ 2 2
  have g₂ := window_pow_small t.tau_pos h.tau R 2 2
  have g₃ := pow_err h 2 2
  have g := ((g₁.const_mul 2).add (g₂.const_mul 64)).add (g₃.const_mul 48)
  simp only [mul_zero,add_zero] at g
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ g
  · have := t.tau_pos i
    have := pairConst_nonneg (c₁ := c₁) (c₂ := c₂) h i
    positivity
  · filter_upwards [pairDist_le hs hR t hB hη hηδ hδ h₁ h₂] with i k
    have ht := t.tau_pos i
    have hE := readErr_nonneg (s.d i) 1 1
    have hC : pairConst s R η δ c₁ c₂ i ≤ 2*endErr (c₁ i) (c₂ i) (s.d i) 1 1 (clip s R i)+
        64*(s.tau i)^2+48*readErr (s.d i) 1 1 := by
      unfold pairConst
      split_ifs with q
      · linarith [k q]
      · nlinarith [sq_nonneg (s.tau i)]
    have hp : (0:ℝ) ≤ (2*clip s R i)^4 := by positivity
    calc _ ≤ (2*clip s R i)^4*(2*endErr (c₁ i) (c₂ i) (s.d i) 1 1 (clip s R i)+
          64*(s.tau i)^2+48*readErr (s.d i) 1 1)/s.tau i := by gcongr
      _ = _ := by
        change _ = 2*((2*clip s R i)^4*endErr (c₁ i) (c₂ i) (s.d i) 1 1 (clip s R i)/s.tau i)+
          64*((2*clip s R i)^4*s.tau i)+
          48*((2*clip s R i)^4*readErr (s.d i) 1 1/s.tau i)
        generalize (2*clip s R i)^4 = X
        field_simp

theorem pairErr_cost (t : Tame s R B)
    (h : SeqOK s.N s.d s.r 1 1 s.coeff s.tau (clip s R)) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3) (i : ℕ) :
    0 ≤ ∫ z, (1+|z|^p)*pairErr s R η δ c₁ c₂ i z ∧
    ∫ z, (1+|z|^p)*pairErr s R η δ c₁ c₂ i z ≤
      8*((2*clip s R i)^4*pairConst s R η δ c₁ c₂ i/s.tau i)*s.tau i := by
  have h₀ := pairConst_nonneg (c₁ := c₁) (c₂ := c₂) h i
  have ht := t.tau_pos i
  refine ⟨integral_nonneg fun z => mul_nonneg (weight_nonneg p z)
    (onClip_nonneg (fun _ _ => h₀) z),?_⟩
  unfold pairErr
  rw [onClip_integral]
  refine (onClip_const hp hp' (by linarith [t.four i]) h₀).trans (le_of_eq ?_)
  field_simp

/-- **The two conditions of the merge at a pair of single rows.** -/
theorem pair_masses (t : Tame s R B) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1)
    (h : SeqOK s.N s.d s.r 1 1 s.coeff s.tau (clip s R))
    (h₁ : RowLeaf s R η δ c₁) (h₂ : RowLeaf s R η δ c₂) {Q : Finset (Fin (s.N i)) → Prop}
    (hQ : ∀ S T, Disjoint S T → rowsPass s η δ i 1 S → rowsPass s η δ i 1 T → Q (S ∪ T)) {z : ℝ}
    (hz : z ∈ Ioc (-((1+1:ℕ)*clip s R i)) ((1+1:ℕ)*clip s R i)) :
    measuredCutoffTail (WindowHomogeneous.pairLaw (h.node i).geo (clip s R i) (c₁ i) (c₂ i))
        (WindowHomogeneous.cutS (h.node i).geo (clip s R i) (c₁ i) (c₂ i)) z+
        (pairGain s R η δ i z-pairErr s R η δ c₁ c₂ i z) ≤ poolProb (s.d i) (1+1) (s.coeff i) z Q ∧
    (WindowHomogeneous.pairLaw (h.node i).geo (clip s R i) (c₁ i) (c₂ i)).real
      {x | z ≤ WindowHomogeneous.cutS (h.node i).geo (clip s R i) (c₁ i) (c₂ i) x ∧
        ¬Q (poolU (h.node i).geo x z)} ≤ pairErr s R η δ c₁ c₂ i z := by
  have hQ' : ∀ S T, Disjoint S T → rowsPass s η δ i 1 S → rowsPass s η δ i 1 T →
      Q (S ∪ T) ∨ (fun _ => False : Finset (Fin (s.N i)) → Prop) (S ∪ T) :=
    fun S T a b c => Or.inl (hQ S T a b c)
  have k₁ := plain_couple (P := Q) (Bad := fun _ => False) (h.node i) (c₁ i) (c₂ i) hQ' hz
  have k₂ := plain_survive (P := Q) (Bad := fun _ => False) (h.node i) (c₁ i) (c₂ i) hQ' hz
  rw [plainErr_eq,poolProb_false,zero_add] at k₁ k₂
  have e₀ := endErr_nonneg (h.node i) (c₁ i) (c₂ i)
  have hz' : z ∈ Icc (-(2*clip s R i)) (2*clip s R i) := by
    have := hz.1; have := hz.2; push_cast at *; constructor <;> linarith
  have eE : pairErr s R η δ c₁ c₂ i z = pairConst s R η δ c₁ c₂ i := onClip_of _ hz'
  rw [eE]
  have low : 2*endErr (c₁ i) (c₂ i) (s.d i) 1 1 (clip s R i) ≤ pairConst s R η δ c₁ c₂ i := by
    unfold pairConst
    split_ifs with k
    · have := pairDist_nonneg (h.node i) (c₁ i) (c₂ i) k.2.1.R0 k.2.2.2.2
      linarith
    · linarith
  refine ⟨?_,by linarith⟩
  by_cases k : PairOK s R i
  · haveI := k.1
    rw [pairGain_ok k]
    by_cases hw : z ∈ Icc (-(2*winR 36 (s.tau i))) (2*winR 36 (s.tau i))
    · rw [onClip_of _ hw]
      haveI : IsProbabilityMeasure (WindowPair.trialLaw (s.d i) (s.N i-3*s.d i) (s.coeff i) 10
        (rowRate (s.d i)) (⌈2*winR 36 (s.tau i)⌉₊:ℝ)) := k.1
      have m := pair_step (h.node i) k.2.1 (c₁ i) (c₂ i) (h₁ i).2 (h₂ i).2
        (leaf_rowTest (t.good i) hη hηδ hδ) (abs_le.mpr hw) k.2.2.2.1 k.2.2.1 k.2.2.2.2 Q
      rw [pool_law (h.node i) (c₁ i) (c₂ i) Q hz] at m
      have e : pairConst s R η δ c₁ c₂ i = 2*endErr (c₁ i) (c₂ i) (s.d i) 1 1 (clip s R i)+
          4*pairDist (c₁ i) (c₂ i) (s.d i) (winR 36 (s.tau i)) := by
        unfold pairConst; rw [if_pos k]
      rw [e]
      unfold measuredCutoffTail
      unfold leafLaw
      linarith
    · unfold onClip
      rw [indicator_of_notMem hw]; linarith
  · rw [pairGain_not k]; linarith

/-- **Part (a).** The `NodeStep` of a pair of single rows for every certificate `Q` that holds for
the union of two passing rows. -/
theorem pair_node (hs : s.Valid ε) (hR : 96 ≤ R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) (h : SeqOK s.N s.d s.r 1 1 s.coeff s.tau (clip s R))
    (h₁ : RowLeaf s R η δ c₁) (h₂ : RowLeaf s R η δ c₂) {Q : ∀ i, Finset (Fin (s.N i)) → Prop}
    (hsh : ∀ i, RightShift (s.coeff i) (Q i))
    (hbot : ∀ i S, Q i S → -((1+1:ℕ):ℝ) ≤ ∑ x ∈ S, s.coeff i x)
    (hQ : ∀ i S T, Disjoint S T → rowsPass s η δ i 1 S → rowsPass s η δ i 1 T → Q i (S ∪ T))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 3) :
    NodeStep h c₁ c₂ Q p (pairGain s R η δ) (pairErr s R η δ c₁ c₂) := by
  have iE (i) : Integrable fun z => (1+|z|^p)*pairErr s R η δ c₁ c₂ i z :=
    onClip_integrable continuous_const (weight_continuous hp) _
  have iG := pairGain_integrable (s := s) (R := R) (η := η) (δ := δ) hp
  refine ⟨hsh,hbot,pairGain_measurable,fun i => onClip_measurable continuous_const _,
    pairGain_nonneg,fun i z => onClip_nonneg (fun _ _ => pairConst_nonneg h i) z,fun i => ?_,?_,
    fun i z hz => (pair_masses t hη hηδ hδ h h₁ h₂ (hQ i) hz).1,
    fun i z hz => (pair_masses t hη hηδ hδ h h₁ h₂ (hQ i) hz).2⟩
  · simp only [mul_add]; exact (iG i).add (iE i)
  · have g₁ := pairGain_cost hs hR hη hηδ hδ hp hp'
    have g₂ := ((pairConst_small hs hR t hB hη hηδ hδ h h₁ h₂).const_mul 8).mul h.tau
    simp only [mul_zero] at g₂
    have g₃ := squeeze_zero (fun i => (pairErr_cost (c₁ := c₁) (c₂ := c₂) t h hp hp'.le i).1)
      (fun i => (pairErr_cost t h hp hp'.le i).2) g₂
    have g := g₁.add g₃
    rw [add_zero] at g
    refine g.congr fun i => ?_
    simp only [mul_add]
    exact (integral_add (iG i) (iE i)).symm

/-- The gain minus the error has integral at least `𝖦-o(ξ)`. -/
theorem pair_total (hs : s.Valid ε) (hR : 96 ≤ R) (t : Tame s R B) (hB : 2 ≤ B) (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) (h : SeqOK s.N s.d s.r 1 1 s.coeff s.tau (clip s R))
    (h₁ : RowLeaf s R η δ c₁) (h₂ : RowLeaf s R η δ c₂) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in atTop, leafGain s η δ i-κ*s.xi i ≤ ∫ z in -((2:ℕ)*clip s R i)..((2:ℕ)*clip s R i),
      (pairGain s R η δ i z-pairErr s R η δ c₁ c₂ i z) := by
  have g := (pairConst_small hs hR t hB hη hηδ hδ h h₁ h₂).const_mul 8
  rw [mul_zero] at g
  filter_upwards [eventually_ok hs hR,g.eventually (gt_mem_nhds hκ)] with i hok hi
  have ht := t.tau_pos i
  have hH := t.four i
  have iG : Integrable (pairGain s R η δ i) := by
    have := (pairGain_integrable (s := s) (R := R) (η := η) (δ := δ) le_rfl i).const_mul (1/2)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Real.rpow_zero]; ring
  have iE : Integrable (pairErr s R η δ c₁ c₂ i) := by
    have := onClip_integrable (continuous_const (y := pairConst s R η δ c₁ c₂ i))
      (continuous_const (y := (1:ℝ))) (2*clip s R i)
    simp only [one_mul] at this
    exact this
  have hw : 2*winR 36 (s.tau i) ≤ 2*clip s R i := by linarith [hok.2.2.2.2]
  rw [Nat.cast_ofNat,intervalIntegral.integral_sub iG.intervalIntegrable iE.intervalIntegrable,
    intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc,
    pairGain_integral hok hw,intervalIntegral.integral_of_le (by linarith)]
  have k₀ := pairConst_nonneg (c₁ := c₁) (c₂ := c₂) h i
  have k₁ : ∫ z in Ioc (-(2*clip s R i)) (2*clip s R i), pairErr s R η δ c₁ c₂ i z ≤
      ∫ z, (1+|z|^(0:ℝ))*pairErr s R η δ c₁ c₂ i z := by
    have pos := onClip_nonneg (x := 2*clip s R i) (f := fun _ => pairConst s R η δ c₁ c₂ i)
      fun _ _ => k₀
    refine (setIntegral_le_integral iE (ae_of_all _ pos)).trans ?_
    refine integral_mono iE (onClip_integrable continuous_const (weight_continuous le_rfl) _)
      fun z => ?_
    simp only [Real.rpow_zero]
    have := pos z
    change 0 ≤ pairErr s R η δ c₁ c₂ i z at this
    linarith
  have k₂ := (pairErr_cost (c₁ := c₁) (c₂ := c₂) t h le_rfl (by norm_num) i).2
  have k₃ := mul_le_mul_of_nonneg_right hi.le ht.le
  have k₄ : κ*s.tau i ≤ κ*s.xi i := mul_le_mul_of_nonneg_left tau_le_xi hκ.le
  linarith

end
end GainNodes
