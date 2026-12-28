module

public import Joined.GainNodes.Tools
public import Joined.WindowHomogeneous.GroupChild
public import Joined.WindowHomogeneous.Inputs
public import Joined.WindowRepairs.AdverseGain

@[expose] public section

/-! Part (b) of the nodes with gain: a first group of `q` or `q+1` rows (18.5, 18.6). The children
certify a partition into rows of `supp f₀`. The parent uses the group test (G1), (G2). The error is
(18.2), and the gain counts pools that the parent accepts without such a partition. -/

open MeasureTheory WindowMerge Set Filter Topology WindowHomogeneous Window Window.Location
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- A partition into `n` rows of `supp f₀`. -/
def LeafGroup (s : HomogeneousSequence) (δ : ℝ) (q i n : ℕ) (U : Finset (Fin (s.N i))) : Prop :=
  ∃ R : Fin n → Row (s.N i), RowPartition (s.d i) n U R ∧ ∀ a, 0 < leaf s (cut δ q) δ i (R a)

/-- The pools that the parent accepts and no successful split reaches. -/
def Unreached (s : HomogeneousSequence) (C₀ ε δ : ℝ) (q i m : ℕ) (U : Finset (Fin (s.N i))) :
    Prop := groupTest s i C₀ ε q m U ∧ ¬LeafGroup s δ q i m U

/-- The event of (18.2). -/
def FirstBad (s : HomogeneousSequence) (C₀ ε δ : ℝ) (q i m : ℕ) (U : Finset (Fin (s.N i))) :
    Prop := (δ/2 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*m) ∧
      ¬Repairable (WindowRepairs.support s i) (s.d i) m U (WindowRepairs.allowed ε q m)

variable {s : HomogeneousSequence} {i : ℕ} {C₀ ε δ : ℝ} {q a b m : ℕ}

theorem LeafGroup.union {S T : Finset (Fin (s.N i))} (hST : Disjoint S T)
    (h : LeafGroup s δ q i a S) (h' : LeafGroup s δ q i b T) :
    LeafGroup s δ q i (a+b) (S ∪ T) := by
  classical
  obtain ⟨R,hR,hl⟩ := h
  obtain ⟨R',hR',hl'⟩ := h'
  have hsub (i) : R i ⊆ S := hR.cover ▸ Finset.subset_biUnion_of_mem R (Finset.mem_univ i)
  have hsub' (i) : R' i ⊆ T := hR'.cover ▸ Finset.subset_biUnion_of_mem R' (Finset.mem_univ i)
  refine ⟨Fin.append R R',⟨fun i => ?_,fun i j hij => ?_,?_⟩,fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hR.card i
    | right i => rw [Fin.append_right]; exact hR'.card i
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left,Fin.append_left]
        exact hR.disj i j fun h => hij (h ▸ rfl)
      | right j =>
        rw [Fin.append_left,Fin.append_right]
        exact hST.mono (hsub i) (hsub' j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left,Fin.append_right]
        exact (hST.mono (hsub j) (hsub' i)).symm
      | right j =>
        rw [Fin.append_right,Fin.append_right]
        exact hR'.disj i j fun h => hij (h ▸ rfl)
  · ext z
    rw [← hR.cover,← hR'.cover]
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i,by rwa [Fin.append_left] at hi⟩
      | right i => exact Or.inr ⟨i,by rwa [Fin.append_right] at hi⟩
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · exact ⟨Fin.castAdd b i,by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd a i,by rwa [Fin.append_right]⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hl i
    | right i => rw [Fin.append_right]; exact hl' i

/-- §18.4 for the certificate of the children. -/
theorem leaf_group_pass (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hq : 2 ≤ q) (hm : m = q ∨ m = q+1)
    {U : Finset (Fin (s.N i))} (h : LeafGroup s δ q i m U) :
    groupTest s i C₀ ε q m U ∨ FirstBad s C₀ ε δ q i m U := by
  classical
  obtain ⟨R,hR,hl⟩ := h
  have hq₀ : 0 < q := by omega
  have hη := cut_pos hδ hq₀
  have hηδ := cut_le hδ hq₀
  have hqr : (0:ℝ) < q := by exact_mod_cast hq₀
  have hmq : (m:ℝ) ≤ 2*q := by exact_mod_cast (by omega : m ≤ 2*q)
  let B : Family (s.N i) := Finset.univ.filter fun X => 0 < leaf s (cut δ q) δ i X
  have hB (X) (hX : X ∈ B) : 0 < leaf s (cut δ q) δ i X := (Finset.mem_filter.mp hX).2
  rcases first_group (A := WindowRepairs.support s i) (B := B) (v := s.coeff i) (C₀ := C₀)
    (η := cut δ q) (δ := δ) (k := WindowRepairs.allowed ε q m) hR
    (fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl a⟩) hη.le (hηδ.trans hδ₁) (by
      calc (m:ℝ)*cut δ q ≤ 2*q*(δ/(10*q)) := by unfold cut; gcongr
        _ = δ/5 := by field_simp; ring
        _ ≤ _ := by linarith) (fun X hX => by
      by_contra hn
      have := hB X hX
      unfold leaf at this
      rw [ite_eq_left (show s.V i X < -cut δ q from not_le.mp hn)] at this
      exact lt_irrefl _ this) (fun X hX hX' => by
      by_contra hn
      have := hB X hX
      unfold leaf at this
      split_ifs at this with h₁ h₂
      · exact lt_irrefl _ this
      · exact hn h₂
      · exact hX' (WindowRepairs.mem_support.mpr this)) with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr ⟨⟨h₁.1,h₁.2.1.le⟩,h₁.2.2⟩

/-- Splits of the children reach only pools with a partition into rows of `supp f₀`. -/
theorem first_union (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hq : 2 ≤ q) (hm : a+b = q ∨ a+b = q+1)
    (S T : Finset (Fin (s.N i))) (hST : Disjoint S T) (hS : LeafGroup s δ q i a S)
    (hT : LeafGroup s δ q i b T) :
    (groupTest s i C₀ ε q (a+b) (S ∪ T) ∧ LeafGroup s δ q i (a+b) (S ∪ T)) ∨
      FirstBad s C₀ ε δ q i (a+b) (S ∪ T) := by
  have h := LeafGroup.union hST hS hT
  exact (leaf_group_pass hδ hδ₁ hq hm h).imp_left fun h₁ => ⟨h₁,h⟩

/-- `P_z(P)` is the mass of the reached pools and that of the unreached pools. -/
theorem poolProb_split {N d n : ℕ} {v : Fin N → ℝ} {τ H z : ℝ} (w : ScoreWin N d v τ H)
    (hn : 0 < n) (hz : |z| ≤ n*H) (E F : Finset (Fin N) → Prop) :
    poolProb d n v z (fun S => E S ∧ F S)+poolProb d n v z (fun S => E S ∧ ¬F S) ≤
      poolProb d n v z E := by
  classical
  have hl : 0 < nodeRate d n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : (0:ℝ) < d := by exact_mod_cast w.d_pos
    unfold nodeRate; positivity
  unfold poolProb
  rw [← le_sub_iff_add_le',← pool_sub,← sub_nonneg,← pool_sub]
  refine pool_nonneg hl (win_clip w hn hz) fun U => ?_
  by_cases h₁ : E U <;> by_cases h₂ : F U <;> simp [h₁,h₂]

/-- The gain of a first group: on `|z| ≤ 1` the mass of the unreached pools, cut at `A`. -/
def firstGain (s : HomogeneousSequence) (C₀ ε δ : ℝ) (q m : ℕ) (A : ℕ → ℝ) (k : ℕ) : ℝ → ℝ :=
  onClip 1 fun z => min (max 0 (poolProb (s.d k) m (s.coeff k) z (Unreached s C₀ ε δ q k m))) (A k)

/-- The error of a first group. -/
def firstErr {P₁ P₂ : ∀ k, Finset (Fin (s.N k)) → Prop} (C₀ ε δ : ℝ) (q a b : ℕ) (H : ℕ → ℝ)
    (c₁ : ∀ k, CoinTest (s.N k) (s.coeff k) (P₁ k))
    (c₂ : ∀ k, CoinTest (s.N k) (s.coeff k) (P₂ k)) (k : ℕ) : ℝ → ℝ :=
  onClip ((a+b:ℕ)*H k) fun z => plainErr (c₁ k) (c₂ k) (FirstBad s C₀ ε δ q k (a+b)) (s.d k) a b
    (H k) z

theorem plainErr_eq {N d a b : ℕ} {v : Fin N → ℝ} {P₁ P₂ Bad : Finset (Fin N) → Prop}
    (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) (H z : ℝ) :
    plainErr c₁ c₂ Bad d a b H z = poolProb d (a+b) v z Bad+endErr c₁ c₂ d a b H := by
  unfold plainErr endErr; ring

theorem node_of {N d m : ℕ} (h : 5*(m*d) ≤ 3*N) :
    WindowRepairs.Node N d m (pairsOf d m) (InRest d m) (OutRest N d m) (1/40) := by
  have n := std_node h
  have p := pairsOf_mul d m
  refine ⟨pool_order h,?_,?_⟩
  · rw [Fintype.card_fin]; omega
  · change ⌊nodeRate d m+nodeRate d m⌋₊ ≤ _
    rw [nodeRate_floor]; omega

theorem xi_ratio {p : ℕ → ℝ} (hg : ∀ k, Good s k) (h₀ : ∀ k, 0 ≤ p k)
    (h : Tendsto (fun k => p k/s.tau k) atTop (𝓝 0)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ k in atTop, p k ≤ κ*s.xi k := by
  filter_upwards [h.eventually (ge_mem_nhds hκ)] with k hk
  have ht := tau_pos (hg k)
  rw [div_le_iff₀ ht] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left tau_le_xi hκ.le)

/-- **(18.2) at a first group**, with all errors of the merge: at most `2a_qξ+o(ξ)`. -/
theorem first_error {R p : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC₀ : 0 < C₀) (hR : 1 ≤ R)
    (hq : 2 ≤ q) (hq₁ : 4 ≤ ε*q) (hm : a+b = q ∨ a+b = q+1) (hs : s.Valid ε)
    (hg : ∀ k, Good s k) (hp : 0 ≤ p) (hp' : p ≤ 3)
    (h : SeqOK s.N s.d s.r a b s.coeff s.tau fun k => winR R (s.tau k))
    {P₁ P₂ : ∀ k, Finset (Fin (s.N k)) → Prop} (c₁ : ∀ k, CoinTest (s.N k) (s.coeff k) (P₁ k))
    (c₂ : ∀ k, CoinTest (s.N k) (s.coeff k) (P₂ k))
    (f₁ : FailSmall s.d s.tau (fun k => winR R (s.tau k)) a c₁)
    (f₂ : FailSmall s.d s.tau (fun k => winR R (s.tau k)) b c₂) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ k in atTop, ∫ z, (1+|z|^p)*firstErr C₀ ε δ q a b (fun k => winR R (s.tau k)) c₁ c₂ k z ≤
      (2*WindowRepairs.firstLoss ε δ C₀ 3 q+κ)*s.xi k := by
  have hm₀ : 0 < a+b := by omega
  have e₁ := endErr_small h (R := R) (fun _ => rfl) c₁ c₂ f₁ f₂ 2 ((a+b:ℕ):ℝ)
  have e₂ := xi_ratio hg (fun k => mul_nonneg (Even.pow_nonneg (by decide) _)
    (endErr_nonneg (h.node k) (c₁ k) (c₂ k))) e₁ (show 0 < κ/16 by positivity)
  filter_upwards [e₂,(h.H_top.const_mul_atTop (show (0:ℝ) < ((a+b:ℕ):ℝ) by
      exact_mod_cast hm₀)).eventually_ge_atTop 1,
    WindowRepairs.first_group_loss.{0,0} (R := (a+b:ℕ)*R) (γ := 1/40) 3 hδ hδ₁ hC₀ (by positivity)
      (by norm_num) (by norm_num) hq hq₁ hm hs (show 0 < κ/4 by positivity)] with k k₁ k₂ k₃
  set H := winR R (s.tau k) with hH
  have k₄ := k₃ (node_of (h.node k).geo.size)
  have hw := (h.node k).win
  have hpos (z) (hz : z ∈ Icc (-(((a+b:ℕ):ℝ)*H)) ((a+b:ℕ)*H)) :
      0 ≤ poolProb (s.d k) (a+b) (s.coeff k) z (FirstBad s C₀ ε δ q k (a+b)) :=
    poolProb_nonneg hw hm₀ (abs_le.mpr hz) _
  have hc := poolProb_continuous (s.d k) (a+b) (s.coeff k) (FirstBad s C₀ ε δ q k (a+b))
  have hW := weight_continuous hp
  have i₁ : IntegrableOn (fun z => (1+|z|^p)*poolProb (s.d k) (a+b) (s.coeff k) z
      (FirstBad s C₀ ε δ q k (a+b))) (Icc (-(((a+b:ℕ):ℝ)*H)) ((a+b:ℕ)*H)) :=
    (hW.mul hc).continuousOn.integrableOn_compact isCompact_Icc
  have i₂ : IntegrableOn (fun z => (1+|z|^p)*endErr (c₁ k) (c₂ k) (s.d k) a b H)
      (Icc (-(((a+b:ℕ):ℝ)*H)) ((a+b:ℕ)*H)) :=
    (hW.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  unfold firstErr
  rw [onClip_integral]
  simp only [plainErr_eq,mul_add]
  rw [integral_add i₁ i₂]
  have j₁ : ∫ z in Icc (-(((a+b:ℕ):ℝ)*H)) ((a+b:ℕ)*H), (1+|z|^p)*
      poolProb (s.d k) (a+b) (s.coeff k) z (FirstBad s C₀ ε δ q k (a+b)) ≤
        2*((WindowRepairs.firstLoss ε δ C₀ 3 q+κ/4)*s.xi k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k₄ (by norm_num))
    unfold WindowRepairs.nodeLoss
    rw [← integral_const_mul]
    have hS : (a+b:ℕ)*R*√(Real.log (1/s.tau k)) = ((a+b:ℕ):ℝ)*H := by rw [hH]; unfold winR; ring
    rw [hS]
    refine setIntegral_mono_on i₁ (Continuous.integrableOn_Icc ?_) measurableSet_Icc fun z hz => ?_
    · exact continuous_const.mul ((by fun_prop : Continuous fun z : ℝ => 1+|z|^3).mul hc)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_le hp hp' z) (hpos z hz)
  have j₂ := onClip_const hp hp' k₂ (endErr_nonneg (h.node k) (c₁ k) (c₂ k))
  have k₅ : (((a+b:ℕ):ℝ)*H)^4*endErr (c₁ k) (c₂ k) (s.d k) a b H ≤ κ/16*s.xi k := k₁
  change _ ≤ 8*((((a+b:ℕ):ℝ)*H)^4*endErr (c₁ k) (c₂ k) (s.d k) a b H) at j₂
  linarith

theorem firstGain_nonneg {A : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) (k : ℕ) (z : ℝ) :
    0 ≤ firstGain s C₀ ε δ q m A k z :=
  onClip_nonneg (fun _ _ => le_min (le_max_left _ _) (hA k)) z

theorem firstGain_continuous (A : ℕ → ℝ) (k : ℕ) : Continuous fun z => min (max 0
    (poolProb (s.d k) m (s.coeff k) z (Unreached s C₀ ε δ q k m))) (A k) :=
  (continuous_const.max (poolProb_continuous ..)).min continuous_const

/-- The gain is part of the mass of the unreached pools. -/
theorem firstGain_le {H z : ℝ} (w : ScoreWin (s.N i) (s.d i) (s.coeff i) (s.tau i) H)
    (hm : 0 < m) (hz : |z| ≤ m*H) (A : ℕ → ℝ) : firstGain s C₀ ε δ q m A i z ≤
      poolProb (s.d i) m (s.coeff i) z (Unreached s C₀ ε δ q i m) := by
  have h₀ := poolProb_nonneg w hm hz (Unreached s C₀ ε δ q i m)
  unfold firstGain onClip
  by_cases h : z ∈ Icc (-1) 1
  · rw [indicator_of_mem h,max_eq_right h₀]; exact min_le_left _ _
  · rw [indicator_of_notMem h]; exact h₀

/-- **Part (b): the conditions of `fixed_merge` at a first group**, for every bound `A → 0` at
which the gain is cut. -/
theorem first_node {R p : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC₀ : 0 < C₀) (hR : 1 ≤ R)
    (hq : 2 ≤ q) (hq₁ : 4 ≤ ε*q) (hm : a+b = q ∨ a+b = q+1) (hs : s.Valid ε)
    (hg : ∀ k, Good s k) (hp : 0 ≤ p) (hp' : p ≤ 3)
    (h : SeqOK s.N s.d s.r a b s.coeff s.tau fun k => winR R (s.tau k))
    (c₁ : ∀ k, CoinTest (s.N k) (s.coeff k) (LeafGroup s δ q k a))
    (c₂ : ∀ k, CoinTest (s.N k) (s.coeff k) (LeafGroup s δ q k b))
    (f₁ : FailSmall s.d s.tau (fun k => winR R (s.tau k)) a c₁)
    (f₂ : FailSmall s.d s.tau (fun k => winR R (s.tau k)) b c₂) {A : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k)
    (hA' : Tendsto A atTop (𝓝 0)) :
    NodeStep h c₁ c₂ (fun k => groupTest s k C₀ ε q (a+b)) p (firstGain s C₀ ε δ q (a+b) A)
      (firstErr C₀ ε δ q a b (fun k => winR R (s.tau k)) c₁ c₂) := by
  have hm₀ : 0 < a+b := by omega
  have g₀ (k z) : 0 ≤ firstGain s C₀ ε δ q (a+b) A k z := firstGain_nonneg hA k z
  have ec (k) : Continuous fun z => plainErr (c₁ k) (c₂ k) (FirstBad s C₀ ε δ q k (a+b)) (s.d k)
      a b (winR R (s.tau k)) z := by
    simp only [plainErr_eq]
    exact (poolProb_continuous ..).add continuous_const
  have e₀ (k z) : 0 ≤ firstErr C₀ ε δ q a b (fun k => winR R (s.tau k)) c₁ c₂ k z := by
    refine onClip_nonneg (fun z hz => ?_) z
    rw [plainErr_eq]
    exact add_nonneg (poolProb_nonneg (h.node k).win hm₀ (abs_le.mpr hz) _)
      (endErr_nonneg (h.node k) (c₁ k) (c₂ k))
  have hW := weight_continuous hp
  have i₁ (k) : Integrable fun z => (1+|z|^p)*firstGain s C₀ ε δ q (a+b) A k z :=
    onClip_integrable (firstGain_continuous A k) hW 1
  have i₂ (k) : Integrable fun z =>
      (1+|z|^p)*firstErr C₀ ε δ q a b (fun k => winR R (s.tau k)) c₁ c₂ k z :=
    onClip_integrable (ec k) hW _
  have hz {k z} (hz : z ∈ Ioc (-((a+b:ℕ)*winR R (s.tau k))) ((a+b:ℕ)*winR R (s.tau k))) :
      z ∈ Icc (-(((a+b:ℕ):ℝ)*winR R (s.tau k))) ((a+b:ℕ)*winR R (s.tau k)) := ⟨hz.1.le,hz.2⟩
  refine ⟨fun k => groupTest_shift (hg k),fun k S hS => hS.1,
    fun k => onClip_measurable (firstGain_continuous A k) 1,fun k => onClip_measurable (ec k) _,
    g₀,e₀,fun k => ?_,?_,fun k z hz' => ?_,fun k z hz' => ?_⟩
  · simp only [mul_add]; exact (i₁ k).add (i₂ k)
  · have k₁ : Tendsto (fun k => 8*A k+(2*WindowRepairs.firstLoss ε δ C₀ 3 q+1)*s.xi k) atTop
        (𝓝 0) := by
      simpa using (hA'.const_mul 8).add ((xi_tendsto hs).const_mul _)
    refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun z =>
      mul_nonneg (weight_nonneg p z) (add_nonneg (g₀ k z) (e₀ k z))) ?_ k₁
    filter_upwards [first_error hδ hδ₁ hC₀ hR hq hq₁ hm hs hg hp hp' h c₁ c₂ f₁ f₂ one_pos]
      with k hk
    simp only [mul_add]
    rw [integral_add (i₁ k) (i₂ k)]
    refine add_le_add ?_ hk
    unfold firstGain
    rw [onClip_integral]
    refine le_trans (setIntegral_mono_on ((hW.mul (firstGain_continuous A k)).integrableOn_Icc)
      ((hW.mul continuous_const).integrableOn_Icc) measurableSet_Icc fun z _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (weight_nonneg p z))
      ((onClip_const hp hp' le_rfl (hA k)).trans_eq (by ring))
  · have k₁ := plain_survive (h.node k) (c₁ k) (c₂ k)
      (P := fun S => groupTest s k C₀ ε q (a+b) S ∧ LeafGroup s δ q k (a+b) S)
      (Bad := FirstBad s C₀ ε δ q k (a+b)) (fun S T hST hS hT =>
        first_union hδ hδ₁ hq hm S T hST hS hT) hz'
    have k₂ := poolProb_split (h.node k).win hm₀ (abs_le.mpr (hz hz'))
      (groupTest s k C₀ ε q (a+b)) (LeafGroup s δ q k (a+b))
    have k₃ := firstGain_le (C₀ := C₀) (ε := ε) (δ := δ) (q := q) (h.node k).win hm₀
      (abs_le.mpr (hz hz')) A
    have k₄ : firstErr C₀ ε δ q a b (fun k => winR R (s.tau k)) c₁ c₂ k z = _ :=
      onClip_of _ (hz hz')
    rw [k₄]
    change firstGain s C₀ ε δ q (a+b) A k z ≤ poolProb (s.d k) (a+b) (s.coeff k) z
      (fun S => groupTest s k C₀ ε q (a+b) S ∧ ¬LeafGroup s δ q k (a+b) S) at k₃
    linarith
  · have k₄ : firstErr C₀ ε δ q a b (fun k => winR R (s.tau k)) c₁ c₂ k z = _ :=
      onClip_of _ (hz hz')
    rw [k₄]
    exact plain_couple (h.node k) (c₁ k) (c₂ k) (fun S T hST hS hT =>
      (first_union hδ hδ₁ hq hm S T hST hS hT).imp_left And.left) hz'

/-- The height at which the gain is cut. -/
def firstCut (s : HomogeneousSequence) (ε x c₁ : ℝ) (q k : ℕ) : ℝ :=
  WindowRepairs.adverseConst x c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^3)*s.xi k

/-- **The gain of part (b)**: at least `c₂q^{j-4}ξ` with `j = ⌊εq/4⌋`. -/
theorem first_gain {x c₁ : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hδx : δ < x/4) (hq : 2 ≤ q) (hqC : 60/c₁+3 ≤ q) (hq₁ : 4 ≤ ε*q) (hm : m = q ∨ m = q+1)
    (hs : s.Valid ε) (hr : ∀ k, 5*(m*s.d k) ≤ 3*s.N k) : ∀ᶠ k in atTop, c₁*s.xi k ≤ s.tail x k →
      WindowRepairs.adverseConst x c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^4)*s.xi k ≤
        ∫ z, firstGain s C₀ ε δ q m (firstCut s ε x c₁ q) k z := by
  filter_upwards [WindowRepairs.adverse_point.{0,0} (C₀ := C₀) hx hx₁ hc₁ hδ hδx
    (show (0:ℝ) < 1/40 by norm_num) (by norm_num) hq hqC hq₁ hm hs,eventually_good hs] with k k₁ hk
  intro ht
  have hξ := xi_pos hk
  have hc : 0 < WindowRepairs.adverseConst x c₁ := by unfold WindowRepairs.adverseConst; positivity
  have hq₀ : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hA : 0 ≤ firstCut s ε x c₁ q k := by unfold firstCut; positivity
  have k₂ (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : min (max 0 (poolProb (s.d k) m (s.coeff k) z
      (Unreached s C₀ ε δ q k m))) (firstCut s ε x c₁ q k) = firstCut s ε x c₁ q k := by
    refine min_eq_right (le_max_of_le_right ?_)
    exact k₁ ht (node_of (hr k)) z (abs_le.mpr hz)
  have k₃ : ∫ z, firstGain s C₀ ε δ q m (firstCut s ε x c₁ q) k z = 2*firstCut s ε x c₁ q k := by
    have hv : volume.real (Icc (-1:ℝ) 1) = 2 := by
      rw [measureReal_def,Real.volume_Icc]; norm_num
    unfold firstGain onClip
    rw [integral_indicator measurableSet_Icc,setIntegral_congr_fun measurableSet_Icc k₂,
      setIntegral_const,hv,smul_eq_mul]
  rw [k₃]
  have k₄ : WindowRepairs.adverseConst x c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^4)*s.xi k ≤
      firstCut s ε x c₁ q k := by
    unfold firstCut; gcongr
    norm_num
  linarith

theorem firstCut_nonneg {x c₁ : ℝ} (hc₁ : 0 < c₁) (hg : ∀ k, Good s k) (k : ℕ) :
    0 ≤ firstCut s ε x c₁ q k := by
  have := xi_pos (hg k)
  unfold firstCut WindowRepairs.adverseConst; positivity

theorem firstCut_tendsto (hs : s.Valid ε) (x c₁ : ℝ) :
    Tendsto (firstCut s ε x c₁ q) atTop (𝓝 0) := by
  have h := (xi_tendsto hs).const_mul
    (WindowRepairs.adverseConst x c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^3))
  rw [mul_zero] at h
  exact h

end
end GainNodes
