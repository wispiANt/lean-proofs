module

public import Joined.WindowHomogeneous.GainFirst
public import Joined.WindowHomogeneous.TreeState

@[expose] public section

/-! Nodes with gain in the induction over the sizes: from a `NodeStep` to `NodeGain`, and the first
groups in the adverse case. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

variable {s : HomogeneousSequence} {ε R η δ C₀ : ℝ} {B q n : ℕ}

/-- The merge condition of a node of the tree. -/
theorem Tree.seq (T : Tree s ε R η δ C₀ B q) (hn : 2 ≤ n) (hnB : n ≤ B) :
    SeqOK s.N s.d s.r (upHalf n) (loHalf n) s.coeff s.tau (clip s R) := by
  obtain ⟨h₁,h₂,-,-⟩ := halves_lt hn
  have hnear := halves_near n
  have hab := halves_add n
  exact T.tame.seq T.valid (by linarith [T.R_large]) h₂ h₁ hnear.2
    (hnear.1.trans (Nat.le_succ _)) (by omega)

/-- **A node with gain.** The conditions of `fixed_merge` with gains and errors on the clip whose
difference has integral at least `G`, up to `o(ξ)`. -/
theorem node_of_step (T : Tree s ε R η δ C₀ B q) (hn : 2 ≤ n) (hnB : n ≤ B)
    (ha : Admissible q n) {G : ℕ → ℝ}
    (hstep : ∀ (W₁ W₂ : ℕ → ℝ) (c₁ : Coins s η δ C₀ ε q (upHalf n))
      (c₂ : Coins s η δ C₀ ε q (loHalf n)), State s ε R η δ C₀ q (upHalf n) W₁ c₁ →
      State s ε R η δ C₀ q (loHalf n) W₂ c₂ → ∃ gain err : ℕ → ℝ → ℝ,
        NodeStep (T.seq hn hnB) c₁ c₂ (fun i => cert s η δ C₀ ε q i n) (expo n) gain err ∧
        ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, G i-κ*s.xi i ≤
          ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i), (gain i z-err i z)) :
    NodeGain s ε R η δ C₀ q n fun i => halfDrift s i+G i := by
  intro W₁ W₂ c₁ c₂ S₁ S₂
  obtain ⟨gain,err,st,hG⟩ := hstep W₁ W₂ c₁ c₂ S₁ S₂
  obtain ⟨h₁,h₂,h₃,h₄⟩ := halves_lt hn
  have hnear := halves_near n
  have hab := halves_add n
  have t := T.tame
  have hs := T.valid
  have hexp : expo (upHalf n) ≤ expo (loHalf n) := by
    rcases hnear.1.eq_or_lt with h | h
    · rw [h]
    · exact (expo_anti h₁ h).le
  have S₂' : FixedState s.N s.d s.coeff (clip s R) (loHalf n) (expo (upHalf n))
      (fun i => cert s η δ C₀ ε q i (loHalf n)) c₂ :=
    S₂.fixed.mono t.win h₁ (t.size (by omega)) (by linarith [(expo_bounds h₂).1]) hexp
  -- the failure of the certificate at half the bottom, from the merge without gain
  have hfail : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, 1-poolProb (s.d i) (upHalf n+loHalf n)
      (s.coeff i) (-((upHalf n+loHalf n:ℕ)*clip s R i)/2) (cert s η δ C₀ ε q i n) ≤
        C*(s.tau i)^4 := by
    rw [hab]
    obtain ⟨c,S⟩ := plain_node T hn hnB ha W₁ W₂ c₁ c₂ S₁ S₂
    obtain ⟨C,hC,h⟩ := S.fail
    refine ⟨C,hC,h.mono fun i hi => le_trans ?_ hi⟩
    have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hx : 0 < (n:ℝ)*clip s R i := by have := t.four i; nlinarith
    have := (c i).pass_le_cert (t.win i) (by omega : 0 < n) (z := -(n*clip s R i)/2)
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith
  obtain ⟨c,k₁,k₂,k₃,k₄⟩ := fixed_merge (T.seq hn hnB) c₁ c₂
    (by linarith [(expo_bounds (n := n) (by omega)).1]) (expo_bounds (by omega)).2
    (expo_anti h₂ h₄) S₁.fixed S₂' st (clip_ok hs T.R_large).exp hfail
  rw [hab] at k₁ k₂ k₃ k₄
  refine ⟨c,k₁,k₂,fun _ => k₃,fun h => by omega,fun κ hκ => ?_⟩
  filter_upwards [k₄.eventually (Metric.ball_mem_nhds 0 (show 0 < κ/4 by linarith)),
    S₁.mean (κ/4) (by positivity),S₂.mean (κ/4) (by positivity),hG (κ/4) (by positivity)]
    with i e₁ e₂ e₃ e₄
  have ht := t.tau_pos i
  have e₅ : |((c i).mean (s.d i) n (n*clip s R i)-(c₁ i).mean (s.d i) (upHalf n)
      (upHalf n*clip s R i)-(c₂ i).mean (s.d i) (loHalf n) (loHalf n*clip s R i)-
        (scoreM (s.r i) (s.coeff i)-scoreJ (s.r i) (s.coeff i))/2-
        ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i), (gain i z-err i z))/s.tau i| < κ/4 := by
    have := e₁
    rwa [dist_zero_right,Real.norm_eq_abs] at this
  rw [abs_div,abs_of_pos ht,div_lt_iff₀ ht] at e₅
  have e₆ : s.tau i ≤ s.xi i := tau_le_xi
  have e₇ : scoreM (s.r i) (s.coeff i) = s.cubic i := rfl
  rw [e₇,pair_scoreJ] at e₅
  have e₈ : κ/4*s.tau i ≤ κ/4*s.xi i := by gcongr
  have e₉ := (abs_lt.mp e₅).1
  unfold halfDrift
  linarith

/-- The gain of an adverse first group, `c₂q^{j-4}` with `j = ⌊εq/4⌋`. -/
def advGain (ε x c₁ : ℝ) (q : ℕ) : ℝ := adverseConst x c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^4)

/-- **First groups in the adverse case.** -/
theorem first_gain_node {x c₁ : ℝ} (T : Tree s ε R η δ C₀ B q) (hε : 0 < ε)
    (hεq : 8 ≤ ε*q) (hx : 0 < x) (hx₁ : x < 1) (hc₁ : 0 < c₁) (hδx : δ < x/4)
    (hqη : ((q:ℝ)+1)*η ≤ δ/5) (hqC : 60/c₁+3 ≤ q) (ht : ∀ᶠ i in atTop, c₁*s.xi i ≤ s.tail x i)
    (hnq : n = q ∨ n = q+1) (hnB : n ≤ B) :
    NodeGain s ε R η δ C₀ q n fun i =>
      halfDrift s i+(advGain ε x c₁ q-2*firstLoss ε δ C₀ 3 q)*s.xi i := by
  have hq := T.q_large
  have hη := T.η_pos
  have hδ : 0 < δ := hη.trans_le T.η_le
  have hR := T.R_large
  have hC := T.C_large
  have t := T.tame
  have hs := T.valid
  have hn : 2 ≤ n := by omega
  have hab := halves_add n
  have hu : upHalf n < q := by unfold upHalf; omega
  have hl : loHalf n < q := by unfold loHalf; omega
  have hnR : (n:ℝ) ≤ q+1 := by exact_mod_cast (by omega : n ≤ q+1)
  have hnη : (n:ℝ)*η ≤ δ/5 := (mul_le_mul_of_nonneg_right hnR hη.le).trans hqη
  have ha : Admissible q n := Or.inr ⟨0,by unfold Level; simp; omega⟩
  refine node_of_step T hn hnB ha fun W₁ W₂ c₁' c₂' S₁ S₂ => ?_
  refine ⟨First.firstGain s C₀ ε η δ q (upHalf n+loHalf n) (First.firstCut s ε x c₁ q),
    First.firstErr C₀ ε δ q (upHalf n) (loHalf n) (clip s R) c₁' c₂',?_,fun κ hκ => ?_⟩
  · have hp := expo_bounds (n := n) (by omega)
    have key : ∀ (P₁ P₂ P : ∀ i, Finset (Fin (s.N i)) → Prop),
        P₁ = (fun i => rowsPass s η δ i (upHalf n)) →
        P₂ = (fun i => rowsPass s η δ i (loHalf n)) →
        P = (fun i => groupTest s i C₀ ε q (upHalf n+loHalf n)) →
        ∀ (d₁ : ∀ i, CoinTest (s.N i) (s.coeff i) (P₁ i))
          (d₂ : ∀ i, CoinTest (s.N i) (s.coeff i) (P₂ i)),
        FailSmall s.d s.tau (clip s R) (upHalf n) d₁ →
        FailSmall s.d s.tau (clip s R) (loHalf n) d₂ →
        NodeStep (T.seq hn hnB) d₁ d₂ P (expo n)
          (First.firstGain s C₀ ε η δ q (upHalf n+loHalf n) (First.firstCut s ε x c₁ q))
          (First.firstErr C₀ ε δ q (upHalf n) (loHalf n) (clip s R) d₁ d₂) := by
      rintro _ _ _ rfl rfl rfl d₁ d₂ g₁ g₂
      exact First.first_node hη.le (T.η_le.trans T.δ_le) (by rw [hab]; linarith) hε hδ T.δ_le
        (by linarith) (by linarith) (by omega) (by linarith) (by rw [hab]; exact hnq) hs t.good
        (by linarith [hp.1]) hp.2 (T.seq hn hnB) d₁ d₂ g₁ g₂ (First.firstCut_nonneg hc₁ t.good)
        (First.firstCut_tendsto hs x c₁)
    exact key _ _ _ (funext fun i => cert_low hu) (funext fun i => cert_low hl)
      (funext fun i => by rw [hab]; exact cert_high (by omega)) _ _ S₁.fail S₂.fail
  · have hg := First.first_gain (C₀ := C₀) (η := η) (m := n) hx hx₁ hc₁ hδ hδx hnη
      (by omega : 2 ≤ q) hqC (by linarith) hnq hs (t.size hnB)
    have he := First.first_error (p := 0) hδ T.δ_le (by linarith : 0 < C₀)
      (by linarith : 1 ≤ R) (by omega : 2 ≤ q) (by linarith : 4 ≤ ε*q)
      (by rw [hab]; exact hnq) hs t.good le_rfl (by norm_num) (T.seq hn hnB) c₁' c₂'
      S₁.fail S₂.fail hκ
    filter_upwards [hg,he,ht] with i e₁ e₂ e₃
    have e₄ := e₁ e₃
    rw [hab]
    have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hX : 1 ≤ (n:ℝ)*clip s R i := by have := t.four i; nlinarith
    set X := (n:ℝ)*clip s R i with hXd
    have c₁c := First.firstGain_continuous (s := s) (C₀ := C₀) (ε := ε) (η := η) (δ := δ) (q := q)
      (m := n) (First.firstCut s ε x c₁ q) i
    have c₂c : Continuous fun z => plainErr (c₁' i) (c₂' i) (First.FirstBad s C₀ ε δ q i n)
        (s.d i) (upHalf n) (loHalf n) (clip s R i) z := by
      simp only [First.plainErr_eq]
      exact (poolProb_continuous ..).add continuous_const
    have g₁ : Integrable (First.firstGain s C₀ ε η δ q n (First.firstCut s ε x c₁ q) i) := by
      have := GainNodes.onClip_integrable c₁c (continuous_const (y := (1:ℝ))) 1
      simp only [one_mul] at this
      exact this
    have g₂ : Integrable (First.firstErr C₀ ε δ q (upHalf n) (loHalf n) (clip s R) c₁' c₂' i) := by
      have := GainNodes.onClip_integrable c₂c (continuous_const (y := (1:ℝ)))
        (((upHalf n+loHalf n:ℕ):ℝ)*clip s R i)
      simp only [one_mul] at this
      unfold First.firstErr
      rw [hab] at this ⊢
      exact this
    have g₃ : ∀ z, 0 ≤ First.firstErr C₀ ε δ q (upHalf n) (loHalf n) (clip s R) c₁' c₂' i z := by
      intro z
      refine GainNodes.onClip_nonneg (fun z hz => ?_) z
      rw [First.plainErr_eq]
      exact add_nonneg (poolProb_nonneg (t.win i) (by omega) (abs_le.mpr hz) _)
        (GainNodes.endErr_nonneg ((T.seq hn hnB).node i) (c₁' i) (c₂' i))
    rw [intervalIntegral.integral_sub g₁.intervalIntegrable g₂.intervalIntegrable]
    have f₁ : ∫ z in (-X)..X, First.firstGain s C₀ ε η δ q n (First.firstCut s ε x c₁ q) i z =
        ∫ z, First.firstGain s C₀ ε η δ q n (First.firstCut s ε x c₁ q) i z := by
      rw [intervalIntegral.integral_of_le (by linarith),← integral_Icc_eq_integral_Ioc]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      unfold First.firstGain GainNodes.onClip
      exact indicator_of_notMem (fun h => hz ⟨by linarith [h.1],by linarith [h.2]⟩) _
    have f₂ : ∫ z in (-X)..X, First.firstErr C₀ ε δ q (upHalf n) (loHalf n) (clip s R) c₁' c₂' i z
        ≤ (2*firstLoss ε δ C₀ 3 q+κ)*s.xi i := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_le_integral g₂ (ae_of_all _ g₃)).trans ?_
      refine le_trans ?_ e₂
      have g₄ : ∀ z : ℝ, First.firstErr C₀ ε δ q (upHalf n) (loHalf n) (clip s R) c₁' c₂' i z ≤
          (1+|z|^(0:ℝ))*First.firstErr C₀ ε δ q (upHalf n) (loHalf n) (clip s R) c₁' c₂' i z :=
        fun z => by rw [Real.rpow_zero]; linarith [g₃ z]
      refine integral_mono g₂ ?_ g₄
      simp only [Real.rpow_zero]
      exact g₂.const_mul _
    rw [f₁]
    unfold advGain
    linarith

end
end WindowHomogeneous
