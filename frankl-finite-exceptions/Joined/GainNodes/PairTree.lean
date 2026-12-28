module

public import Joined.GainNodes.PairNode
public import Joined.WindowHomogeneous.Theorem
public import Joined.WindowHomogeneous.TreeInputs

@[expose] public section

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open WindowHomogeneous
open scoped BigOperators
namespace GainNodes
noncomputable section

variable {s : HomogeneousSequence} {ε R η δ C₀ : ℝ} {B q n : ℕ}


theorem node_of_coins (T : Tree s ε R η δ C₀ B q) (hn : 2 ≤ n) (hnB : n ≤ B)
    (ha : Admissible q n) {G W₁ W₂ : ℕ → ℝ} {c₁ : Coins s η δ C₀ ε q (upHalf n)}
    {c₂ : Coins s η δ C₀ ε q (loHalf n)} (S₁ : State s ε R η δ C₀ q (upHalf n) W₁ c₁)
    (S₂ : State s ε R η δ C₀ q (loHalf n) W₂ c₂) {gain err : ℕ → ℝ → ℝ}
    (st : NodeStep (T.seq hn hnB) c₁ c₂ (fun i => cert s η δ C₀ ε q i n) (expo n) gain err)
    (hG : ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, G i-κ*s.xi i ≤
      ∫ z in -((n:ℝ)*clip s R i)..((n:ℝ)*clip s R i), (gain i z-err i z)) :
    ∃ c, State s ε R η δ C₀ q n (fun i => W₁ i+W₂ i+(halfDrift s i+G i)) c := by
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

/-- What a sequence of coins has to satisfy to carry the state of a single row. -/
def LeafLike (s : HomogeneousSequence) (R η δ : ℝ) {P : ∀ i, Finset (Fin (s.N i)) → Prop}
    (c : ∀ i, CoinTest (s.N i) (s.coeff i) (P i)) : Prop :=
  FixedState s.N s.d s.coeff (clip s R) 1 3 P c ∧ FailSmall s.d s.tau (clip s R) 1 c ∧
    ∀ i z, (c i).pass (s.d i) 1 z = rowE (s.N i) (s.d i) (s.coeff i) z (leafRow s η δ i) ∧
      (c i).miss (s.d i) 1 z = rowE (s.N i) (s.d i) (s.coeff i) z
        fun U => |leafRow s η δ i U-thresholdTest (s.coeff i) U|

/-- Coins with the means of the leaf carry the state of every coin with these means. -/
theorem leaf_swap {W : ℕ → ℝ} {c c' : Coins s η δ C₀ ε q 1} (S : State s ε R η δ C₀ q 1 W c)
    (h : LeafLike s R η δ c') : State s ε R η δ C₀ q 1 W c' := by
  obtain ⟨k₁,k₂,k₃⟩ := h
  refine ⟨by rw [expo_one]; exact k₁,k₂,fun h => by omega,fun _ => k₃,fun κ hκ => ?_⟩
  filter_upwards [S.mean κ hκ] with i hi
  have e : (c' i).mean (s.d i) 1 (((1:ℕ):ℝ)*clip s R i) =
      (c i).mean (s.d i) 1 (((1:ℕ):ℝ)*clip s R i) := by
    unfold CoinTest.mean
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    exact (k₃ i z).1.trans ((S.leaf rfl i z).1).symm
  rw [e]; exact hi


theorem pair_nodes (ε : ℝ) : PairNodes ε 1 WindowPair.leafGain := by
  intro s R η δ C₀ B q T W₁ W₂ c₁ c₂ S₁ S₂
  have hq : 1 < q := by have := T.q_large; omega
  have hq₂ : 2 < q := by have := T.q_large; omega
  have hB := T.B_large
  have hs := T.valid
  have hη := T.η_pos
  have hR := T.R_large
  have ha : Admissible q 2 := Or.inl ⟨by norm_num,hq₂⟩
  have hexp := expo_bounds (n := 2) (by norm_num)
  have hexp' : expo 2 < 3 := by rw [← expo_one]; exact expo_anti one_pos (by norm_num)
  have main : ∀ P : ∀ i, Finset (Fin (s.N i)) → Prop, P = (fun i => rowsPass s η δ i 1) →
      ∃ (d : ∀ i, CoinTest (s.N i) (s.coeff i) (P i)) (err : ℕ → ℝ → ℝ), LeafLike s R η δ d ∧
        NodeStep (T.seq le_rfl hB) d d (fun i => cert s η δ C₀ ε q i 2) (expo 2)
          (pairGain s R η δ) err ∧
        ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, WindowPair.leafGain s η δ i-κ*s.xi i ≤
          ∫ z in -((2:ℕ)*clip s R i)..((2:ℕ)*clip s R i), (pairGain s R η δ i z-err i z) := by
    rintro _ rfl
    obtain ⟨c,hc⟩ := exists_rowLeaf T.tame hB hη T.η_le T.δ_le
    refine ⟨c,pairErr s R η δ c c,⟨leaf_state hs (by linarith) T.tame hB hη T.η_le T.δ_le
        fun i => (hc i).1,leaf_fail hs hR T.tame hB hη T.η_le T.δ_le fun i => (hc i).1,
        fun i z => ⟨(hc i).1.1 z,(hc i).1.2 z⟩⟩,?_,
      fun κ hκ => pair_total hs hR T.tame hB hη T.η_le T.δ_le (T.seq le_rfl hB) hc hc hκ⟩
    exact pair_node hs hR T.tame hB hη T.η_le T.δ_le (T.seq le_rfl hB) hc hc
      (fun i => cert_shift (T.tame.good i))
      (fun i S hS => cert_bottom (T.η_le.trans T.δ_le) hS)
      (fun i S S' hSS h₁ h₂ => by
        rw [← cert_low (C₀ := C₀) (ε := ε) hq] at h₁ h₂
        have := cert_merge hη.le (T.η_le.trans T.δ_le) T.first T.C_large (by omega) le_rfl ha
          hSS h₁ h₂
        rw [nodeBad_low hq₂] at this
        exact this.resolve_right id)
      (by linarith [hexp.1]) hexp'
  obtain ⟨d,err,hd,st,hG⟩ := main (fun i => cert s η δ C₀ ε q i 1) (funext fun i => cert_low hq)
  have := node_of_coins T le_rfl hB ha (G := WindowPair.leafGain s η δ) (leaf_swap S₁ hd)
    (leaf_swap S₂ hd) st hG
  simpa only [one_mul] using this


theorem theorem_H : Stmt_H :=
  H_of_pair_nodes fun ε _ _ => ⟨1,one_pos,pair_nodes ε⟩

end
end GainNodes
