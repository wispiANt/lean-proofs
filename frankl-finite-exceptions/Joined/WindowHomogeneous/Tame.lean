module

public import Joined.WindowHomogeneous.LeafCoin
public import Joined.WindowHomogeneous.PlainStep
public import Joined.WindowHomogeneous.RowSum

@[expose] public section

/-! Homogeneous sequences for which the numerical conditions of the tree hold at every index, and
their relation to all valid sequences. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

/-- The clip of the tree. -/
def clip (s : HomogeneousSequence) (R : ℝ) (i : ℕ) : ℝ := winR R (s.tau i)

/-- The conditions at every index, for groups of at most `B` rows. -/
structure Tame (s : HomogeneousSequence) (R : ℝ) (B : ℕ) : Prop where
  good : ∀ i, Good s i
  d_large : ∀ i, 200 ≤ s.d i
  rows : ∀ i, 5*B ≤ 3*s.r i
  win : ∀ i, ScoreWin (s.N i) (s.d i) (s.coeff i) (s.tau i) (clip s R i)
  tau_pos : ∀ i, 0 < s.tau i
  quarter : ∀ i, 4*s.tau i ≤ 1
  deep : ∀ i, 640*(clip s R i)^2 ≤ s.d i
  four : ∀ i, 4 ≤ clip s R i
  many : ∀ i, 12 ≤ s.N i

variable {s : HomogeneousSequence} {ε R : ℝ}

theorem clip_top (hs : s.Valid ε) (hR : 0 < R) : Tendsto (clip s R) atTop atTop := by
  have h₁ : Tendsto (fun τ : ℝ => Real.log (1/τ)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact ((Real.tendsto_sqrt_atTop.comp h₁).const_mul_atTop hR).comp (tau_within hs)

theorem clip_ok (hs : s.Valid ε) (hR : 96 ≤ R) : ClipOK s.tau (clip s R) := by
  have ht := tau_within hs
  have hτ : ∀ᶠ i in atTop, 0 < s.tau i := (eventually_good hs).mono fun _ h => tau_pos h
  have hτ₁ := hs.2.2.2.1.eventually (ge_mem_nhds zero_lt_one)
  constructor
  · filter_upwards [hτ,hτ₁] with i h₁ h₂
    have hL : 0 ≤ Real.log (1/s.tau i) := Real.log_nonneg (one_le_one_div h₁ h₂)
    have h₃ : (clip s R i)^2 = R^2*Real.log (1/s.tau i) := winR_sq h₁ h₂
    have h₄ : 4*Real.log (1/s.tau i) ≤ (clip s R i)^2/2304 := by
      rw [h₃,le_div_iff₀ (by norm_num)]
      have : (96:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (by norm_num) hR 2
      nlinarith
    calc Real.exp (-((clip s R i)^2/2304)) ≤ Real.exp (-(4*Real.log (1/s.tau i))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (s.tau i)^4 := by
        rw [one_div,Real.log_inv,mul_neg,neg_neg,
          show (4:ℝ)*Real.log (s.tau i) = ((4:ℕ):ℝ)*Real.log (s.tau i) by norm_num,
          Real.exp_nat_mul,Real.exp_log h₁]
  · refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
    · filter_upwards [hτ] with i hi
      have : 0 ≤ clip s R i := by unfold clip winR; positivity
      exact ha.trans_le (by positivity)
    · filter_upwards [ht.eventually (small_window (R := R) (γ := 32*a) (by linarith)
        (by positivity))] with i hi
      have := hi.1
      change clip s R i*s.tau i ≤ _ at this
      linarith

theorem eventually_deep (hs : s.Valid ε) (hR : 0 ≤ R) :
    ∀ᶠ i in atTop, 640*(clip s R i)^2 ≤ s.d i := by
  filter_upwards [eventually_scores hs,(tau_within hs).eventually
    (small_window (R := R) (γ := 1/40) hR (by norm_num)),hs.2.1.eventually_ge_atTop 1]
    with i hi h₁ hd
  haveI : NeZero (s.d i) := ⟨by omega⟩
  have h₂ := one_div_le hi.2
  have h₃ : 32*(clip s R i)^2*(s.tau i)^2 ≤ 1/40 := h₁.2
  have h₄ := hi.2.pos
  have h₅ : 0 < (s.tau i)^2 := by positivity
  refine le_of_mul_le_mul_right ?_ h₅
  nlinarith

/-- The conditions hold eventually, so they hold for a shifted sequence. -/
theorem eventually_tame (hs : s.Valid ε) (hR : 1 ≤ R) (B : ℕ) : ∀ᶠ i in atTop,
    Good s i ∧ 200 ≤ s.d i ∧ 5*B ≤ 3*s.r i ∧
      ScoreWin (s.N i) (s.d i) (s.coeff i) (s.tau i) (clip s R i) ∧ 0 < s.tau i ∧
      4*s.tau i ≤ 1 ∧ 640*(clip s R i)^2 ≤ s.d i ∧ 4 ≤ clip s R i ∧ 12 ≤ s.N i := by
  filter_upwards [eventually_scale (C := 4) hs hR,eventually_deep hs (by linarith : 0 ≤ R),
    hs.1.eventually_ge_atTop (2*B),hs.2.2.2.1.eventually (ge_mem_nhds
      (show (0:ℝ) < 1/4 by norm_num))] with i h₁ h₂ h₃ h₄
  exact ⟨h₁.1,h₁.2.2.1,by omega,h₁.2.2.2.2.2.2.2.2.2,h₁.2.2.2.1,by linarith,h₂,
    h₁.2.2.2.2.2.2.2.1,h₁.2.1⟩

/-- A subsequence of a homogeneous sequence. -/
def sub (s : HomogeneousSequence) (φ : ℕ → ℕ) : HomogeneousSequence :=
  ⟨fun i => s.r (φ i),fun i => s.d (φ i),fun i => s.test (φ i),fun i => s.coeff (φ i)⟩

theorem sub_valid (hs : s.Valid ε) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    (sub s φ).Valid ε :=
  ⟨hs.1.comp hφ,hs.2.1.comp hφ,hφ.eventually hs.2.2.1,hs.2.2.2.1.comp hφ,hs.2.2.2.2.comp hφ⟩

/-- To prove a statement for all large indices it is enough to find, on every subsequence, one
index where it holds. -/
theorem of_subsequence {p : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ k, p (φ k)) : ∀ᶠ i in atTop, p i := by
  by_contra hn
  obtain ⟨φ,hφ,hk⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨k,hk'⟩ := h φ hφ
  exact hk k hk'

/-- The merge condition for two groups of `a` and `b` rows. -/
theorem Tame.node {B a b : ℕ} (t : Tame s R B) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b+1)
    (hba : b ≤ a+1) (hB : a+b ≤ B) (i : ℕ) :
    NodeOK (s.N i) (s.d i) a b (s.coeff i) (s.tau i) (clip s R i) where
  geo := ⟨t.d_large i,ha,hb,hab,hba,by
    have h₁ := t.rows i
    have h₂ : 5*(a+b) ≤ 3*s.r i := by omega
    calc 5*((a+b)*s.d i) = 5*(a+b)*s.d i := by ring
      _ ≤ 3*s.r i*s.d i := Nat.mul_le_mul_right _ h₂
      _ = _ := by simp only [HomogeneousSequence.N]; ring⟩
  win := t.win i
  centered := (t.good i).scores.2.1
  H_pos := by linarith [t.four i]
  tau_pos := t.tau_pos i
  quarter := t.quarter i
  deep := t.deep i

theorem Tame.seq {B a b : ℕ} (t : Tame s R B) (hs : s.Valid ε) (hR : 0 < R) (ha : 0 < a)
    (hb : 0 < b) (hab : a ≤ b+1) (hba : b ≤ a+1) (hB : a+b ≤ B) :
    SeqOK s.N s.d s.r a b s.coeff s.tau (clip s R) :=
  ⟨t.node ha hb hab hba hB,fun _ => rfl,hs.1,hs.2.1,hs.2.2.2.1,clip_top hs hR⟩

end
end WindowHomogeneous
