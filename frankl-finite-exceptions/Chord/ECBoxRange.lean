module

public import Chord.ECBoxFits
public import Chord.ECBoxC0
public import Chord.ECBoxC1
public import Chord.ECBoxC2
public import Chord.MeanBoxBand

@[expose] public section

/-! E and C for every 0 < a ≤ 16. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

/-- The expression of the bound `w` at δ with the weight at level V and cap p = V/d. -/
noncomputable def ecValue (w : Bound) (pos : Bool) (m δ V p a : ℝ) : ℝ :=
  Zec (w.γ pos) w.τ (if pos then δ else 1-δ) (w.A₀ pos m) (w.A₁ pos m) (w.const m δ) (w.rate pos m δ) V p a
    (ratio a (tilt pos m*a)) (excess a (tilt pos m*a)) (grow a (tilt pos m*a))

theorem mem_etabs (n₀ n₁ : ℕ) (w : Bound) (pos last : Bool) : etab n₀ n₁ w pos last ∈ etabs n₀ n₁ pos := by
  cases w <;> cases last <;> simp [etabs]

theorem edge_of_cover {u v n₀ n₁ : ℕ} {pos : Bool} {T : List ETest} (hv : v ≤ 8192) (eT : T = etabs n₀ n₁ pos)
    (hC : coverG etest pos 24 0 16384 u v T = true) (hn : n₀+(n₁*v+16383)/16384 ≤ 524288) {a m p : ℝ} (ha : 0 < a) (ha₁ : a ≤ 16)
    (hm : 0 < m) (hu : (u : ℝ)/16384 ≤ m) (hmv : m ≤ (v : ℝ)/16384) (hp : 0 ≤ p)
    (hcap : 1048576*(1048576*p) ≤ (n₀+n₁*m)*(1048576-(n₀+n₁*m))) (w : Bound) (last : Bool) :
    0 ≤ ecValue w pos m (edge last m) (lowerEOriginVariance m (edge last m)) p a := by
  refine coverG_sound (top := v) (by omega) ha (t := etab n₀ n₁ w pos last) ?_ 24 hC le_rfl
    ⟨by push_cast; linarith,by push_cast; linarith,hu,hmv,le_rfl⟩ (eT ▸ mem_etabs n₀ n₁ w pos last)
  intro a₀ a₁ m₀ m₁ B hA hE hc
  have hc' : CapFits n₀ n₁ m₁ m p :=
    ⟨le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hA.le_top) _)) _) hn,hcap,hp⟩
  have h := etest_sound ha hA hE (etab_fits w pos last hm hA.high (hA.le_top.trans hv) hc') hc
  have e₁ : sign (etab n₀ n₁ w pos last).kind = w.γ pos := by cases w <;> cases pos <;> cases last <;> rfl
  have e₂ : ((etab n₀ n₁ w pos last).τ : ℝ)/1048576 = w.τ := by
    cases w <;> cases pos <;> cases last <;> simp only [etab,Bound.τ] <;> norm_num
  rw [e₁,e₂] at h
  exact h

theorem edge_nonneg {a m p : ℝ} (ha : 0 < a) (ha₁ : a ≤ 16) (hm : m ∈ Ioc 0 (1/2)) (hp : 0 ≤ p)
    (hcap : p ≤ chordRangeVarianceCap m) (w : Bound) (pos last : Bool) :
    0 ≤ ecValue w pos m (edge last m) (lowerEOriginVariance m (edge last m)) p a := by
  have hm₀ := hm.1; have hm₁ := hm.2
  unfold chordRangeVarianceCap chordRangeWidth at hcap
  rcases le_or_gt m (7/64) with h | h
  · rw [ite_eq_left h,ite_eq_left (by linarith)] at hcap
    have hc : 1048576*(1048576*p) ≤ (((0 : ℕ) : ℝ)+((1740637 : ℕ) : ℝ)*m)*(1048576-(((0 : ℕ) : ℝ)+((1740637 : ℕ) : ℝ)*m)) := by
      push_cast; nlinarith
    cases pos
    · exact edge_of_cover (by norm_num) ec0N_eq ecCover0N (by norm_num) ha ha₁ hm₀ (by push_cast; linarith) (by push_cast; linarith) hp hc w last
    · exact edge_of_cover (by norm_num) ec0P_eq ecCover0P (by norm_num) ha ha₁ hm₀ (by push_cast; linarith) (by push_cast; linarith) hp hc w last
  rw [ite_eq_right h.not_ge] at hcap
  rcases le_or_gt m (27/64) with h' | h'
  · rw [ite_eq_left h'] at hcap
    have hc : 1048576*(1048576*p) ≤ (((76547 : ℕ) : ℝ)+((1048576 : ℕ) : ℝ)*m)*(1048576-(((76547 : ℕ) : ℝ)+((1048576 : ℕ) : ℝ)*m)) := by
      push_cast; nlinarith
    cases pos
    · exact edge_of_cover (by norm_num) ec1N_eq ecCover1N (by norm_num) ha ha₁ hm₀ (by push_cast; linarith) (by push_cast; linarith) hp hc w last
    · exact edge_of_cover (by norm_num) ec1P_eq ecCover1P (by norm_num) ha ha₁ hm₀ (by push_cast; linarith) (by push_cast; linarith) hp hc w last
  · rw [ite_eq_right h'.not_ge] at hcap
    have hc : 1048576*(1048576*p) ≤ (((524288 : ℕ) : ℝ)+((0 : ℕ) : ℝ)*m)*(1048576-(((524288 : ℕ) : ℝ)+((0 : ℕ) : ℝ)*m)) := by
      push_cast; linarith
    cases pos
    · exact edge_of_cover (by norm_num) ec2N_eq ecCover2N (by norm_num) ha ha₁ hm₀ (by push_cast; linarith) (by push_cast; linarith) hp hc w last
    · exact edge_of_cover (by norm_num) ec2P_eq ecCover2P (by norm_num) ha ha₁ hm₀ (by push_cast; linarith) (by push_cast; linarith) hp hc w last

theorem coef_nonneg (w : Bound) (pos : Bool) {m : ℝ} (hm : m ∈ Ioc 0 (1/2)) : 0 ≤ w.A₀ pos m ∧ 0 ≤ w.A₁ pos m := by
  have h₀ := hm.1; have h₁ := hm.2
  cases w <;> cases pos <;> constructor <;>
    simp only [Bound.A₀,Bound.A₁,lowerEOriginA₀,lowerEOriginA₁,originUpperEA₀,originUpperEA₁,originCA₀,originCA₁,
      Bool.false_eq_true,ite_true,ite_false] <;> linarith

/-- The expression is affine in δ when V follows its lower bound, and increases with V. -/
theorem ecValue_nonneg {a m δ V p : ℝ} (ha : 0 < a) (hm : m ∈ Ioc 0 (1/2)) (hp : 0 ≤ p)
    (hE : ∀ (w : Bound) (pos last : Bool), 0 ≤ ecValue w pos m (edge last m) (lowerEOriginVariance m (edge last m)) p a)
    (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hV : lowerEOriginVariance m δ ≤ V) (w : Bound) (pos : Bool) :
    0 ≤ ecValue w pos m δ V p a := by
  have h₀ := hE w pos false
  have h₁ := hE w pos true
  have hA := coef_nonneg w pos hm
  have hg : 0 ≤ grow a (tilt pos m*a) := (mul_pos (mul_pos ha (Real.exp_pos _)) (N₀_pos ha _)).le
  have hs : 0 ≤ grow a (tilt pos m*a)/(1+p*grow a (tilt pos m*a)) :=
    div_nonneg hg (by have := mul_nonneg hp hg; linarith)
  have hd : 0 < 28/25-(2-m)/3 := by linarith [hm.1]
  have hAa : 0 ≤ w.A₀ pos m+w.A₁ pos m*a := add_nonneg hA.1 (mul_nonneg hA.2 ha.le)
  have hz := mul_nonneg (mul_nonneg hAa (sub_nonneg.mpr hV)) hs
  have p₀ := mul_nonneg (sub_nonneg.mpr hδ.2) h₀
  have p₁ := mul_nonneg (sub_nonneg.mpr hδ.1) h₁
  suffices h : 0 ≤ ecValue w pos m δ (lowerEOriginVariance m δ) p a by
    unfold ecValue Zec at h ⊢; linarith
  refine nonneg_of_mul_nonneg_right (a := 28/25-(2-m)/3) ?_ hd
  refine (add_nonneg p₀ p₁).trans_eq ?_
  unfold ecValue Zec edge
  generalize grow a (tilt pos m*a)/(1+p*grow a (tilt pos m*a)) = s
  generalize ratio a (tilt pos m*a) = ra
  generalize excess a (tilt pos m*a) = k
  generalize w.A₀ pos m = X; generalize w.A₁ pos m = X'
  unfold lowerEOriginVariance
  cases w <;> cases pos <;>
    simp only [Bound.γ,Bound.τ,Bound.const,Bound.rate,lowerEBound,upperEBound,Bool.false_eq_true,ite_true,ite_false] <;> ring

end Chord.AnalyticKernel.MeanBox
