module

public import FixedProof.CutoffBandProbability
public import FixedProof.LongClipCentralTail
public import FixedProof.LongClipIncrementTail

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

noncomputable def longClipBandConstant (r q : ℕ) (C δ : ℝ) : ℝ :=
  2 * (4 * momC (5 * q + 10 : ℕ) * (4 * C) ^ (5 * q + 10)) +
    4 * Real.exp (3 * (r : ℝ) * C ^ 2 * Real.exp C) *
        ((5 * (q + 2) : ℕ).factorial : ℝ) / (δ / 4) ^ (5 * (q + 2))

theorem longClipBandConstant_pos {r q : ℕ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    0 < longClipBandConstant r q C δ := by
  unfold longClipBandConstant
  have h := momC_pos (((5 * q + 10 : ℕ) : ℝ))
  positivity

set_option maxHeartbeats 1100000 in
/-- The cutoff band and the event used for the deterministic R62 charge
both have superpolynomial complement probabilities. -/
theorem long_clip_bad_events {r n m t u d K : ℕ} {h η δ C : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (hδ : 0 < δ) (hC : 0 < C) (band : 8 * ((r : ℝ) - 1) * δ ≤ 1)
    {c : Fin n → ℝ} (cent : Centred m c) (coord : ∀ x, |c x| ≤ C)
    (norm : √(normSq c) ≤ C * √(m : ℝ)) (q : ℕ) :
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let P := √(m : ℝ)
    Frame r n t u d m K L →
    (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r) →
    2 ≤ P → 2 ≤ δ * P →
    ∀ (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
    let f := Test.scoreClip r m d K L (δ * P) c F cut.shifted cross
    let Z := fun σ => lin c (chain m d σ K)
    let e := fun σ => (f.cut σ : ℝ) / P - Z σ / P
    let E := longClipBandConstant r q C δ
    (avg n m (fun σ => ii (3 * ((r : ℝ) - 1) * δ < |e σ|)) ≤ E / P ^ q) ∧
    (avg n m (fun σ => ii (¬ (|Z σ| ≤ (L : ℝ) ∧ |(f.cut σ : ℝ) - Z σ| ≤ P))) ≤ E / P ^ q) := by
  intro L P frame fit P2 D2 cross f Z e E
  let D := δ * P
  let H := 4 * momC (5 * q + 10 : ℕ) * (4 * C) ^ (5 * q + 10)
  let J := 4 * Real.exp (3 * (r : ℝ) * C ^ 2 * Real.exp C) *
        ((5 * (q + 2) : ℕ).factorial : ℝ) / (δ / 4) ^ (5 * (q + 2))
  have H0 : 0 ≤ H := by dsimp [H]; have := momC_pos (((5 * q + 10 : ℕ) : ℝ)); positivity
  have P0 : 0 < P := cut.P0
  have nrm : normSq c ≤ C ^ 2 * m := by
    have h := (Real.sqrt_le_left (show 0 ≤ C * P by positivity)).mp norm
    rwa [mul_pow, Real.sq_sqrt cut.m0'.le] at h
  have center : avg n m (fun σ => ii ((L : ℝ) < |Z σ|)) ≤ H / P ^ q :=
    long_clip_central_tail cut.m0 cent hC norm P2 q
  have inc := long_clip_increment_tails cut hδ hC.le cent coord nrm q frame fit
  have bandProb := score_clip_band_probability cut frame D2 cross
  have prob := bandProb.trans (add_le_add center inc)
  have eq (σ : Equiv.Perm (Fin n)) : |e σ| = |(f.cut σ : ℝ) - Z σ| / P := by
    dsimp [e]
    rw [← sub_div, abs_div, abs_of_pos P0]
  have mulD : 3 * ((r : ℝ) - 1) * D ≤ P := by
    have m := mul_le_mul_of_nonneg_right band P0.le
    dsimp [D]
    nlinarith only [m, P0]
  constructor
  · have h : avg n m (fun σ => ii (3 * ((r : ℝ) - 1) * δ < |e σ|)) ≤ H / P ^ q + J / P ^ q := by
      refine (avg_congr fun σ _ => congrArg ii ?_).le.trans prob
      rw [eq, lt_div_iff₀ P0]
      congr 1
      ring
    refine h.trans ?_
    change H / P ^ q + J / P ^ q ≤ (2 * H + J) / P ^ q
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_right (show H ≤ 2 * H by linarith only [H0]) (pow_nonneg P0.le q)) le_rfl
  · have h := avg_mono (n := n) (m := m) (f := fun σ =>
        ii (¬ (|Z σ| ≤ (L : ℝ) ∧ |(f.cut σ : ℝ) - Z σ| ≤ P)))
        (g := fun σ => ii ((L : ℝ) < |Z σ|) + ii (3 * ((r : ℝ) - 1) * D < |(f.cut σ : ℝ) - Z σ|))
        (fun σ _ => by
          by_cases a : (L : ℝ) < |Z σ|
          · rw [ii_true a]
            exact (ii_le _).trans (le_add_of_nonneg_right (ii_nonneg _))
          by_cases b : P < |(f.cut σ : ℝ) - Z σ|
          · rw [ii_true (mulD.trans_lt b)]
            exact (ii_le _).trans (le_add_of_nonneg_left (ii_nonneg _))
          · rw [ii_false (not_not_intro ⟨le_of_not_gt a, le_of_not_gt b⟩)]
            exact add_nonneg (ii_nonneg _) (ii_nonneg _))
    rw [avg_add] at h
    refine h.trans ((add_le_add center prob).trans_eq ?_)
    change H / P ^ q + (H / P ^ q + J / P ^ q) = (2 * H + J) / P ^ q
    rw [add_div, mul_comm 2 H, mul_div_assoc]
    ring

end Last
