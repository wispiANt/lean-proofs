module

public import FixedProof.CutoffL2Transfer
public import FixedProof.ModifiedTest
public import FixedProof.Greedy.Point
public import FixedProof.ChainScoreVariance

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

private theorem clipped_change_large_score {b D j Z : ℝ} {f : Prop}
    (hb : 1 ≤ b) (hD : 0 ≤ D) (hj : |j| ≤ D / 2) :
    ¬ (Curved.accept b D (j - Z) f ↔ f) → D / 2 ≤ |Z| := by
  intro h
  by_cases hf : f
  · have dropped : ¬ Curved.accept b D (j - Z) f :=
      fun acc => h ⟨fun _ => hf, fun _ => acc⟩
    have e : D < j - Z := by by_contra! h'; exact dropped ⟨h', .inr hf⟩
    exact (show D / 2 ≤ -Z by linarith only [e, (abs_le.mp hj).2]).trans (neg_le_abs Z)
  · have forced : Curved.accept b D (j - Z) f := by
      by_contra notAcc
      exact h ⟨fun hh => (notAcc hh).elim, fun hh => (hf hh).elim⟩
    have e := forced.2.resolve_right hf
    have mul := mul_nonneg (sub_nonneg.mpr hb) hD
    exact (show D / 2 ≤ Z by nlinarith only [e, (abs_le.mp hj).1, mul, hD]).trans (le_abs_self Z)

set_option maxHeartbeats 1100000 in
/-- The actual clipped and original cutoffs are close in mean square
when a common central window is inside the two clips. This bound
uses the original coefficient norm and the two fourth moments. -/
theorem score_clip_l2_comparison {r n m t u d K L L₀ J : ℕ} {h η D M : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L) (hm : 1 < m) (hN : 1 < n - m)
    {c : Fin n → ℝ} (hc : Centred m c) (hD : 0 < D)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1)
    (hJ : 0 < J) (hJL : J ≤ L) (hJ₀ : J ≤ L₀) (band : (J : ℝ) ≤ D / 2)
    (ht : avg n m (fun σ => ((Test.scoreClip r m d K L D c F cut.shifted cross).cut σ : ℝ) ^ 4) ≤ M)
    (hu : avg n m (fun σ => (cutoff r m d K L₀ F σ : ℝ) ^ 4) ≤ M) :
    avg n m (fun σ => ((Test.scoreClip r m d K L D c F cut.shifted cross).cut σ -
      (cutoff r m d K L₀ F σ : ℝ)) ^ 2) ≤
      4 * (J : ℝ) ^ 2 * (normSq c / (D / 2) ^ 2) + 8 * M / J ^ 2 := by
  let f := Test.scoreClip r m d K L D c F cut.shifted cross
  let T := f.cut
  let U := cutoff r m d K L₀ F
  let e (σ : Equiv.Perm (Fin n)) (j : ℤ) := D / 2 ≤ |lin c (chain m d σ (rank K j))|
  have r3 := cut.hr
  have Lb (x : ℕ) : x ≤ (r - 1) * x := by
    simpa using Nat.mul_le_mul_right x (show 1 ≤ r - 1 by omega)
  have changeAt (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m)
      (_ : -(J : ℤ) ≤ T σ) (_ : T σ ≤ J) (_ : -(J : ℤ) ≤ U σ) (_ : U σ ≤ J)
      (j : ℤ) (hj : j ∈ Ioc (-(J : ℤ)) (J : ℤ)) (hchange : ¬ (j ≤ T σ ↔ j ≤ U σ)) :
      e σ j := by
    obtain ⟨jlo, jhi⟩ := mem_Ioc.mp hj
    have ht := f.le_cut frame hσ (l := j) (by have := Lb L; omega) (by omega)
    have hu := Last.le_cutoff (r := r) (K := K) (L := L₀) cut.sized cut.shifted
      cut.hdm cut.hd0 hσ (j := j) (by have := Lb L₀; omega) (by omega)
    have a : ¬ (f.acc j (chain m d σ (rank K j)) ↔ chain m d σ (rank K j) ∈ F) :=
      fun h => hchange (ht.trans (h.trans hu.symm))
    have hb : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      have r' : (3 : ℝ) ≤ r := by exact_mod_cast r3
      linarith
    have jAbs : |(j : ℝ)| ≤ J := by
      apply abs_le.mpr
      exact_mod_cast And.intro jlo.le jhi
    exact clipped_change_large_score hb hD.le (jAbs.trans band) a
  have prob (j : ℤ) (_ : j ∈ Ioc (-(J : ℤ)) (J : ℤ)) :
      avg n m (fun σ => if e σ j then 1 else 0) ≤ normSq c / (D / 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← avg_mul]
    refine (avg_mono fun σ _ => ?_).trans (chain_score_variance (d := d) hm hN hc (rank K j))
    by_cases h : e σ j
    · rw [ite_eq_left h, mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ D / 2) h 2
    · rw [ite_eq_right h, mul_zero]
      exact sq_nonneg _
  exact cutoff_l2_of_layer_change hJ T U e changeAt prob ht hu

end Last
