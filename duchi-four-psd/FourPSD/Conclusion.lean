module

public import FourPSD.Signed
public import FourPSD.Pair
public import FourPSD.Scalar
public import FourPSD.Words
public import FourPSD.Refute
public import FourPSD.Mat

@[expose] public section

namespace Four.Cert
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (P : Path E)

theorem basic (k : ℕ) : Good (fun i j => ev (env P) (e k i j)) := by
  simp only [ev_e]
  exact (raw_good P k).add (raw_good P.rev k)

private theorem nn_UAAAB : 0 ≤ ev (env P) t_UAAAB :=
  pair_nn (env P) okUAAAB (b := bUAAAB) (goodUAAAB P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UAABA : 0 ≤ ev (env P) t_UAABA :=
  pair_nn (env P) okUAABA (b := bUAABA) (goodUAABA P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UAABB : 0 ≤ ev (env P) t_UAABB :=
  pair_nn (env P) okUAABB (b := bUAABB) (goodUAABB P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UABBA : 0 ≤ ev (env P) t_UABBA :=
  pair_nn (env P) okUABBA (b := bUABBA) (goodUABBA P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UABAB : 0 ≤ ev (env P) t_UABAB :=
  pair_nn (env P) okUABAB (b := bUABAB) (goodUABAB P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UAABC : 0 ≤ ev (env P) t_UAABC :=
  pair_nn (env P) okUAABC (b := bUAABC) (goodUAABC P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UAABD : 0 ≤ ev (env P) t_UAABD :=
  pair_nn (env P) okUAABD (b := bUAABD) (goodUAABD P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UABBC : 0 ≤ ev (env P) t_UABBC :=
  pair_nn (env P) okUABBC (b := bUABBC) (goodUABBC P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UABBD : 0 ≤ ev (env P) t_UABBD :=
  pair_nn (env P) okUABBD (b := bUABBD) (goodUABBD P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UBABC : 0 ≤ ev (env P) t_UBABC :=
  pair_nn (env P) okUBABC (b := bUBABC) (goodUBABC P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_UABCA : 0 ≤ ev (env P) t_UABCA :=
  pair_nn (env P) okUABCA (b := bUABCA) (goodUABCA P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nn_NAAAA : 0 ≤ ev (env P) t_NAAAA :=
  pair_nn (env P) okNAAAA (b := bNAAAA) (goodNAAAA P)
    [0, 1, 2] rfl

private theorem nn_NBBBB : 0 ≤ ev (env P) t_NBBBB :=
  pair_nn (env P) okNBBBB (b := bNBBBB) (goodNBBBB P)
    [0, 1, 2] rfl

private theorem nn_NAAAB : 0 ≤ ev (env P) t_NAAAB :=
  pair_nn (env P) okNAAAB (b := (diff bNAAAB (.inl 0))) (diff_good (env P) (b := bNAAAB) (goodNAAAB P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NAABA : 0 ≤ ev (env P) t_NAABA :=
  pair_nn (env P) okNAABA (b := (diff bNAABA (.inl 0))) (diff_good (env P) (b := bNAABA) (goodNAABA P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NAABB : 0 ≤ ev (env P) t_NAABB :=
  pair_nn (env P) okNAABB (b := (diff bNAABB (.inl 0))) (diff_good (env P) (b := bNAABB) (goodNAABB P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NABBA : 0 ≤ ev (env P) t_NABBA :=
  pair_nn (env P) okNABBA (b := bNABBA) (goodNABBA P)
    [0, 1, 2] rfl

private theorem nn_NABAB : 0 ≤ ev (env P) t_NABAB :=
  pair_nn (env P) okNABAB (b := (diff bNABAB (.inl 0))) (diff_good (env P) (b := bNABAB) (goodNABAB P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NAABC : 0 ≤ ev (env P) t_NAABC :=
  pair_nn (env P) okNAABC (b := (diff bNAABC (.inl 0))) (diff_good (env P) (b := bNAABC) (goodNAABC P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NAABD : 0 ≤ ev (env P) t_NAABD :=
  pair_nn (env P) okNAABD (b := (diff bNAABD (.inl 0))) (diff_good (env P) (b := bNAABD) (goodNAABD P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NABBC : 0 ≤ ev (env P) t_NABBC :=
  pair_nn (env P) okNABBC (b := (diff bNABBC (.inl 0))) (diff_good (env P) (b := bNABBC) (goodNABBC P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NABBD : 0 ≤ ev (env P) t_NABBD :=
  pair_nn (env P) okNABBD (b := (diff bNABBD (.inl 0))) (diff_good (env P) (b := bNABBD) (goodNABBD P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NBABC : 0 ≤ ev (env P) t_NBABC :=
  pair_nn (env P) okNBABC (b := (diff bNBABC (.inl 0))) (diff_good (env P) (b := bNBABC) (goodNBABC P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_NABCA : 0 ≤ ev (env P) t_NABCA :=
  pair_nn (env P) okNABCA (b := (diff bNABCA (.inl 0))) (diff_good (env P) (b := bNABCA) (goodNABCA P) (.inl 0))
    [.inl 1, .inl 2, .inr 0, .inr 1, .inr 2] rfl

private theorem nn_LA : 0 ≤ ev (env P) t_LA :=
  pair_nn (env P) okLA (b := (diff bLA (0))) (diff_good (env P) (b := bLA) (goodLA P) (0))
    [1, 2, 3, 4, 5] rfl

private theorem nn_M1A : 0 ≤ ev (env P) t_M1A :=
  pair_nn (env P) okM1A (b := (diff bM1A (.inl 0))) (diff_good (env P) (b := bM1A) (goodM1A P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3] rfl

private theorem nn_M2A : 0 ≤ ev (env P) t_M2A :=
  pair_nn (env P) okM2A (b := (diff bM2A (.inl 0))) (diff_good (env P) (b := bM2A) (goodM2A P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3] rfl

private theorem nn_LB : 0 ≤ ev (env P) t_LB :=
  pair_nn (env P) okLB (b := (diff bLB (0))) (diff_good (env P) (b := bLB) (goodLB P) (0))
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] rfl

private theorem nn_M1B : 0 ≤ ev (env P) t_M1B :=
  pair_nn (env P) okM1B (b := (diff bM1B (.inl 0))) (diff_good (env P) (b := bM1B) (goodM1B P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7] rfl

private theorem nn_M2B : 0 ≤ ev (env P) t_M2B :=
  pair_nn (env P) okM2B (b := (diff bM2B (.inl 0))) (diff_good (env P) (b := bM2B) (goodM2B P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7] rfl

private theorem nn_R : 0 ≤ ev (env P) t_R :=
  pair_nn (env P) okR (b := (diff bR (.inl 0))) (diff_good (env P) (b := bR) (goodR P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7] rfl

private theorem nn_RAAAB : 0 ≤ ev (env P) t_RAAAB :=
  pair_nn (env P) okRAAAB (b := (diff bRAAAB (.inl 0))) (diff_good (env P) (b := bRAAAB) (goodRAAAB P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7] rfl

private theorem nn_RAABA : 0 ≤ ev (env P) t_RAABA :=
  pair_nn (env P) okRAABA (b := (diff bRAABA (.inl 0))) (diff_good (env P) (b := bRAABA) (goodRAABA P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7] rfl

private theorem nn_RAABC : 0 ≤ ev (env P) t_RAABC :=
  pair_nn (env P) okRAABC (b := (diff bRAABC (.inl 0))) (diff_good (env P) (b := bRAABC) (goodRAABC P) (.inl 0))
    [.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7] rfl

private theorem nn_F : 0 ≤ ev (env P) t_F :=
  pair_nn (env P) okSmall (b := bF) (goodF P)
    [0, 1, 2, 3, 4, 5, 6, 7] rfl

private theorem nr_AAAA : 0 ≤ ev (env P) r_AAAA :=
  pair_nn (env P) okresAAAA (b := diff (e 1) 0)
    (diff_good (env P) (b := e 1) (basic P 1) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_BBBB : 0 ≤ ev (env P) r_BBBB :=
  pair_nn (env P) okresBBBB (b := diff (e 2) 0)
    (diff_good (env P) (b := e 2) (basic P 2) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_AAAB : 0 ≤ ev (env P) r_AAAB :=
  pair_nn (env P) okresAAAB (b := diff (e 3) 0)
    (diff_good (env P) (b := e 3) (basic P 3) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_AABA : 0 ≤ ev (env P) r_AABA :=
  pair_nn (env P) okresAABA (b := diff (e 4) 0)
    (diff_good (env P) (b := e 4) (basic P 4) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_AABB : 0 ≤ ev (env P) r_AABB :=
  pair_nn (env P) okresAABB (b := diff (e 5) 0)
    (diff_good (env P) (b := e 5) (basic P 5) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_ABBA : 0 ≤ ev (env P) r_ABBA :=
  pair_nn (env P) okresABBA (b := diff (e 6) 0)
    (diff_good (env P) (b := e 6) (basic P 6) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_ABAB : 0 ≤ ev (env P) r_ABAB :=
  pair_nn (env P) okresABAB (b := diff (e 7) 0)
    (diff_good (env P) (b := e 7) (basic P 7) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_AABC : 0 ≤ ev (env P) r_AABC :=
  pair_nn (env P) okresAABC (b := diff (e 8) 0)
    (diff_good (env P) (b := e 8) (basic P 8) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_AABD : 0 ≤ ev (env P) r_AABD :=
  pair_nn (env P) okresAABD (b := diff (e 9) 0)
    (diff_good (env P) (b := e 9) (basic P 9) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_ABBC : 0 ≤ ev (env P) r_ABBC :=
  pair_nn (env P) okresABBC (b := diff (e 10) 0)
    (diff_good (env P) (b := e 10) (basic P 10) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_ABBD : 0 ≤ ev (env P) r_ABBD :=
  pair_nn (env P) okresABBD (b := diff (e 11) 0)
    (diff_good (env P) (b := e 11) (basic P 11) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_BABC : 0 ≤ ev (env P) r_BABC :=
  pair_nn (env P) okresBABC (b := diff (e 12) 0)
    (diff_good (env P) (b := e 12) (basic P 12) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_ABCA : 0 ≤ ev (env P) r_ABCA :=
  pair_nn (env P) okresABCA (b := diff (e 13) 0)
    (diff_good (env P) (b := e 13) (basic P 13) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_G : 0 ≤ ev (env P) r_G :=
  pair_nn (env P) okresG (b := diff (e 0) 4)
    (diff_good (env P) (b := e 0) (basic P 0) 4) [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 43, 42, 41, 40, 44, 46, 45, 47, 49, 48, 37, 36, 38, 39, 2, 34, 35, 3, 1, 33, 0, 32] rfl

private theorem nr_Z : 0 ≤ ev (env P) r_Z :=
  pair_nn (env P) okresZ (b := diff (e 14) 0)
    (diff_good (env P) (b := e 14) (basic P 14) 0) [1, 2, 3, 32, 33, 34, 35] rfl

private theorem nr_TA : 0 ≤ ev (env P) r_TA :=
  pair_nn (env P) okresTA (b := diff (e 15) 0)
    (diff_good (env P) (b := e 15) (basic P 15) 0) [35, 1, 2] rfl

private theorem nr_TB : 0 ≤ ev (env P) r_TB :=
  pair_nn (env P) okresTB (b := diff (e 16) 1)
    (diff_good (env P) (b := e 16) (basic P 16) 1) [34, 2, 35, 0, 3, 33, 32] rfl

private theorem joinNN {a b : Expr} (ha : 0 ≤ ev (env P) a) (hb : 0 ≤ ev (env P) b) :
    0 ≤ ev (env P) (a + b) := add_nonneg ha hb

private theorem pos_nn : 0 ≤ ev (env P) positive :=
  (joinNN P (joinNN P (joinNN P (joinNN P (joinNN P (nn_UAAAB P)
     (nn_UAABA P)
    ) (joinNN P (nn_UAABB P)
     (nn_UABBA P)
    )) (joinNN P (joinNN P (nn_UABAB P)
     (nn_UAABC P)
    ) (joinNN P (nn_UAABD P)
     (nn_UABBC P)
    ))) (joinNN P (joinNN P (joinNN P (nn_UABBD P)
     (nn_UBABC P)
    ) (joinNN P (nn_UABCA P)
     (nn_NAAAA P)
    )) (joinNN P (joinNN P (nn_NBBBB P)
     (nn_NAAAB P)
    ) (joinNN P (nn_NAABA P)
     (joinNN P (nn_NAABB P)
     (nn_NABBA P)
    ))))) (joinNN P (joinNN P (joinNN P (joinNN P (nn_NABAB P)
     (nn_NAABC P)
    ) (joinNN P (nn_NAABD P)
     (nn_NABBC P)
    )) (joinNN P (joinNN P (nn_NABBD P)
     (nn_NBABC P)
    ) (joinNN P (nn_NABCA P)
     (joinNN P (nn_LA P)
     (nn_M1A P)
    )))) (joinNN P (joinNN P (joinNN P (nn_M2A P)
     (nn_LB P)
    ) (joinNN P (nn_M1B P)
     (nn_M2B P)
    )) (joinNN P (joinNN P (nn_R P)
     (nn_RAAAB P)
    ) (joinNN P (nn_RAABA P)
     (joinNN P (nn_RAABC P)
     (nn_F P)
    ))))))
private theorem res_nn : 0 ≤ ev (env P) residual :=
  (joinNN P (joinNN P (joinNN P (joinNN P (nr_AAAA P)
     (nr_BBBB P)
    ) (joinNN P (nr_AAAB P)
     (nr_AABA P)
    )) (joinNN P (joinNN P (nr_AABB P)
     (nr_ABBA P)
    ) (joinNN P (nr_ABAB P)
     (nr_AABC P)
    ))) (joinNN P (joinNN P (joinNN P (nr_AABD P)
     (nr_ABBC P)
    ) (joinNN P (nr_ABBD P)
     (nr_BABC P)
    )) (joinNN P (joinNN P (nr_ABCA P)
     (nr_Z P)
    ) (joinNN P (nr_TA P)
     (nr_TB P)
    ))))

/-- A strict violation makes the identically zero certificate strictly positive. -/
theorem impossible : Path E → False := by
  intro Q
  have h := cancel (env Q) total identity
  simp only [total, ev_add, ev_mul, signed_zero] at h
  norm_num only [Int.cast_ofNat] at h
  linarith only [h, pos_nn Q, res_nn Q, nr_G Q, strictF Q]

theorem refutation : Refute := refute_of_path (fun P => impossible P)

end Four.Cert
namespace Four
variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [fd : FiniteDimensional 𝕜 E] (A : Label → E →L[𝕜] E)
include fd

theorem comparison (h : ∀ i, (A i).IsPositive) : Comparison A :=
  comparison_of_gap A h (gap Cert.refutation A h)

theorem stability (h : ∀ i, (A i).IsPositive) : Stability A :=
  stability_of_gap A h (gap Cert.refutation A h)

end Four

namespace Four.Matrices
open scoped ComplexOrder
variable {𝕜 : Type} [RCLike 𝕜] {d : ℕ} (A : Label → Matrix (Fin d) (Fin d) 𝕜)

/-- Matrix comparison and equality, including dimension zero. -/
theorem comparison (h : ∀ i, (A i).PosSemidef) : Comparison A :=
  comparison_of_refute A Cert.refutation h

/-- Stability for normalized matrix families. -/
theorem stability (h : ∀ i, (A i).PosSemidef) : Stability A :=
  stability_of_refute A Cert.refutation h

end Four.Matrices
