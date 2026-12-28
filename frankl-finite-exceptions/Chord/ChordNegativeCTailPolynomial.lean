module

public import Chord.UpperECOriginModel
public import Chord.MeanDeficitInterpolation

@[expose] public section

/-! Exact rational Bernstein bounds for the negative C tail in the first mean band. -/

open Set

namespace Chord.AnalyticKernel

noncomputable def negativeCTailRatioCoeff (m δ x : ℝ) : ℝ :=
  let A₀ := originCA₀ false m
  let A₁ := originCA₁ false m
  (A₀*x+A₁)*((57/100)*(1+δ)+1-δ-x)+2*x*(δ-101/100+x)-A₁*x

noncomputable def negativeCTailConstant (m δ x : ℝ) : ℝ :=
  x*(2/5+(6/25)*m)-(originCA₀ false m*x+originCA₁ false m)-upperEBound m δ

private noncomputable def quad (t a b c : ℝ) : ℝ :=
  a*(1-t)^2+2*b*t*(1-t)+c*t^2

private theorem quad_nonneg {t a b c : ℝ} (ht : t ∈ Icc 0 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ quad t a b c := by
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  unfold quad
  positivity

theorem negativeCTailPolynomial_nonneg (upperMean : Bool) {m δ x : ℝ}
    (hm : m ∈ Icc (if upperMean then 1/16 else 0) (if upperMean then 7/64 else 1/16))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hx : x ∈ Icc 0 (1/16)) :
    0 ≤ (if upperMean then 27/4 else 9)*negativeCTailRatioCoeff m δ x+
      negativeCTailConstant m δ x := by
  have hu : (16 : ℝ)*x ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  let F := fun z : ℝ => (if upperMean then 27/4 else 9)*negativeCTailRatioCoeff m z x+
    negativeCTailConstant m z x
  change 0 ≤ F δ
  have hc (high : Bool) : 0 ≤ F (if high then 28/25 else (2-m)/3) := by
    cases upperMean <;> cases high
    · have ht : 16*m ∈ Icc (0 : ℝ) 1 := by
        simp only [Bool.false_eq_true,ite_false,ite_true] at hm
        exact ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
      have h0 := quad_nonneg ht
        (show (0 : ℝ) ≤ 75363/200000 by norm_num)
        (show (0 : ℝ) ≤ 6847691/16000000 by norm_num)
        (show (0 : ℝ) ≤ 122854843/256000000 by norm_num)
      have h1 := quad_nonneg ht
        (show (0 : ℝ) ≤ 1454849/6400000 by norm_num)
        (show (0 : ℝ) ≤ 34770477/128000000 by norm_num)
        (show (0 : ℝ) ≤ 2594753267/8192000000 by norm_num)
      have h2 := quad_nonneg ht
        (show (0 : ℝ) ≤ 1820429/12800000 by norm_num)
        (show (0 : ℝ) ≤ 367769741/2048000000 by norm_num)
        (show (0 : ℝ) ≤ 891786679/4096000000 by norm_num)
      convert quad_nonneg hu h0 h1 h2 using 1 <;>
        unfold F negativeCTailRatioCoeff negativeCTailConstant upperEBound originCA₀ originCA₁ quad <;>
        simp <;> ring
    · have ht : 16*m ∈ Icc (0 : ℝ) 1 := by
        simp only [Bool.false_eq_true,ite_false,ite_true] at hm
        exact ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
      have h0 := quad_nonneg ht
        (show (0 : ℝ) ≤ 5563711/75000000 by norm_num)
        (show (0 : ℝ) ≤ 17628219/160000000 by norm_num)
        (show (0 : ℝ) ≤ 175403909/1200000000 by norm_num)
      have h1 := quad_nonneg ht
        (show (0 : ℝ) ≤ 409106213/2400000000 by norm_num)
        (show (0 : ℝ) ≤ 5249528743/25600000000 by norm_num)
        (show (0 : ℝ) ≤ 9202886821/38400000000 by norm_num)
      have h2 := quad_nonneg ht
        (show (0 : ℝ) ≤ 1589446723/4800000000 by norm_num)
        (show (0 : ℝ) ≤ 18647558017/51200000000 by norm_num)
        (show (0 : ℝ) ≤ 30511526483/76800000000 by norm_num)
      convert quad_nonneg hu h0 h1 h2 using 1 <;>
        unfold F negativeCTailRatioCoeff negativeCTailConstant upperEBound originCA₀ originCA₁ quad <;>
        simp <;> ring
    · have ht : (64*m-4)/3 ∈ Icc (0 : ℝ) 1 := by
        simp only [Bool.false_eq_true,ite_false,ite_true] at hm
        exact ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
      have h0 := quad_nonneg ht
        (show (0 : ℝ) ≤ 334601329/1024000000 by norm_num)
        (show (0 : ℝ) ≤ 1454433799/4096000000 by norm_num)
        (show (0 : ℝ) ≤ 1257414029/3276800000 by norm_num)
      have h1 := quad_nonneg ht
        (show (0 : ℝ) ≤ 6758719001/32768000000 by norm_num)
        (show (0 : ℝ) ≤ 6049537411/26214400000 by norm_num)
        (show (0 : ℝ) ≤ 134013143561/524288000000 by norm_num)
      have h2 := quad_nonneg ht
        (show (0 : ℝ) ≤ 2193230437/16384000000 by norm_num)
        (show (0 : ℝ) ≤ 10124534521/65536000000 by norm_num)
        (show (0 : ℝ) ≤ 45992204041/262144000000 by norm_num)
      convert quad_nonneg hu h0 h1 h2 using 1 <;>
        unfold F negativeCTailRatioCoeff negativeCTailConstant upperEBound originCA₀ originCA₁ quad <;>
        simp <;> ring
    · have ht : (64*m-4)/3 ∈ Icc (0 : ℝ) 1 := by
        simp only [Bool.false_eq_true,ite_false,ite_true] at hm
        exact ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
      have h0 := quad_nonneg ht
        (show (0 : ℝ) ≤ 82509227/4800000000 by norm_num)
        (show (0 : ℝ) ≤ 1366307113/38400000000 by norm_num)
        (show (0 : ℝ) ≤ 207254041/3840000000 by norm_num)
      have h1 := quad_nonneg ht
        (show (0 : ℝ) ≤ 13697437963/153600000000 by norm_num)
        (show (0 : ℝ) ≤ 131242562921/1228800000000 by norm_num)
        (show (0 : ℝ) ≤ 76452811069/614400000000 by norm_num)
      have h2 := quad_nonneg ht
        (show (0 : ℝ) ≤ 64286649449/307200000000 by norm_num)
        (show (0 : ℝ) ≤ 555568655827/2457600000000 by norm_num)
        (show (0 : ℝ) ≤ 298422058031/1228800000000 by norm_num)
      convert quad_nonneg hu h0 h1 h2 using 1 <;>
        unfold F negativeCTailRatioCoeff negativeCTailConstant upperEBound originCA₀ originCA₁ quad <;>
        simp <;> ring
  apply nonneg_of_concave_interval_endpoints (F := F) _ hδ (hc false) (hc true)
  refine ⟨convex_Icc _ _, ?_⟩
  intro p _ q _ v w _ _ hvw
  have hF (z : ℝ) : F z = (F 1-F 0)*z+F 0 := by
    simp only [F,negativeCTailRatioCoeff,negativeCTailConstant,upperEBound]
    ring
  have h : F (v • p+w • q) = v • F p+w • F q := by
    rw [hF (v • p+w • q),hF p,hF q]
    simp only [smul_eq_mul]
    linear_combination -F 0*hvw
  exact h.ge

end Chord.AnalyticKernel
