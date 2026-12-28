module

public import Joined.ClipEnergy
public import Joined.TestEndEnergy
public import Joined.Window.Statements

@[expose] public section

/-! Centering and clipping control the Gaussian norm and the maximum
coordinate of the eventual diffuse score. -/

open Finset
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace Diffuse

def centerVector {M : ℕ} (v : Vec M) : Vec M :=
  WithLp.toLp 2 (fun i => v i-(∑ j, v j)/(M:ℝ))

theorem centerVector_antitone {M : ℕ} (v : Vec M) (hv : Antitone v) :
    Antitone (centerVector v) :=
  fun _ _ hij => sub_le_sub_right (hv hij) _

theorem centerVector_sum_zero {M : ℕ} (hM : 0 < M) (v : Vec M) :
    ∑ j, centerVector v j = 0 := by
  change (∑ j : Fin M, (v j-(∑ k : Fin M,v k)/(M:ℝ))) = 0
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀]
  · ring
  exact_mod_cast hM.ne'

theorem centerVector_distance {M : ℕ} (hM : 0 < M) (v c : Vec M) (hv : ∑ j, v j = 0) :
    ‖centerVector c-v‖^2 ≤ ‖c-v‖^2 := by
  have h : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let m := (∑ j, c j)/(M:ℝ)
  have hm : (M:ℝ)*m = ∑ j,c j := mul_div_cancel₀ _ h
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (c i-m-v i)^2) ≤ ∑ i, (c i-v i)^2
  have he (i : Fin M) : (c i-m-v i)^2 = (c i-v i)^2-2*m*(c i-v i)+m^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,hv,sub_zero,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul, ← hm]
  nlinarith only [mul_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M) (sq_nonneg m)]

theorem centerVector_coordinate_bound {M : ℕ} (hM : 0 < M) (v : Vec M) (b : ℝ)
    (hv : ∀ j, |v j| ≤ b) (i : Fin M) : |centerVector v i| ≤ 2*b := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have hs : |∑ j, v j| ≤ (M:ℝ)*b := (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => hv i).trans_eq (by simp [nsmul_eq_mul]))
  have hm : |(∑ j, v j)/(M:ℝ)| ≤ b := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    simpa only [mul_comm] using hs
  change |v i-(∑ j, v j)/(M:ℝ)| ≤ 2*b
  have ht := abs_sub_le (v i) 0 ((∑ j,v j)/(M:ℝ))
  simp only [sub_zero,zero_sub,abs_neg] at ht
  linarith only [ht,hv i,hm]

theorem g4_clip_center_approximation {M L : ℕ} (hL : 0 < L) (hM : 2*L ≤ M)
    (v : Vec M) (hv : Antitone v) (hv₀ : ∑ j, v j = 0) (hv₁ : ‖v‖ = 1) :
    let c := clipCoefficients v ⟨L-1,by omega⟩ ⟨M-L,by omega⟩
    let w := centerVector c
    ‖w-v‖^2 ≤ 4*‖(endPrefixSpan M L).starProjection v‖^2 + 8*((L:ℝ)/M) ∧
    Antitone w.ofLp ∧ (∑ j,w j) = 0 ∧ ∀ j, |w j| ≤ 2/Real.sqrt (L:ℝ) := by
  intro c w
  have hp : 0 < M := by omega
  let l : Fin M := ⟨L-1,by omega⟩
  let u : Fin M := ⟨M-L,by omega⟩
  have hlu : l ≤ u := by change L-1 ≤ M-L; omega
  refine ⟨?_,centerVector_antitone _ (clipCoefficients_antitone v hv l u),
    centerVector_sum_zero hp c,?_⟩
  · have hl := endPrefix_coordinate_energy hp v hv₀ (Iio l) (L := L) (fun i hi =>
      Or.inl (by have h := mem_Iio.mp hi; change i.val < L-1 at h; omega))
    have hu := endPrefix_coordinate_energy hp v hv₀ (Ioi u) (L := L) (fun i hi =>
      Or.inr (by have h := mem_Ioi.mp hi; change M-L < i.val at h; omega))
    have he := (centerVector_distance hp v c hv₀).trans (clip_difference_energy v hv l u hlu)
    rw [hv₁,one_pow,mul_one] at he
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have hM' : (0:ℝ) < M := by exact_mod_cast hp
    have hLM : 2*(L:ℝ) ≤ M := by exact_mod_cast hM
    have hl' : (l.val:ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    have hu' : (u.val:ℝ) = (M:ℝ)-L := Nat.cast_sub (by omega)
    have hleft : (l.val:ℝ)/((M:ℝ)-l.val) ≤ 2*((L:ℝ)/M) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) hM']
      nlinarith only [mul_le_mul_of_nonneg_left hl' (by linarith : 0 ≤ (M:ℝ)+2*L),
        mul_nonneg hL'.le (sub_nonneg.mpr hLM)]
    have hright : ((M:ℝ)-u.val)/((u.val:ℝ)+1) ≤ 2*((L:ℝ)/M) := by
      rw [hu',← mul_div_assoc,div_le_div_iff₀ (by linarith) hM']
      nlinarith only [mul_nonneg hL'.le (sub_nonneg.mpr hLM),hL']
    linarith only [he,hl,hu,hleft,hright]
  · intro j
    have hlo : (L:ℝ) ≤ (l.val:ℝ)+1 := by exact_mod_cast (by change L ≤ L-1+1; omega)
    have hhi : (L:ℝ) ≤ (M:ℝ)-(u.val:ℝ) := by
      rw [show (u.val:ℝ) = (M:ℝ)-L from Nat.cast_sub (by omega)]
      ring_nf
      exact le_rfl
    have hb (i : Fin M) : |c i| ≤ 1/Real.sqrt (L:ℝ) := by
      simpa only [hv₁] using clipCoefficients_abs_le v hv l u hlu (L:ℝ) (by positivity) hlo hhi i
    simpa only [mul_one_div] using centerVector_coordinate_bound hp c _ hb j

theorem g4_maxAbs_le_of_bound {M : ℕ} (c : Fin M → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, |c i| ≤ b) : Window.maxAbs c ≤ b := by
  unfold Window.maxAbs
  rw [← Real.coe_toNNReal _ hb,NNReal.coe_le_coe,Finset.sup_le_iff]
  exact fun i _ => Real.toNNReal_mono (h i)

end Diffuse
