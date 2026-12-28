module

public import Joined.Tree.CurvatureActualOdd
public import Joined.Tree.CurvatureActualProjected
public import Joined.Tree.CurvatureDependentLimit
public import Joined.Tree.CurvatureWindowGeometry

@[expose] public section

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowTree

set_option maxHeartbeats 1800000 in
/-- Proposition 24.6 on the actual private cutoff and its centered
linear projection, with the original reservoir hypotheses. -/
theorem curvature_identity (c₁ : ℝ) (hc₁ : 0 < c₁) : Stmt_24_6 c₁ := by
  intro D B hD hProj hB hQ hShort hBig hρ
  let p (i : ℕ) := D.s.params i
  let b (i : ℕ) := Split.pure (p i) (D.K i)
  let P (i : ℕ) := (b i).P
  let M (i : ℕ) := (D.M i : ℝ)
  let K (i : ℕ) := (D.K i : ℝ)
  let κ (i : ℕ) := ((min (b i).K (b i).g : ℕ) : ℝ)
  let ρ (i : ℕ) := (b i).α+(b i).β
  let Q (i : ℕ) := curvatureCubicBudget D i
  let γ (i : ℕ) := (b i).cStar
  let a (i : ℕ) := (((p i).r : ℝ)-1)⁻¹
  let c := min 1 c₁
  have hc : 0 < c := lt_min one_pos hc₁
  let C₀ := 2*(1+1/c₁)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨K₀,C,hC,HC⟩ := curvature_actual_projected C₀ hC₀
  obtain ⟨O,hO,HO⟩ := curvature_actual_odd C₀ hC₀.le
  obtain ⟨R,hR,HR⟩ := curvature_window_projection D c₁ hc₁ hD hProj B hB hShort
  obtain ⟨B₀,hB₀,hB₀'⟩ := hBig
  have hGeo := curvature_window_geometry D c₁ hc₁ hD K₀ hρ
  have hP₀ : ∀ᶠ i in atTop, 0 < P i := by
    filter_upwards [hGeo] with i hi
    have h : 1 ≤ P i := hi.2.2.2.2.2.2.2.2.2.1
    linarith only [h]
  have hB₁ : ∀ᶠ i in atTop, 0 < B i := by filter_upwards [HR] with i hi; linarith only [hi.1]
  have hBM : ∀ᶠ i in atTop, B i ≤ B₀*M i := by
    filter_upwards [hB₀',hB₁] with i hi hBi
    rw [abs_of_pos hBi,abs_of_nonneg (Nat.cast_nonneg (D.M i))] at hi
    exact hi
  have hM₀ (i : ℕ) : 0 ≤ M i := Nat.cast_nonneg _
  have hQ₀ (i : ℕ) : 0 ≤ Q i := by dsimp [Q,curvatureCubicBudget]; positivity
  have hscale : Tendsto (fun i => M i/P i) atTop (𝓝 0) :=
    curvature_little_o_ratio M P hD.2.2.2.1 hP₀
  have hQL : Tendsto (fun i => Q i/B i) atTop (𝓝 0) := curvature_little_o_ratio Q B hQ hB₁
  have hKL : Tendsto (fun i => (M i)^2/K i/B i) atTop (𝓝 0) :=
    curvature_little_o_ratio (fun i => (M i)^2/K i) B hShort hB₁
  have hκL : Tendsto (fun i => (M i)^2/κ i/B i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i => (1/c)*((M i)^2/K i/B i)) atTop (𝓝 0) by simpa only [mul_zero] using hKL.const_mul (1/c))
    · filter_upwards [hB₁] with i hBi
      exact div_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hBi.le
    · filter_upwards [hGeo,hB₁] with i hGeo hBi
      obtain ⟨_,_,_,_,_,_,_,_,_,hp,hK,_,hκ,_,_,_,_,_,_,_,_,_,_⟩ := hGeo
      change P i^2 = K i at hK
      change c*(P i)^2 ≤ κ i at hκ
      rw [hK] at hκ
      have hK₀ : 0 < K i := hK ▸ sq_pos_of_pos (by linarith only [hp] : 0 < P i)
      have h := div_le_div_of_nonneg_left (sq_nonneg (M i)) (mul_pos hc hK₀) hκ
      exact (div_le_div_of_nonneg_right h hBi.le).trans_eq (by ring)
  let E (i : ℕ) := curvatureNormalError (κ i) (M i/P i) ((∑ j, |D.coeff i j|^3)/((p i).r*(P i)^3)) (ρ i)
  have hEeq : ∀ᶠ i in atTop, E i = curvatureNormalError (κ i) (M i/P i) (Q i/P i) (ρ i) := by
    filter_upwards [hGeo] with i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,hPi,hK,_,_,_,_,_,_,_,hr,_,_,_,_⟩ := hi
    change P i^2 = (D.K i : ℝ) at hK
    dsimp only [E,Q,curvatureCubicBudget]
    congr 1
    rw [← hK]
    change (∑ j, |D.coeff i j|^3)/((p i).r*(P i)^3) =
      (∑ j, |D.coeff i j|^3)/((p i).r*(P i)^2)/P i
    rw [div_div]
    congr 1
    ring
  have hNorm : Tendsto (fun i => Real.sqrt (E i)*Real.sqrt (M i*B i)/B i) atTop (𝓝 0) := by
    have h := curvature_window_normal_error M P B Q ρ κ B₀ c hB₀.le hc hscale hQL (by
      filter_upwards [hGeo,HR,hBM] with i hi hR hMi
      obtain ⟨_,_,_,_,_,_,_,_,_,hp,_,_,hκ,_,hρ₀,hρ₁,_,_,_,_,_,_,_⟩ := hi
      exact ⟨hM₀ i,hp,hR.1,hQ₀ i,hρ₀,hρ₁,hMi,hκ⟩)
    exact Tendsto.congr' (by filter_upwards [hEeq] with i hi; rw [hi]) h
  let eG (i : ℕ) := O*(Q i+(M i)^2/(κ i*P i))
  let eR (i : ℕ) := C*((M i)^2/κ i+M i/P i*(D.gain i+R*B i)+
    (M i)^2*(R*B i)/(P i)^2+Real.sqrt (M i*(R*B i))*Real.sqrt (E i))
  have hGN : Tendsto (fun i => eG i/B i) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => O*(Q i/B i+(M i)^2/κ i/B i)) atTop (𝓝 0) := by
      simpa only [add_zero,mul_zero] using (hQL.add hκL).const_mul O
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [hGeo,hB₁] with i hi hBi
      have hPi : 0 < P i := by linarith only [hi.2.2.2.2.2.2.2.2.2.1]
      have hκ₀ : 0 ≤ κ i := Nat.cast_nonneg _
      exact div_nonneg (mul_nonneg hO.le (add_nonneg (hQ₀ i)
        (div_nonneg (sq_nonneg _) (mul_nonneg hκ₀ hPi.le)))) hBi.le
    · filter_upwards [hGeo,hB₁] with i hi hBi
      have hP : 1 ≤ P i := hi.2.2.2.2.2.2.2.2.2.1
      have hP' : 0 < P i := by linarith only [hP]
      have he : (M i)^2/(κ i*P i) ≤ (M i)^2/κ i := by
        rw [← div_div]
        exact div_le_self (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hP
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hO.le) hBi.le).trans_eq (by ring)
  have hRN : Tendsto (fun i => eR i/B i) atTop (𝓝 0) := by
    have hU : Tendsto (fun i => C*((M i)^2/κ i/B i+(1+R)*(M i/P i)+
        R*(M i/P i)^2+Real.sqrt R*(Real.sqrt (E i)*Real.sqrt (M i*B i)/B i))) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((hκL.add (hscale.const_mul (1+R))).add ((hscale.pow 2).const_mul R)).add
          (hNorm.const_mul (Real.sqrt R))).const_mul C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    · filter_upwards [hGeo,HR,hB₁,hD.2.2.2.2] with i hi hr hBi hf
      have hP : 0 < P i := by linarith only [hi.2.2.2.2.2.2.2.2.2.1]
      have hg := private_merger_gain_nonneg (D.tests i) hf
      change 0 ≤ D.gain i at hg
      dsimp only [eR]
      positivity
    · filter_upwards [hGeo,HR,hB₁] with i hi hR' hBi
      have hP : 0 < P i := by linarith only [hi.2.2.2.2.2.2.2.2.2.1]
      have hW : M i/P i*(D.gain i+R*B i)/B i ≤ (1+R)*(M i/P i) := by
        apply (div_le_iff₀ hBi).mpr
        have hh : D.gain i+R*B i ≤ B i+R*B i := add_le_add_left hR'.2.2.1 _
        exact (mul_le_mul_of_nonneg_left hh (div_nonneg (hM₀ i) hP.le)).trans_eq (by ring)
      have hW' : (M i)^2*(R*B i)/(P i)^2/B i = R*(M i/P i)^2 := by field_simp <;> ring
      have hS : Real.sqrt (M i*(R*B i))*Real.sqrt (E i)/B i =
          Real.sqrt R*(Real.sqrt (E i)*Real.sqrt (M i*B i)/B i) := by
        rw [show M i*(R*B i) = R*(M i*B i) by ring,Real.sqrt_mul hR.le]
        ring
      dsimp only [eR]
      rw [mul_div_assoc,add_div,add_div,add_div,hW',hS]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl hW) le_rfl) le_rfl) hC.le
  let Ω (i : ℕ) := ChainOrders (b i) × Fin (D.tests i).count
  let μ (i : ℕ) := curvatureCutoffMass (D.tests i)
  let T (i : ℕ) (x : Ω i) := ((D.tests i).cutoff x.1 x.2 : ℝ)
  let Z (i : ℕ) (x : Ω i) := score (D.coeff i) ((chainOfOrders x.1).row 0)
  have hRes := curvature_dependent_limit_from_pairing_and_normal (fun i => (univ : Finset (Ω i))) μ T Z
    P M B D.mean γ eG eR C₀ B₀ 1 (2*(R+1)) hC₀.le hB₀.le (by norm_num) (by positivity)
    hscale hGN hRN (by
      filter_upwards [hGeo,HR,hBM,hD.2.2.2.2,hProj] with i hi hR' hMB hf hc'
      obtain ⟨hm,hKM,hgM,hKi,hgi,hK₀,hSize,hLo,hHi,hP,hK,hMP,hκ,ha,hρ₀,hρ₁,hγ,hγC,hr,hal,hel,hO₁,hO₂⟩ := hi
      obtain ⟨hB',hmB,_,hR₀,hR₁⟩ := hR'
      have hPi : 0 < P i := by linarith only [hP]
      have hBi : 0 < B i := by linarith only [hB']
      have hM' : 0 < D.M i := by
        have h : 0 < M i := by
          by_contra! hh
          exact hBi.not_ge (hMB.trans (mul_nonpos_of_nonneg_of_nonpos hB₀.le hh))
        change (0 : ℝ) < (D.M i : ℝ) at h
        exact_mod_cast h
      change 6*(D.M i+1) ≤ (b i).K at hKM
      change 6*(D.M i+1) ≤ (b i).g at hgM
      change 9*(b i).K ≤ (b i).m at hKi
      change 9*(b i).g ≤ (b i).N at hgi
      have hSmallI : 2 ≤ (b i).K := by omega
      have hSmallO : 2 ≤ (b i).g := by omega
      have hRoomI : 2*(b i).K+1 ≤ (b i).m := by omega
      have hRoomO : 2*(b i).g+1 ≤ (b i).N := by omega
      have hPartI : (b i).K ≤ (b i).m := by omega
      have hPartO : (b i).g ≤ (b i).N := by omega
      have hκ₀ : 0 < κ i := by dsimp [κ]; exact_mod_cast (show 0 < min (b i).K (b i).g by omega)
      have hκ₁ : κ i ≤ (b i).K := by dsimp [κ]; exact_mod_cast (min_le_left (b i).K (b i).g)
      have hκ₂ : κ i ≤ (b i).g := by dsimp [κ]; exact_mod_cast (min_le_right (b i).K (b i).g)
      obtain ⟨hμ,hμ₁⟩ := curvature_cutoff_mass_normalized (D.tests i) hf
      refine ⟨hPi,hM₀ i,hBi,hmB,hMB,hγ.le,hγC,fun x _ => hμ x,hμ₁,?_,?_,?_,?_⟩
      · rw [curvature_cutoff_mass_law (D.tests i)
          (fun o t => originPrimitive (curvaturePhi (γ i)) (Z i (o,t)/P i))]
        have hh := HO (D.tests i) hf hm hSmallI hSmallO hRoomI hRoomO (D.mean i)
          (D.coeff i) hc' (P i) (κ i) hPi hκ₀ hκ₁ hκ₂ hr hal hel (γ i) hγ.le hγC
        change _ ≤ eG i
        dsimp only [eG,Q,curvatureCubicBudget]
        rw [← hK]
        exact hh
      · rw [curvature_cutoff_mass_law (D.tests i)
          (fun o t => (T i (o,t)-D.mean i-Z i (o,t))*curvaturePhi (γ i) (Z i (o,t)/P i))]
        have hR₀' : pairAggregateError (D.tests i) ≤ M i*(R*B i) := hR₀.trans_eq (by ring)
        have hR₁' : (D.tests i).average (fun o t => (D.residual i o t)^2) ≤ M i*(R*B i) :=
          hR₁.trans_eq (by ring)
        have hh := HC (D.tests i) hf hm hM' hKM hgM hKi hgi hK₀ hSize hLo hHi (D.mean i) (D.coeff i) hc'
          (P i) (R*B i) (ρ i) (a i) (γ i) hPi hMP (mul_nonneg hR.le hBi.le)
          hρ₀ ha hγ hγC hr hal hel hO₁ hO₂ hR₀' hR₁'
        exact hh
      · rw [one_mul,curvature_cutoff_mass_law (D.tests i) (fun o t => (Z i (o,t)/P i)^2)]
        have hh := (curvature_private_original_square (D.tests i) hf hm hSmallI hSmallO hPartI hPartO (D.mean i) (D.coeff i) hc').1
        have he : (D.tests i).average (fun o t => (Z i (o,t)/P i)^2) =
            (D.tests i).average (fun o t => (Z i (o,t))^2)/(P i)^2 := by
          simp only [div_pow,PrivateRankTests.average,Window.expectation,div_eq_mul_inv,mul_assoc,sum_mul]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        rw [he,div_pow]
        exact div_le_div_of_nonneg_right hh (sq_nonneg _)
      · have hs (x : Ω i) :
            (T i x-Z i x)^2 ≤ 2*(T i x-D.mean i-Z i x)^2+2*(D.mean i)^2 := by
          nlinarith only [sq_nonneg ((T i x-D.mean i-Z i x)-D.mean i)]
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hs x) (hμ x)).trans ?_
        have he : (∑ x : Ω i, μ i x*(2*(T i x-D.mean i-Z i x)^2+2*(D.mean i)^2)) =
            2*(D.tests i).average (fun o t => (D.residual i o t)^2)+2*(D.mean i)^2 := by
          simp only [mul_add,sum_add_distrib,mul_left_comm (μ i _),← mul_sum,← sum_mul,hμ₁,one_mul]
          have hμ₂ :
              (∑ x : Ω i, μ i x*(T i x-D.mean i-Z i x)^2) =
                (D.tests i).average (fun o t => (D.residual i o t)^2) :=
            curvature_cutoff_mass_law (D.tests i) (fun o t => (D.residual i o t)^2)
          rw [hμ₂,show (∑ x : Ω i, μ i x) = 1 from hμ₁,one_mul]
        rw [he]
        nlinarith only [hR₁,mul_nonneg (hM₀ i) hBi.le,mul_nonneg hR.le (sq_nonneg (D.mean i))])
  change LittleO (fun i => P i*(D.tests i).average
    (fun o t => originPrimitive (curvaturePhi (γ i)) ((D.tests i).cutoff o t/P i))-D.mean i) B
  intro ε hε
  filter_upwards [hRes ε hε] with i hi
  rw [curvature_cutoff_mass_law (D.tests i)
    (fun o t => originPrimitive (curvaturePhi (γ i)) (T i (o,t)/P i))] at hi
  exact hi

end WindowTree
