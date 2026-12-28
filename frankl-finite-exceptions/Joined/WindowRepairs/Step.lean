module

public import Joined.LastTools.SliceNormal
public import Joined.WindowRepairs.Rows

@[expose] public section

/-! The score of one uniform row of a pool of `k` rows: the mass of a short interval, from the
normal approximation for a single slice. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous
open scoped BigOperators

variable {N : ℕ}

open Classical in
/-- The indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp,ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q :=
  le_antisymm (ind_mono h.1) (ind_mono h.2)
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p*ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind,hp,hq]

/-- The sum of the squares of the scores of a set. -/
noncomputable def sq (v : Fin N → ℝ) (P : Row N) : ℝ := score (fun x => (v x)^2) P

open LastTools in
/-- The distribution function of the score of a row of a pool of `k` rows. -/
theorem row_cdf {v : Fin N → ℝ} {P : Row N} {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hP : P.card = k*d) {τ : ℝ} (hτ : ∀ x, |v x| ≤ τ) {T s : ℝ}
    (hT : T = sq v P-(score v P)^2/(k*d:ℕ)) (hT₀ : (k:ℝ)/2 ≤ T)
    (hs : 0 ≤ s) (hs₂ : s^2 = T*(1-1/k)*(d/((k*d:ℕ)-1))) (y : ℝ) :
    |rowAvg d P (fun X => ind (score v X ≤ y))-Phi ((y-score v P/k)/s)| ≤ 40*τ := by
  classical
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  have hn : (P.card:ℝ) = k*d := by rw [hP]; push_cast; rfl
  have hn₀ : (0:ℝ) < P.card := by rw [hn]; positivity
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn₁ : (0:ℝ) < (P.card:ℝ)-1 := by rw [hn]; nlinarith
  have hT₁ : 0 < T := by linarith
  have hτ₀ : 0 ≤ τ := by
    obtain ⟨x,_⟩ := card_pos.mp (by rw [hP]; positivity : 0 < P.card)
    exact (abs_nonneg _).trans (hτ x)
  let u : ℝ := score v P/P.card
  let c : Fin N → ℝ := fun x => (v x-u)/√T
  have hsT : 0 < √T := Real.sqrt_pos.mpr hT₁
  have hc : ∑ x ∈ P, c x = 0 := by
    simp only [c]
    rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [u,score]
    rw [mul_div_cancel₀ _ hn₀.ne',sub_self,zero_div]
  have hc₂ : ∑ x ∈ P, c x^2 = 1 := by
    simp only [c,div_pow,Real.sq_sqrt hT₁.le]
    rw [← sum_div,div_eq_one_iff_eq hT₁.ne',hT]
    simp only [sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
    rw [show ∑ i ∈ P, v i = score v P from rfl,show ∑ i ∈ P, v i^2 = sq v P from rfl]
    simp only [u]
    rw [hn]; push_cast; field_simp; ring
  have hu : |u| ≤ τ := by
    simp only [u]
    rw [abs_div,abs_of_pos hn₀,div_le_iff₀ hn₀]
    calc
      |score v P| ≤ ∑ x ∈ P, |v x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ P, τ := sum_le_sum fun x _ => hτ x
      _ = τ*P.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have hγ : ∀ x ∈ P, |c x| ≤ 2*τ/√T := fun x _ => by
    simp only [c]
    rw [abs_div,abs_of_pos hsT]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hτ x])) hsT.le
  have hdk : d < P.card := by rw [hP]; nlinarith
  have hv := slice_kolmogorov hd hdk hc hc₂ hγ ((y-score v P/k)/s)
  have hkk : (0:ℝ) < 1-1/k := by
    rw [sub_pos,div_lt_one hk₀]; linarith
  have hs₀ : 0 < s := by
    refine lt_of_le_of_ne hs fun h => ?_
    rw [← h,zero_pow two_ne_zero] at hs₂
    have : 0 < T*(1-1/k)*(d/((k*d:ℕ)-1)) := by
      rw [← hP]; positivity
    linarith
  have hvf : √T*√(vfac P d) = s := by
    rw [← Real.sqrt_mul hT₁.le]
    refine (Real.sqrt_eq_iff_mul_self_eq (by
      have := vfac_pos hd hdk; positivity) hs).mpr ?_
    rw [← pow_two,hs₂]
    unfold vfac
    rw [← hP,hn]
    rw [hn] at hn₁
    field_simp
  have he (X : Row N) (_ : X ⊆ P) (hXc : X.card = d) :
      (∑ x ∈ X, c x ≤ √(vfac P d)*((y-score v P/k)/s)) ↔ score v X ≤ y := by
    have h₁ : ∑ x ∈ X, c x = (score v X-score v P/k)/√T := by
      simp only [c]
      rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,hXc]
      simp only [u,score]
      rw [hn]; field_simp
    have h₂ : √(vfac P d)*((y-score v P/k)/s) = (y-score v P/k)/√T := by
      have : √(vfac P d) ≠ 0 := fun h => by rw [h,mul_zero] at hvf; linarith
      rw [← hvf]; field_simp
    rw [h₁,h₂,div_le_div_iff_of_pos_right hsT,sub_le_sub_iff_right]
  have h₃ : sprob P d (fun X => ∑ x ∈ X, c x ≤ √(vfac P d)*((y-score v P/k)/s)) =
      rowAvg d P (fun X => ind (score v X ≤ y)) := by
    unfold sprob
    rw [smean_eq,rowAvg_eq]
    congr 1
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨h₄,h₅⟩ := mem_powersetCard.mp hX
    exact ind_congr (he X h₄ h₅)
  rw [h₃] at hv
  refine hv.trans ?_
  have hp : (d:ℝ)/P.card = 1/k := by rw [hn]; field_simp
  rw [hp]
  have h₄ : (1:ℝ)/2 ≤ √T*√(1/k*(1-1/k)) := by
    rw [← Real.sqrt_mul hT₁.le]
    apply Real.le_sqrt_of_sq_le
    have h₅ : (1:ℝ)/2 ≤ 1-1/k := by
      have : (1:ℝ)/k ≤ 1/2 := one_div_le_one_div_of_le two_pos hk₂
      linarith
    calc
      ((1:ℝ)/2)^2 = (k/2)*(1/k*(1/2)) := by field_simp
      _ ≤ T*(1/k*(1-1/k)) := by gcongr
  have h₆ : 0 < √(1/k*(1-1/k)) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ h₆,show 10*(2*τ/√T) = 20*τ/√T by ring,div_le_iff₀ hsT]
  nlinarith

open LastTools in
theorem Phi_sub_le {x y : ℝ} (h : x ≤ y) : Phi y-Phi x ≤ (y-x)*phi 0 := by
  rcases h.eq_or_lt with rfl | h
  · simp
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope Phi phi h continuous_Phi.continuousOn
    fun z _ => hasDerivAt_Phi z
  rw [eq_div_iff (by linarith)] at hc
  rw [← hc,mul_comm]
  exact mul_le_mul_of_nonneg_left (phi_le_zero c) (by linarith)

open LastTools in
theorem le_Phi_sub {x y M : ℝ} (h : x ≤ y) (hx : -M ≤ x) (hy : y ≤ M) :
    (y-x)*(phi 0*(1-M^2/2)) ≤ Phi y-Phi x := by
  rcases h.eq_or_lt with rfl | h
  · simp
  obtain ⟨c,hc₀,hc⟩ := exists_hasDerivAt_eq_slope Phi phi h continuous_Phi.continuousOn
    fun z _ => hasDerivAt_Phi z
  rw [eq_div_iff (by linarith)] at hc
  rw [← hc,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have h₁ : phi c = phi 0*Real.exp (-(c^2)/2) := by unfold phi; simp; ring
  rw [h₁]
  refine mul_le_mul_of_nonneg_left ?_ (phi_pos 0).le
  have h₂ : c^2 ≤ M^2 := sq_le_sq' (by linarith [hc₀.1]) (by linarith [hc₀.2])
  have := Real.add_one_le_exp (-(c^2)/2)
  linarith

/-- A pool of `k` rows whose sum of squares is nearly `k` and whose score is moderate. -/
structure Typical (v : Fin N → ℝ) (d k : ℕ) (β : ℝ) (P : Row N) : Prop where
  card : P.card = k*d
  sq_le : |sq v P-k| ≤ β*k
  score_le : (score v P)^2 ≤ β*(k^2*d)

section
variable {v : Fin N → ℝ} {P : Row N} {k d : ℕ} {β τ : ℝ}

theorem Typical.scale (h : Typical v d k β P) (hk : 2 ≤ k) (hβ : β ≤ 1/16)
    (hd : 1 ≤ β*d) :
    ∃ T s : ℝ, T = sq v P-(score v P)^2/(k*d:ℕ) ∧ (k:ℝ)/2 ≤ T ∧ 0 ≤ s ∧
      s^2 = T*(1-1/k)*(d/((k*d:ℕ)-1)) ∧ (1-2*β)*(1-1/k) ≤ s^2 ∧ s^2 ≤ (1+β)^2 := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hβ₀ : 0 < β := by
    by_contra! hh
    nlinarith [mul_nonneg (neg_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) d)]
  have hd₁ : (16:ℝ) ≤ d := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd₀ : (0:ℝ) < d := by linarith
  let T := sq v P-(score v P)^2/(k*d:ℕ)
  have hW : (score v P)^2/(k*d:ℕ) ≤ β*k := by
    rw [div_le_iff₀ (by push_cast; positivity)]
    push_cast; nlinarith [h.score_le]
  have hW₀ : 0 ≤ (score v P)^2/(k*d:ℕ) := by positivity
  have hS := abs_le.mp h.sq_le
  have hT₁ : (1-2*β)*k ≤ T := by simp only [T]; linarith [hS.1]
  have hT₂ : T ≤ (1+β)*k := by simp only [T]; linarith [hS.2]
  have hkd : (0:ℝ) < (k*d:ℕ)-1 := by push_cast; nlinarith
  have hkk : (0:ℝ) < 1-1/k := by rw [sub_pos,div_lt_one hk₀]; linarith
  have hkk₁ : (1:ℝ)-1/k ≤ 1 := by have : (0:ℝ) < 1/k := by positivity
                                  linarith
  have hr₁ : (1:ℝ)/k ≤ d/((k*d:ℕ)-1) := by
    rw [div_le_div_iff₀ hk₀ hkd]; push_cast; linarith
  have hr₂ : (d:ℝ)/((k*d:ℕ)-1) ≤ (1+β)/k := by
    rw [div_le_div_iff₀ hkd hk₀]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd hk₀.le]
  have hT₀ : 0 ≤ T := le_trans (by nlinarith) hT₁
  refine ⟨T,√(T*(1-1/k)*(d/((k*d:ℕ)-1))),rfl,by nlinarith,Real.sqrt_nonneg _,
    Real.sq_sqrt (by positivity),?_,?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    calc
      (1-2*β)*(1-1/k) = ((1-2*β)*k)*(1-1/k)*(1/k) := by field_simp
      _ ≤ _ := by gcongr
  · rw [Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ((1+β)*k)*1*((1+β)/k) := by gcongr
      _ = _ := by field_simp

theorem ind_window (y a w : ℝ) (hw : 0 ≤ w) :
    ind (a < y ∧ y ≤ a+w) = ind (y ≤ a+w)-ind (y ≤ a) := by
  by_cases h₁ : y ≤ a
  · rw [ind_false (by simp [h₁]),ind_true h₁,ind_true (by linarith)]; norm_num
  · rw [ind_false h₁,sub_zero]
    exact ind_congr ⟨And.right,fun h => ⟨not_le.mp h₁,h⟩⟩

/-- The mass of an interval is at most its length times the largest density. -/
theorem row_upper (h : Typical v d k β P) (hk : 2 ≤ k) (hβ : β ≤ 1/16) (hd : 1 ≤ β*d)
    (hτ : ∀ x, |v x| ≤ τ) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    rowAvg d P (fun X => ind (a < score v X ∧ score v X ≤ a+w)) ≤
      w*LastTools.phi 0*(1+2*β)*√(k/(k-1))+80*τ := by
  obtain ⟨T,s,hT,hT₀,hs,hs₂,hl,_⟩ := h.scale hk hβ hd
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : (0:ℝ) < k-1 := by linarith
  have hβ₀ : 0 ≤ β := by
    by_contra! hh; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd₀ : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · norm_num at hd
    · exact h
  have hkk : (0:ℝ) < 1-1/k := by
    rw [sub_pos,div_lt_one (by linarith)]; linarith
  have hs₀ : 0 < s := by
    refine lt_of_le_of_ne hs fun hh => ?_
    rw [← hh,zero_pow two_ne_zero] at hl
    have : 0 < (1-2*β)*(1-1/(k:ℝ)) := mul_pos (by linarith) hkk
    linarith
  simp_rw [ind_window _ a w hw]
  rw [rowAvg_sub]
  have h₁ := abs_le.mp (row_cdf hk hd₀ h.card hτ hT hT₀ hs hs₂ (a+w))
  have h₂ := abs_le.mp (row_cdf hk hd₀ h.card hτ hT hT₀ hs hs₂ a)
  have h₃ := Phi_sub_le (x := (a-score v P/k)/s) (y := (a+w-score v P/k)/s)
    (div_le_div_of_nonneg_right (by linarith) hs)
  have h₄ : ((a+w-score v P/k)/s-(a-score v P/k)/s) = w/s := by rw [← sub_div]; ring
  rw [h₄] at h₃
  have h₅ : 1/s ≤ (1+2*β)*√(k/(k-1)) := by
    rw [div_le_iff₀ hs₀]
    refine (sq_le_sq₀ zero_le_one (by positivity)).mp ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      (1:ℝ)^2 ≤ (1+2*β)^2*(1-2*β) := by nlinarith [sq_nonneg β]
      _ = (1+2*β)^2*(k/(k-1))*((1-2*β)*(1-1/k)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have h₆ : w/s*LastTools.phi 0 ≤ w*LastTools.phi 0*(1+2*β)*√(k/(k-1)) := by
    calc
      _ = w*LastTools.phi 0*(1/s) := by ring
      _ ≤ w*LastTools.phi 0*((1+2*β)*√(k/(k-1))) :=
        mul_le_mul_of_nonneg_left h₅ (mul_nonneg hw (LastTools.phi_pos 0).le)
      _ = _ := by ring
  linarith [h₁.2,h₂.1]

/-- An interval near the mean has nearly the mass given by the density at the mean. -/
theorem row_lower (h : Typical v d k β P) (hk : 2 ≤ k) (hβ : β ≤ 1/16) (hd : 1 ≤ β*d)
    (hτ : ∀ x, |v x| ≤ τ) {a w M : ℝ} (hw : 0 ≤ w) (hM : M ≤ 1/2)
    (ha : -M ≤ a-score v P/k) (hb : a+w-score v P/k ≤ M) :
    w*LastTools.phi 0*(1-β)*(1-2*M^2)-80*τ ≤
      rowAvg d P (fun X => ind (a < score v X ∧ score v X ≤ a+w)) := by
  obtain ⟨T,s,hT,hT₀,hs,hs₂,hl,hu⟩ := h.scale hk hβ hd
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hβ₀ : 0 ≤ β := by
    by_contra! hh; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hM₀ : 0 ≤ M := by linarith
  have hd₀ : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · norm_num at hd
    · exact h
  have hkk : (1:ℝ)/2 ≤ 1-1/k := by
    have : (1:ℝ)/k ≤ 1/2 := one_div_le_one_div_of_le two_pos hk₂
    linarith
  have hs₃ : (1:ℝ)/4 ≤ s^2 := le_trans (by nlinarith) hl
  have hs₄ : (1:ℝ)/2 ≤ s := by nlinarith
  have hs₀ : 0 < s := by linarith
  have hs₅ : s ≤ 1+β := (sq_le_sq₀ hs (by linarith)).mp hu
  simp_rw [ind_window _ a w hw]
  rw [rowAvg_sub]
  have h₁ := abs_le.mp (row_cdf hk hd₀ h.card hτ hT hT₀ hs hs₂ (a+w))
  have h₂ := abs_le.mp (row_cdf hk hd₀ h.card hτ hT hT₀ hs hs₂ a)
  have h₃ := le_Phi_sub (x := (a-score v P/k)/s) (y := (a+w-score v P/k)/s) (M := 2*M)
    (div_le_div_of_nonneg_right (by linarith) hs)
    (by rw [le_div_iff₀ hs₀]; nlinarith) (by rw [div_le_iff₀ hs₀]; nlinarith)
  have h₄ : ((a+w-score v P/k)/s-(a-score v P/k)/s) = w/s := by rw [← sub_div]; ring
  rw [h₄] at h₃
  have h₅ : 1-β ≤ 1/s := by
    rw [le_div_iff₀ hs₀]
    nlinarith
  have h₆ : w*LastTools.phi 0*(1-β)*(1-2*M^2) ≤ w/s*(LastTools.phi 0*(1-(2*M)^2/2)) := by
    calc
      _ = w*LastTools.phi 0*(1-2*M^2)*(1-β) := by ring
      _ ≤ w*LastTools.phi 0*(1-2*M^2)*(1/s) := mul_le_mul_of_nonneg_left h₅
        (mul_nonneg (mul_nonneg hw (LastTools.phi_pos 0).le) (by nlinarith))
      _ = _ := by ring
  linarith [h₁.1,h₂.2]

end
end WindowRepairs
