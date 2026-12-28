module

public import Joined.Tree.ActualRankBalance

@[expose] public section

open Finset Window

namespace WindowTree

/-- The short interval bound on the log ratio of the actual rank
weights, with a constant depending only on the population ratio. -/
theorem short_rank_log_linear {a : Parameters} (v : Split a) (hm : v.m ≤ a.n) (hK : v.K ≤ a.d)
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (hk : 1 ≤ v.K) (hℓ : 0 ≤ v.ell)
    (hI : η*v.K ≤ (v.m : ℝ)-v.K) (hG : η*v.K ≤ v.g)
    (hO : η*v.K ≤ (v.N : ℝ)-v.g) (N : ℕ) (hN : (N : ℝ)+1 ≤ η*v.K/2)
    (j : ℤ) (hjn : |j| ≤ (N : ℤ)) (hj : |(j : ℝ)| ≤ 1/v.H) :
    0 < v.W j/v.W 0 ∧
    |Real.log (v.W j/v.W 0)| ≤ (1+6/η+32/η^2)*v.H*|(j : ℝ)| := by
  let k := (v.K : ℝ)
  let P := v.P
  let d := η*k
  let u := (v.m : ℝ)-v.K
  let g := (v.g : ℝ)
  let w := (v.N : ℝ)-v.g
  let t := |(j : ℝ)|
  let A := 1/u+1/g+1/k+1/w
  have hk' : 1 ≤ k := Nat.one_le_cast.mpr hk
  have hk₀ : 0 < k := by linarith
  have hd : 0 < d := mul_pos hη hk₀
  have hdk : d ≤ k := mul_le_of_le_one_left hk₀.le hη₁
  have hP₀ : 0 < P := Real.sqrt_pos.mpr hk₀
  have hP₁ : 1 ≤ P := calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ P := Real.sqrt_le_sqrt hk'
  have hPP : P^2 = k := Real.sq_sqrt hk₀.le
  have hH₀ : 0 < v.H := add_pos_of_nonneg_of_pos hℓ (one_div_pos.mpr hP₀)
  have hPH : 1 ≤ P*v.H := by
    change 1 ≤ P*(v.ell+1/P)
    rw [mul_add,mul_one_div,div_self hP₀.ne']
    exact le_add_of_nonneg_left (mul_nonneg hP₀.le hℓ)
  have ht : 0 ≤ t := abs_nonneg _
  have htP : t ≤ P := hj.trans ((div_le_iff₀ hH₀).mpr hPH)
  have htH : t≤1/v.H := hj
  have hPH' : (1/P : ℝ) ≤ v.H := by
    exact (div_le_iff₀ hP₀).mpr (by simpa only [mul_comm] using hPH)
  have hkH : 1/k ≤ v.H := calc
    _ ≤ 1/P := by
      have hPk : P ≤ k := by nlinarith only [hPP,mul_le_mul_of_nonneg_right hP₁ hP₀.le]
      exact one_div_le_one_div_of_le hP₀ hPk
    _ ≤ _ := hPH'
  have htK : t ≤ v.H*k := by
    have h := mul_le_mul_of_nonneg_right hPH' hk₀.le
    rw [show (1/P)*k = P by rw [← hPP]; field_simp] at h
    exact htP.trans h
  have ht₂ : (t+1)^2 ≤ 4*k := by
    have hsum : t+1 ≤ 2*P := by linarith only [htP,hP₁]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ t+1) hsum 2
    nlinarith only [h,hPP]
  have hR₁ : ∀ U, d ≤ U → 1/U ≤ 1/d := fun U hU => one_div_le_one_div_of_le hd hU
  have hA : A ≤ 4/d := by
    rw [← mul_one_div]
    dsimp only [A]
    linarith only [hR₁ u hI,hR₁ g hG,hR₁ k hdk,hR₁ w hO]
  have hE := finite_rank_expansion v hm hK d N hd hI hdk hG hO hN j hjn
  change |Real.log (v.W j/v.W 0)-v.ell*j+A*(j : ℝ)^2/2| ≤ t*(4/d+8/d^2*(t+1)^2) at hE
  have hNonempty (z : ℤ) (hz : |z| ≤ (N : ℤ)) : (v.rank z).Nonempty := by
    have hz' : |(z : ℝ)| ≤ N := by exact_mod_cast hz
    obtain ⟨hl,hu⟩ := abs_le.mp hz'
    have h₁ : 0 ≤ (v.K : ℝ)+z := by linarith only [hN,hdk,hl]
    have h₂ : (v.K : ℝ)+z ≤ v.m := by linarith only [hN,hI,hu]
    have h₃ : 0 ≤ (v.g : ℝ)-z := by linarith only [hN,hG,hu]
    have h₄ : (v.g : ℝ)-z ≤ v.N := by linarith only [hN,hO,hl]
    exact rank_nonempty_of_bounds hm hK (by exact_mod_cast h₁) (by exact_mod_cast h₂)
      (by exact_mod_cast h₃) (by exact_mod_cast h₄)
  refine ⟨div_pos (rank_weight_pos (hNonempty j hjn)) (rank_weight_pos (hNonempty 0 (by simp))),?_⟩
  have hA₀ : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (add_nonneg (add_nonneg (by linarith only [hd,hI,one_div_pos.mpr (hd.trans_le hI)])
      (one_div_pos.mpr (hd.trans_le hG)).le) (one_div_pos.mpr hk₀).le)
      (one_div_pos.mpr (hd.trans_le hO)).le
  have hℓ' : v.ell ≤ v.H := le_add_of_nonneg_right (one_div_pos.mpr hP₀).le
  have hquad : A*(j : ℝ)^2/2 ≤ ((2/η)*v.H)*t := calc
    _ ≤ (4/d)*t^2/2 := by rw [show t^2 = (j : ℝ)^2 by exact sq_abs _]; gcongr
    _ ≤ (4/d)*(v.H*k*t)/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by simpa only [sq] using mul_le_mul_of_nonneg_right htK ht) (by positivity)
    _ = _ := by dsimp [d]; field_simp; ring
  have herr : 4/d+8/d^2*(t+1)^2 ≤ (4/η+32/η^2)*v.H := calc
    _ ≤ 4/d+8/d^2*(4*k) := by gcongr
    _ = (4/η+32/η^2)*(1/k) := by dsimp [d]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkH (by positivity)
  let x := Real.log (v.W j/v.W 0)
  have hx : x = (x-v.ell*j+A*(j : ℝ)^2/2)+v.ell*j-A*(j : ℝ)^2/2 := by ring
  change |x| ≤ (1+6/η+32/η^2)*v.H*t
  rw [hx]
  have hlin : |v.ell*(j : ℝ)| ≤ v.H*t := by
    rw [abs_mul,abs_of_nonneg hℓ]
    exact mul_le_mul_of_nonneg_right hℓ' ht
  have hquad₀ : 0 ≤ A*(j : ℝ)^2/2 := by positivity
  have he := (abs_sub ((x-v.ell*j+A*(j : ℝ)^2/2)+v.ell*j) (A*(j : ℝ)^2/2)).trans
    (add_le_add (abs_add_le (x-v.ell*j+A*(j : ℝ)^2/2) (v.ell*j)) le_rfl)
  rw [abs_of_nonneg hquad₀] at he
  refine he.trans ?_
  calc
    _ ≤ t*((4/η+32/η^2)*v.H)+v.H*t+((2/η)*v.H)*t :=
      add_le_add (add_le_add (hE.trans (mul_le_mul_of_nonneg_left herr ht)) hlin) hquad
    _ = _ := by ring

/-- The linear normalized weight comparison used by the rejection
induction, including the one-half lower bound in the same window. -/
theorem rank_linear_weight_from_log (x e : ℝ) (hx : 0 < x)
    (hlog : |Real.log x| ≤ e) (he : e ≤ 1/4) :
    1-2*e ≤ x ∧ x ≤ 1+2*e ∧ 1/2 ≤ x := by
  have he₀ := (abs_nonneg (Real.log x)).trans hlog
  have h := Real.norm_exp_sub_one_sub_id_le
    (show ‖Real.log x‖ ≤ 1 by rw [Real.norm_eq_abs]; linarith only [hlog,he])
  rw [Real.exp_log hx,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have h' := abs_le.mp h
  have h'' := abs_le.mp hlog
  have hs := pow_le_pow_left₀ (abs_nonneg (Real.log x)) hlog 2
  have he' : e^2 ≤ e := by nlinarith only [mul_nonneg he₀ (show 0 ≤ 1-e by linarith)]
  exact ⟨by linarith only [h'.1,h''.1,hs,he'],
    by linarith only [h'.2,h''.2,hs,he'],by linarith only [h'.1,h''.1,hs,he',he]⟩

end WindowTree
