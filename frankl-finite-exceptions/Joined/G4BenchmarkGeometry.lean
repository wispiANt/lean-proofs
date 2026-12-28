module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Joined.Components
public import Joined.Window.Parameters

@[expose] public section

/-! Bounds at a pure width just below the variational width in G4. -/

open Filter Finset
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Diffuse

theorem G4_pure_width_geometry (a : Window.Parameters) (hvalid : a.Valid)
    (hu : 0 ≤ a.u) (hθ : a.ϑ ≤ 1) :
    ∃ K : ℕ, (Window.width a K : ℝ) ≤ a.w ∧ a.w < Window.width a K+a.r ∧
      Window.width a K < a.n := by
  have hwidth := Window.width_parameters hvalid hu
  have ht : (0:ℝ) < a.t := by exact_mod_cast (show 0 < a.t by have := hvalid.2.1; omega)
  have hn : (0:ℝ) < a.n := by exact_mod_cast (show 0 < a.n by have := hvalid.2.1; have := hvalid.2.2; omega)
  have hr : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by have := hvalid.1; omega)
  have hw : a.w ≤ (a.n:ℝ)/2 := hwidth.2.2.2.2.2.1
  have hp : 0 < a.ϑ := hwidth.2.1
  have htw : (a.t:ℝ) ≤ a.w := by
    have he : a.w*a.ϑ = a.t := by dsimp [Window.Parameters.w,Window.Parameters.W,Window.Parameters.lam]; field_simp
    have hw₀ : 0 ≤ a.w := by rw [hwidth.2.2.2.2.1]; positivity
    linarith only [he,mul_le_of_le_one_right hw₀ hθ]
  let K := ⌊(a.w-(a.t:ℝ))/a.r⌋₊
  have h₀ := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr htw) hr.le))
  have h₁ := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((a.w-(a.t:ℝ))/a.r))
  change (K:ℝ)*a.r ≤ a.w-a.t at h₀
  change a.w-a.t < ((K:ℝ)+1)*a.r at h₁
  have hm : (Window.width a K : ℝ) = (a.t:ℝ)+(a.r:ℝ)*K := by simp [Window.width]
  refine ⟨K,by linarith only [hm,h₀],by linarith only [hm,h₁],?_⟩
  exact_mod_cast (show (Window.width a K:ℝ) < a.n by linarith only [hm,h₀,hw,hn])

theorem G4_cut_mean_geometry (a : Window.Parameters) (hvalid : a.Valid)
    (hu : 0 ≤ a.u) (hW : 2 ≤ a.W) (K : ℕ)
    (hK : (Window.width a K : ℝ) ≤ a.w) (hK' : a.w < Window.width a K+a.r) :
    let m := Window.width a K
    let σ := Real.sqrt (a.p*(1-a.p))
    (a.w/2 ≤ m ∧ m ≤ a.w ∧ (m:ℝ) ≤ a.n/2) ∧
      ((a.p*m-(K:ℝ))^2 ≤ 8*a.Zsq*(σ*‖prefixVec a.n m‖)^2) := by
  intro m σ
  have hn : (0:ℝ) < a.n := by exact_mod_cast (show 0 < a.n by have := hvalid.2.1; have := hvalid.2.2; omega)
  have hr : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by have := hvalid.1; omega)
  have ht : (0:ℝ) < a.t := by exact_mod_cast (show 0 < a.t by have := hvalid.2.1; omega)
  have hu₀ : 0 ≤ (a.u:ℝ) := by exact_mod_cast hu
  have hwp := Window.width_parameters hvalid hu
  have hw := hwp.2.2.2.2.2.1
  have hweq := hwp.2.2.2.2.1
  have hlow : a.w/2 ≤ m := by
    have h := mul_le_mul_of_nonneg_left hW hr.le
    change a.r*2 ≤ a.w at h
    linarith
  have hm : (m:ℝ) ≤ a.n/2 := hK.trans hw
  have hmN : m ≤ a.n := by exact_mod_cast (show (m:ℝ) ≤ a.n by linarith)
  refine ⟨⟨hlow,hK,hm⟩,?_⟩
  have hmu : (a.u:ℝ)*m/a.n ≤ a.t := by
    calc
      _ ≤ (a.u:ℝ)*a.w/a.n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK hu₀) hn.le
      _ ≤ a.t := by
        let d : ℝ := (a.t:ℝ)+a.t+a.u
        have hd : 0 < d := by unfold d; linarith
        rw [hweq]
        change (a.u:ℝ)*((a.n:ℝ)*a.t/d)/a.n ≤ a.t
        rw [show (a.u:ℝ)*((a.n:ℝ)*a.t/d)/a.n = (a.u:ℝ)*a.t/d by
          field_simp [hn.ne',hd.ne']]
        exact (div_le_iff₀ hd).mpr (by unfold d; nlinarith only [sq_nonneg (a.t:ℝ)])
  have hmean : (a.r:ℝ)*(a.p*m-(K:ℝ)) = a.t+(a.u:ℝ)*m/a.n := by
    have hrate := (Window.rate_bound hvalid hu).2.2.2
    have hme : (m:ℝ) = (a.t:ℝ)+(a.r:ℝ)*K := by simp [m,Window.width]
    calc
      _ = ((a.r:ℝ)*a.p)*m-(a.r:ℝ)*K := by ring
      _ = _ := by rw [hrate,add_mul,one_mul,div_mul_eq_mul_div]; linarith only [hme]
  have hmean₀ : 0 ≤ a.p*m-(K:ℝ) := nonneg_of_mul_nonneg_right
    (by rw [hmean]; positivity) hr
  have hmean₁ : a.p*m-(K:ℝ) ≤ 2*a.t/a.r := (le_div_iff₀ hr).mpr (by linarith only [hmean,hmu])
  have hv : 0 < a.p*(1-a.p) := by
    have hp₀ : 0 < a.p := by
      have hrate := (Window.rate_bound hvalid hu).2.2.2
      exact pos_of_mul_pos_right (by rw [hrate]; positivity) hr.le
    have hp₁ : a.p < 1 := (div_lt_one hn).mpr (by exact_mod_cast (show a.d < a.n by
      have := hvalid.2.1; have := hvalid.2.2; omega))
    exact mul_pos hp₀ (sub_pos.mpr hp₁)
  have hnorm : a.w/4 ≤ ‖prefixVec a.n m‖^2 := by
    rw [← real_inner_self_eq_norm_sq,prefixVec_covariance (by exact_mod_cast hn) (Nat.le_refl m) hmN]
    have h : (m:ℝ)/a.n ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
    nlinarith only [hlow,mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (Nat.cast_nonneg (α := ℝ) m)]
  have heZ : (2*(a.t:ℝ)/a.r)^2 ≤ 8*a.Zsq*(σ^2*(a.w/4)) := by
    rw [show σ^2 = a.p*(1-a.p) from Real.sq_sqrt hv.le]
    unfold Window.Parameters.Zsq
    rw [hweq]
    have hden : 0 < (a.t:ℝ)+a.t+a.u := by linarith
    field_simp [hn.ne',hr.ne',hv.ne',hden.ne']
    have he : 8*((a.t:ℝ)+a.u)*a.p*(1-a.p)/(a.p*(1-a.p)) = 8*((a.t:ℝ)+a.u) := by
      rw [show 8*((a.t:ℝ)+a.u)*a.p*(1-a.p) = 8*((a.t:ℝ)+a.u)*(a.p*(1-a.p)) by ring,
        mul_div_cancel_right₀ _ hv.ne']
    rw [he]
    norm_num
    linarith only [hu₀]
  refine (pow_le_pow_left₀ hmean₀ hmean₁ _).trans (heZ.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (sq_nonneg σ))
    (mul_nonneg (by norm_num) (by
      unfold Window.Parameters.Zsq
      exact div_nonneg (by positivity) (by nlinarith only [mul_nonneg (mul_nonneg hn.le (sq_nonneg (a.r:ℝ))) hv.le])))

end Diffuse
