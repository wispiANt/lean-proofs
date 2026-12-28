module

public import FlatEarly

@[expose] public section

open Set TwoColours MeasureTheory
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {C : Clock r} {D : Rates} {a b v : ℝ}

lemma density_flat {c : ℝ} (j : ℕ) (p : ℝ) (hy : 0 < y C a v) (hv : v < 1)
    (dh : D.dh v = 0) (de : -(1-v)*D.dη v = 1-eta C v)
    (dy : -(1-v)*D.dY v = c*potential r b D.H v) (hA : 0 ≤ ratio C D a b v) :
    rate C D b j p v = y C a v / (1-v) * (ratio C D a b v *
      max 0 ((1-eta C v)*eta C v^j*(1-eta C v)^(r-1-j-1) +
        c*primitive (r-1) j (eta C v))) := by
  have hY : potential r b D.H v = ratio C D a b v * y C a v :=
    (div_mul_cancel₀ _ hy.ne').symm
  have hd : -(1-v)*D.dY v = (ratio C D a b v*c)*y C a v := by rw [dy,hY]; ring
  rw [rate,Rates.extra,refusal,dh,mul_zero,mul_zero,zero_mul,add_zero,Rates.density,
    ordinary_eq _ _ _ _ _ _ _ hy (sub_pos.mpr hv) hY hd (dh := 0) (by simpa using de),
    mul_max_of_nonneg _ _ hA,mul_zero,sub_zero]
  ring_nf

lemma scale_flat {d : ℕ} (hd : d ≤ r-1) (ha : 0 < a) (hv : v ∈ Ioo (0:ℝ) 1)
    {m : ℝ} (hm : 0 < m) (x : ℝ) :
    2^r * C.h v^(r-1-d) * (y C a v/(1-v)*x) =
    2^r*a^r * (v/(C.h v^d*(1-v)*m)*x) * (C.β v*m/v) := by
  have hh := C.hpos (Ioo_subset_Icc_self hv)
  have ht := (C.budget _ hv).1
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  have he : C.h v^(r-1) = C.h v^d * C.h v^(r-1-d) := by rw [← pow_add,Nat.add_sub_of_le hd]
  rw [Clock.β,C.scale _ hv,y,div_pow,he]
  field_simp

theorem below {d i : ℕ} (hd : 1 ≤ d) (hi : d+i ≤ r-1) (ha : 0 < a)
    {c m L u : ℝ} (p : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) (hL : 32 ≤ L) (heq : L^2 = r)
    (hE : C.h v ≤ 67/100) (hc : 0 ≤ c) (hc' : c*eta C v ≤ 9/10)
    (hm : (r:ℝ)/2 ≤ m) (hu : 0 ≤ u) (hx : r*eta C v ≤ u+1/L)
    (dh : D.dh v = 0) (de : -(1-v)*D.dη v = 1-eta C v)
    (dy : -(1-v)*D.dY v = c*potential r b D.H v)
    (hA : 0 ≤ ratio C D a b v) (hA' : ratio C D a b v ≤ 2*Real.exp (-u/4)) :
    mult r d i * charge C d (rate C D b (d+i-1)) p v ≤
      2^r*a^r * earlyCap r L i * (C.β v*m/v) := by
  have hr : 1 ≤ r := by omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm' : 0 < m := by linarith
  have hp := hv.1
  have hq := sub_pos.mpr hv.2
  have hh := C.hpos (Ioo_subset_Icc_self hv)
  have ht := (C.budget _ hv).1
  have hy : 0 < y C a v := by unfold y; positivity
  have hb : 0 < C.β v := one_div_pos.mpr (C.bpos hv)
  have he := C.above _ hv
  have hz : eta C v ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr he) hq.le,(div_le_iff₀ hq).mpr (by linarith)⟩
  let W := v/(C.h v^d*(1-v)*m)
  have hw : 0 ≤ W := by unfold W; positivity
  have pref := prefactor hd hr hp he hE rfl hc hc' hm hx hu hL
  have hz2 : eta C v ≤ 67/100 := by
    rw [eta,div_le_iff₀ hq]; linarith
  have hk := flat_weighted hd hi hz hc hA' hA hx hu hL heq hz2 hw pref
  rw [charge,density_flat _ p hy hv.2 dh de dy hA,scale_flat (by omega) ha hv hm']
  rcases le_total ((1-eta C v)*eta C v^(d+i-1)*(1-eta C v)^(r-1-(d+i-1)-1) +
      c*primitive (r-1) (d+i-1) (eta C v)) 0 with hs|hs
  · rw [max_eq_left hs,mul_zero,mul_zero,mul_zero,zero_mul,mul_zero]
    have : 0 < L := by linarith
    unfold earlyCap
    split_ifs <;> positivity
  rw [max_eq_right hs]
  unfold W at hk
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 2^r*a^r))
    (by positivity : 0 ≤ C.β v*m/v))

end AllColours.Large
