module

public import Joined.WindowRepairs.FirstGroup
public import Joined.WindowRepairs.Sequence
public import Joined.WindowRepairs.WindowConstants

@[expose] public section

/-! Lemma 18.5 along a sequence. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous Window.Location
open scoped BigOperators Topology

theorem small_terms {ξ : ℕ → ℝ} (hξ : Tendsto ξ atTop (𝓝 0)) (a b e : ℝ) {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') :
    Tendsto (fun i => a*ξ i^c+b*ξ i^c'+e*ξ i) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun i => ξ i^c) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hc.ne'] using hξ.rpow_const (Or.inr hc.le)
  have h₂ : Tendsto (fun i => ξ i^c') atTop (𝓝 0) := by
    simpa [Real.zero_rpow hc'.ne'] using hξ.rpow_const (Or.inr hc'.le)
  simpa using ((h₁.const_mul a).add (h₂.const_mul b)).add (hξ.const_mul e)

set_option maxHeartbeats 1000000 in
/-- Lemma 18.5 at a group of fixed size `m`: `J ≥ j` exchanges are allowed. -/
theorem first_group_pools {ε δ C₀ κ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC₀ : 0 < C₀) (hκ : 0 < κ)
    {m j J : ℕ} (hm : 2 ≤ m) (hj : 0 < j) (hjJ : j ≤ J) {s : HomogeneousSequence}
    (hs : s.Valid ε) : ∀ᶠ i in atTop,
    rowAvg (m*s.d i) univ (fun U : Row (s.N i) => ind ((δ/2 ≤ score (s.coeff i) U ∧
      score (s.coeff i) U ≤ C₀*m) ∧ ¬Repairable (support s i) (s.d i) m U J)) ≤
      (576000*m^5/(δ^3*m^j)+κ)*s.xi i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨B,c,k₀,hB,hc,hmain⟩ := first_pool_mean j hj
  set M : ℝ := ((k+2:ℕ):ℝ) with hM
  have hMk : M = k+2 := by rw [hM]; push_cast; ring
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hM₂ : 2 ≤ M := by linarith
  have hM₀ : 0 < M := by linarith
  let w : ℝ := δ/(10*M)
  have hw : 0 < w := by positivity
  have hwM : 10*w*M = δ := by simp only [w]; field_simp
  have hw₁ : w ≤ 1/20 := by nlinarith
  let β₁ : ℝ := 1/(16*M)
  let β : ℝ := β₁/(2*M)
  have hβ₁ : 0 < β₁ := by positivity
  have hβ : 0 < β := by positivity
  have hβ₁' : β₁ ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hββ : 2*M*β = β₁ := by simp only [β]; field_simp
  have hβ' : β ≤ 1 := by nlinarith
  let R : ℝ := 144*(k+2)^3/w^2
  let L₀ : ℝ := (w/4)^(k+1)
  have hR : 0 < R := by positivity
  have hL₀ : 0 < L₀ := by positivity
  let P : ℝ := ((k+2).choose 2:ℕ)
  let g (x : ℝ) : ℝ := 4*R*B*(1/w)^(1+c)*x^c+2/L₀*(P*(2*((1/w)^(3/4:ℝ)*(1/w)^(1/2:ℝ))))*x^(1/4:ℝ)+
    (2/L₀*(M*(2*(16/β^2)))+2*(16/β^2))*x
  have hg : Tendsto (fun i => g (s.xi i)) atTop (𝓝 0) :=
    small_terms (xi_tendsto hs) _ _ _ hc (by norm_num)
  have hτ₀ : 0 < min (w/(3840*M)) (w/(2*j)) := by
    have : (0:ℝ) < j := by exact_mod_cast hj
    positivity
  filter_upwards [eventually_good hs,hg.eventually_le_const hκ,
    hs.2.2.2.1.eventually_le_const hτ₀,(xi_tendsto hs).eventually_le_const hw,
    hs.1.eventually_ge_atTop 5,hs.1.eventually_ge_atTop (k+2),
    hs.2.1.eventually_ge_atTop k₀,hs.2.1.eventually_ge_atTop ⌈(2*(C₀+2))^2/β₁⌉₊,
    eventually_card hs 18432,eventually_card hs ⌈2/β⌉₊] with i hi hgi hτ hξw hr₅ hr hd₀ hd hN₀ hN
  have hS := scores_of_good hi
  have hτ₁ := hS.tau_pos
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hτa : 3840*s.tau i*M ≤ w := by
    have := hτ.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hτb : 2*j*s.tau i ≤ w := by
    have := hτ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨hK₁,hK₂,hK₃,hK₄⟩ := window_ratio (k := k) hw (by rw [← hM,hwM]; exact hδ₁) hτ₁.le hτa
  rw [← hM] at hK₁ hK₂ hK₃ hK₄
  have hsm : Small (s.coeff i) (s.d i) (k+2) β β₁ (s.tau i) C₀ w := by
    refine ⟨hβ.le,hββ.le,hβ₁',?_,hC₀.le,hS.bound,hw,by linarith⟩
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hd)
    rw [div_le_iff₀ hβ₁] at this; linarith
  have hNβ : 2 ≤ β*s.N i := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hN)
    rw [div_le_iff₀ hβ] at this; linarith
  have h := hmain (J := J) (support s i) hS hsm hd₀ hN₀ hr₅ hr
    hβ hβ' hNβ (lt_of_lt_of_le (by positivity) hK₁) hK₂ hτb hjJ
  dsimp only at h
  rw [← hM] at h
  have h5 : 5*w*M = δ/2 := by linarith
  rw [h5] at h
  refine h.trans ?_
  set ρ := dens (s.d i) (failing (support s i) (s.coeff i) (s.d i) w)
  set ξ := s.xi i
  have hξ₀ : 0 < ξ := xi_pos hi
  have hρ₀ : 0 ≤ ρ := rowAvg_nonneg fun _ _ _ => ind_nonneg _
  have hρ : ρ ≤ 1/w*ξ := by
    refine (failing_dens hi hw (by linarith)).trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right discrepancy_le_xi hw.le
  have hpow (a : ℝ) (ha : 0 ≤ a) : ρ^a ≤ (1/w)^a*ξ^a := by
    rw [← Real.mul_rpow (by positivity) hξ₀.le]
    exact Real.rpow_le_rpow hρ₀ hρ ha
  have hL : 2/(Km β₁ (s.tau i) w)^(k+1) ≤ 2/L₀ :=
    div_le_div_of_nonneg_left two_pos.le hL₀ hK₃
  have hexp (y : ℝ) (hy : 1 ≤ y) :
      Real.exp (-(β^2/16*(y/(s.tau i)^2))) ≤ 16/β^2*ξ*ξ := by
    have hτξ : s.tau i ≤ ξ := tau_le_xi
    calc
      _ ≤ 1/(β^2/16*(y/(s.tau i)^2)) := exp_neg_le (by positivity)
      _ = 16/β^2*(s.tau i*s.tau i)/y := by field_simp
      _ ≤ 16/β^2*(s.tau i*s.tau i) := div_le_self (by positivity) hy
      _ ≤ 16/β^2*(ξ*ξ) := by gcongr
      _ = _ := by ring
  have t₁ : 4*(((k+2)*((Kp β₁ (s.tau i) w)^k*√(k+1))/(Km β₁ (s.tau i) w)^(k+1))^2)*
      (B*ρ^(1+c)+((1:ℝ)/M)^(j+1)*ρ) ≤
      4*R*(B*((1/w)^(1+c)*(ξ*ξ^c))+((1:ℝ)/M)^(j+1)*(1/w*ξ)) := by
    have h₁ := hpow (1+c) (by positivity)
    rw [Real.rpow_add hξ₀,Real.rpow_one] at h₁
    gcongr
  have t₂ : 2/(Km β₁ (s.tau i) w)^(k+1)*(P*(2*ρ^(3/4:ℝ)*ρ^(1/2:ℝ))+
      M*(2*Real.exp (-(β^2/16*(1/(s.tau i)^2))))) ≤
      2/L₀*(P*(2*((1/w)^(3/4:ℝ)*(1/w)^(1/2:ℝ)*(ξ*ξ^(1/4:ℝ))))+M*(2*(16/β^2*ξ*ξ))) := by
    have h₁ := mul_le_mul (hpow (3/4) (by norm_num)) (hpow (1/2) (by norm_num))
      (Real.rpow_nonneg hρ₀ _) (by positivity)
    have h₂ : ξ^(3/4:ℝ)*ξ^(1/2:ℝ) = ξ*ξ^(1/4:ℝ) := by
      rw [← Real.rpow_add hξ₀,← Real.rpow_one_add' hξ₀.le (by norm_num)]; norm_num
    have h₃ : ρ^(3/4:ℝ)*ρ^(1/2:ℝ) ≤ (1/w)^(3/4:ℝ)*(1/w)^(1/2:ℝ)*(ξ*ξ^(1/4:ℝ)) := by
      rw [← h₂]; exact h₁.trans_eq (by ring)
    have h₄ := hexp 1 le_rfl
    have hP : 0 ≤ P := Nat.cast_nonneg _
    refine mul_le_mul hL (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hP)
      (by gcongr)) (by positivity) (by positivity)
  have t₃ := mul_le_mul_of_nonneg_left (hexp M (by linarith)) two_pos.le
  refine (add_le_add (add_le_add t₁ t₂) t₃).trans ?_
  have hmainterm : 4*R*(((1:ℝ)/M)^(j+1)*(1/w)) = 576000*M^5/(δ^3*M^j) := by
    have hwe : w = δ/(10*M) := rfl
    simp only [R]
    rw [← hMk,hwe,one_div_pow,pow_succ]; field_simp; ring
  calc
    _ = 4*R*(((1:ℝ)/M)^(j+1)*(1/w))*ξ+g ξ*ξ := by simp only [g]; ring
    _ ≤ 576000*M^5/(δ^3*M^j)*ξ+κ*ξ := by
      rw [hmainterm]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hgi hξ₀.le)
    _ = _ := by ring

end WindowRepairs
