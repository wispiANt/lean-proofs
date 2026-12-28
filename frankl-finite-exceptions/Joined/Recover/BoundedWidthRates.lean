module

public import Joined.Recover.BoundedWidthBenchmark

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

theorem bounded_width_rate_geometry (s : Sequence) (hs : s.Base) :
    (∀ i, let a := s.params i
      0 < (a.n : ℝ) ∧ 0 ≤ (a.r : ℝ)/a.n ∧ (a.r : ℝ)/a.n ≤ 100*a.θ ∧
      0 ≤ (a.t : ℝ)/a.n ∧ (a.t : ℝ)/a.n ≤ a.θ ∧
      1 ≤ (a.r : ℝ)*a.p ∧ (a.r : ℝ)*a.p ≤ 1+a.θ) := by
  intro i
  let a := s.params i
  obtain ⟨ha,hrₜ,hu,hPop,_,_,_⟩ := hs.1 i
  have ht : 1 ≤ a.t := ha.2.1
  have htd : a.t+a.d ≤ a.n := ha.2.2
  have hnt : a.t ≤ a.n := (Nat.le_add_right _ _).trans htd
  have hn : (0 : ℝ) < a.n := by exact_mod_cast (ht.trans hnt |>.trans_lt' (by decide : 0 < 1))
  have hn₀ : 0 < a.N₀ := by
    change 2*a.d+a.r-3 < a.N₀ at hPop
    omega
  have hn₀' : (0 : ℝ) < a.N₀ := by exact_mod_cast hn₀
  have hnN : (a.N₀ : ℝ) ≤ a.n := by exact_mod_cast Nat.sub_le a.n a.t
  have hu' : (0 : ℝ) ≤ a.u := by exact_mod_cast hu
  have ht' : (0 : ℝ) < a.t := by exact_mod_cast ht
  have hθ (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ (a.t : ℝ)+a.u) :
      x/(a.n : ℝ) ≤ a.θ :=
    (div_le_div_of_nonneg_right hxt hn.le).trans
      (div_le_div_of_nonneg_left (add_nonneg ht'.le hu') hn₀' hnN)
  have hR : (a.r : ℝ) ≤ 100*a.t := by exact_mod_cast hrₜ
  have hrN := div_le_div_of_nonneg_right hR hn.le
  have htθ := hθ a.t ht'.le (le_add_of_nonneg_right hu')
  have huθ := hθ a.u hu' (le_add_of_nonneg_left ht'.le)
  have hp : (a.r : ℝ)*a.p=1+(a.u : ℝ)/a.n := by
    rw [Parameters.p,Parameters.u]
    push_cast
    field_simp [hn.ne'] <;> ring
  rw [mul_div_assoc] at hrN
  exact ⟨hn,by positivity,hrN.trans (mul_le_mul_of_nonneg_left htθ (by norm_num)),by positivity,htθ,
    by rw [hp]; exact le_add_of_nonneg_right (div_nonneg hu' hn.le),
    by rw [hp]; exact add_le_add_right huθ _⟩

theorem bounded_width_rates (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) (K : ℕ) :
    Tendsto (fun i => ((s.params i).n : ℝ)) atTop atTop ∧
    Tendsto (fun i => ((s.params i).d : ℝ)) atTop atTop ∧
    Tendsto (fun i => (width (s.params i) K : ℝ)) atTop atTop ∧
    Tendsto (fun i => (s.params i).p) atTop (𝓝 0) ∧
    Tendsto (fun i => (width (s.params i) K : ℝ)/(s.params i).n) atTop (𝓝 0) ∧
    Tendsto (fun i => (width (s.params i) K : ℝ)*(s.params i).d/(s.params i).n)
      atTop (𝓝 (lam₀+K)) := by
  let a := s.params
  have hG := bounded_width_rate_geometry s hs
  have hrReal : Tendsto (fun i => ((a i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  have htReal : Tendsto (fun i => ((a i).t : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hrReal.atTop_div_const (by norm_num : (0 : ℝ) < 100))
    exact Eventually.of_forall fun i => (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr (by
      change ((a i).r : ℝ) ≤ ((a i).t : ℝ)*100
      rw [mul_comm]
      exact_mod_cast (hs.1 i).2.1)
  have hN : Tendsto (fun i => ((a i).n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun i => by
      change ((a i).t : ℝ) ≤ ((a i).n : ℝ)
      exact_mod_cast (Nat.le_add_right _ _).trans (hs.1 i).1.2.2) htReal
  have hm : Tendsto (fun i => (width (a i) K : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun i => by
      change ((a i).t : ℝ) ≤ (width (a i) K : ℝ)
      exact_mod_cast (Nat.le_add_right (a i).t ((a i).r*K))) htReal
  have htN : Tendsto (fun i => ((a i).t : ℝ)/(a i).n) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hG i).2.2.2.1) (fun i => (hG i).2.2.2.2.1) hs.2.2
  have hrN : Tendsto (fun i => ((a i).r : ℝ)/(a i).n) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hG i).2.1) (fun i => (hG i).2.2.1)
      (by simpa using hs.2.2.const_mul (100 : ℝ))
  have hRp : Tendsto (fun i => ((a i).r : ℝ)*(a i).p) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hs.2.2)
      (fun i => (hG i).2.2.2.2.2.1) (fun i => (hG i).2.2.2.2.2.2)
  have hD : Tendsto (fun i => ((a i).d : ℝ)) atTop atTop := by
    have h := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hrN,Eventually.of_forall fun i => by
        have hr : (0 : ℝ) < (a i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
        exact div_pos hr (hG i).1⟩)
    apply tendsto_atTop_mono' atTop _ h
    exact Eventually.of_forall fun i => by
      simp only [Function.comp_apply,inv_div]
      have hr : (0 : ℝ) < (a i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
      rw [div_le_iff₀ hr]
      have hx := (hG i).2.2.2.2.2.1
      unfold Parameters.p at hx
      rw [← mul_div_assoc,le_div_iff₀ (hG i).1,one_mul] at hx
      linarith only [hx]
  have hp : Tendsto (fun i => (a i).p) atTop (𝓝 0) := by
    refine (hRp.div_atTop hrReal).congr ?_
    intro i
    have hr : (0 : ℝ) < (a i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    exact mul_div_cancel_left₀ _ hr.ne'
  have hmN : Tendsto (fun i => (width (a i) K : ℝ)/(a i).n) atTop (𝓝 0) := by
    have h := htN.add (hrN.mul_const (K : ℝ))
    have he (i : ℕ) : (width (a i) K : ℝ)/(a i).n =
        ((a i).t : ℝ)/(a i).n+((a i).r : ℝ)/(a i).n*K := by
      simp only [width,Nat.cast_add,Nat.cast_mul]
      ring
    simpa only [he,zero_mul,add_zero] using h
  refine ⟨hN,hD,hm,hp,hmN,?_⟩
  have h := (hCase.2.add_const (K : ℝ)).mul hRp
  have he (i : ℕ) : ((a i).lam+K)*(((a i).r : ℝ)*(a i).p) =
      (width (a i) K : ℝ)*(a i).d/(a i).n := by
    have hr : (0 : ℝ) < (a i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    simp only [width,Nat.cast_add,Nat.cast_mul,Parameters.p,Parameters.lam]
    field_simp [hr.ne',(hG i).1.ne'] <;> ring
  simpa only [mul_one] using h.congr he

end Window.Recover
