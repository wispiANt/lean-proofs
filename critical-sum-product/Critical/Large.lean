module
public import Critical.Unique
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology Real
namespace Critical

variable {r t : ℕ} {p c : Fin r → ℝ}

theorem gaussian_row_le (p c : Fin r → ℝ) (i) : gaussian p c ≤ normalMass (p i) (c i) := by
  unfold gaussian
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (Phi_mem _).1.le
    (prod_le_one₀ (fun _ _ => (Phi_mem _).1.le) (fun _ _ => (Phi_mem _).2.le))

theorem normal_cont (a : ℝ) : Continuous (normalMass a) :=
  Phi_cont.comp (continuous_id.div_const _)

theorem gaussian_cont (p : Fin r → ℝ) : Continuous (gaussian p) :=
  continuous_finsetProd _ fun i _ => (normal_cont _).comp (continuous_apply i)

theorem gaussian_subseq (hp : Parameters p) {v : ℕ → Fin r → ℝ}
    (hv : ∀ᶠ n in atTop, ∑ i, v n i ≤ 0)
    (h : Tendsto (fun n => gaussian p (v n)) atTop (𝓝 (G p))) :
    ∃ c, (∑ i, c i) = 0 ∧ gaussian p c = G p ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (v ∘ f) atTop (𝓝 c) := by
  have hG : G p / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    obtain ⟨n,hn⟩ := (h.eventually (lt_mem_nhds (half_lt_self (G_pos p)))).exists
    let j : Fin r := ⟨0,by have := hp.rows; omega⟩
    exact ⟨half_pos (G_pos p),hn.trans ((gaussian_row_le p (v n) j).trans_lt (Phi_mem _).2)⟩
  let a := quant p (fun _ => G p/2)
  let b := fun i => -(∑ j ∈ univ.erase i, a j)
  have e : ∀ᶠ n in atTop, v n ∈ Set.Icc a b := by
    filter_upwards [hv,h.eventually (lt_mem_nhds (half_lt_self (G_pos p)))] with n s l
    have ha : a ≤ v n := by
      intro i
      apply (normal_strict hp i).le_iff_le.mp
      exact (normal_quant hp (x := fun _ => G p/2) (fun _ => hG) i).le.trans
        (l.le.trans (gaussian_row_le p (v n) i))
    refine ⟨ha,fun i => ?_⟩
    rw [← add_sum_erase _ _ (mem_univ i)] at s
    unfold b
    linarith [sum_le_sum (s := univ.erase i) (fun j _ => ha j)]
  obtain ⟨c,_,f,hf,hc⟩ := isCompact_Icc.tendsto_subseq' e.frequently
  have gc : gaussian p c = G p :=
    tendsto_nhds_unique (((gaussian_cont p).tendsto c).comp hc) (h.comp hf.tendsto_atTop)
  have s : ∑ i, c i ≤ 0 := le_of_tendsto
    (tendsto_finsetSum univ fun i _ => (tendsto_pi_nhds.mp hc i))
    (hf.tendsto_atTop.eventually hv)
  exact ⟨c,s.eq_or_lt.resolve_right (fun l => (gaussian_lt hp l).ne gc),gc,f,hf,hc⟩

theorem near (hp : Parameters p) (ht : r ≤ t) {n : ℕ → ℕ}
    {F : ∀ j, Fin r → Family (n j)} (u : ∀ j, t ≤ n j ∧ Cross t (F j))
    (h : Tendsto (fun j => score p (F j)) atTop (𝓝 (G p))) :
    ∃ c, (∑ i, c i) = 0 ∧ gaussian p c = G p ∧
      ∀ i, Tendsto (fun j => μ (p i) (F j i)) atTop (𝓝 (normalMass (p i) (c i))) := by
  let x := fun j i => μ (p i) (F j i)
  let v := fun j => quant p (x j)
  have P : ∀ᶠ j in atTop, Profile p t (x j) :=
    (h.eventually (lt_mem_nhds (G_pos p))).mono fun j hj =>
      profile_of_cross hp ht (u j).1 (u j).2 hj
  have hv : ∀ᶠ n in atTop, ∑ i, v n i ≤ 0 := P.mono fun _ g => g.nonpos hp
  have g : Tendsto (fun n => gaussian p (v n)) atTop (𝓝 (G p)) := by
    apply h.congr'
    filter_upwards [P] with j hj
    unfold gaussian
    exact prod_congr rfl fun i _ => (normal_quant hp hj.interior i).symm
  obtain ⟨c,hc,gc,_⟩ := gaussian_subseq hp hv g
  have vc : Tendsto v atTop (𝓝 c) := by
    apply tendsto_of_subseq_tendsto
    intro f hf
    obtain ⟨d,hd,gd,k,_,hk⟩ := gaussian_subseq hp (v := v ∘ f) (hf.eventually hv) (g.comp hf)
    rw [gaussian_unique hp hd hc gd gc] at hk
    exact ⟨k,hk⟩
  refine ⟨c,hc,gc,fun i => ?_⟩
  apply (((normal_cont (p i)).tendsto _).comp (tendsto_pi_nhds.mp vc i)).congr'
  exact P.mono fun j hj => normal_quant hp hj.interior i

theorem large : Large := by
  intro r t p hp ht
  have e := M_eq_G hp ht
  have h := Mn_limit hp t
  rw [e] at h
  refine ⟨e,h,fun _ hn => Mn_lt_G hp ht hn,?_,?_⟩
  · intro n hn F u pos
    have P := profile_of_cross hp ht hn u pos
    exact ⟨P.interior,P.strict hp ht⟩
  choose F u g using fun j => Mn_realized hp t (j+t)
  have l := h.comp (tendsto_add_atTop_nat t)
  obtain ⟨c,hc,gc,_⟩ := near hp ht (F := F) (fun j => ⟨Nat.le_add_left _ _,u j⟩)
    (l.congr' (Eventually.of_forall fun j => (g j).symm))
  refine ⟨c,hc,gc,fun d hd gd => gaussian_unique hp hd hc gd gc,?_,rounded_exists hp hc t,?_⟩
  · intro n U hu hU
    obtain ⟨d,hd,gd,a⟩ := near hp ht (F := U) hu hU
    rwa [gaussian_unique hp hd hc gd gc] at a
  intro a ha
  rw [← gc]
  exact rounded_limit hp ha
end Critical
