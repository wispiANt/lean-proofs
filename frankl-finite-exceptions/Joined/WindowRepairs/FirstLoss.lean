module

public import Joined.WindowRepairs.FirstLemma
public import Joined.WindowRepairs.NodeLoss

@[expose] public section

/-! (18.2): the loss at a first group, with `a_q → 0`. -/

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge Window.Location
open scoped BigOperators Topology

/-- The exchanges allowed at a group of `m` rows, `⌊jm/q⌋` with `j = ⌊εq/4⌋`. -/
noncomputable def allowed (ε : ℝ) (q m : ℕ) : ℕ := ⌊ε*q/4⌋₊*m/q

/-- A node with `m` rows in the pool, in the labels of the pool law. `K` is the number of
pairs and `I`, `O` index the other labels inside and outside the pool. -/
structure Node (N d m K : ℕ) (I O : Type*) [Fintype I] (γ : ℝ) : Prop where
  ordered : Nonempty (PoolPositions K I O ≃ Fin N)
  size : K+Fintype.card I = m*d
  cap : ⌊γ*m*d+γ*m*d⌋₊ ≤ K

/-- The size of the loss at a first group. -/
noncomputable def firstLoss (ε δ C₀ : ℝ) (h q : ℕ) : ℝ :=
  2*Real.exp (2*C₀^2*(q+1))*((1+h.factorial)*(Real.exp (1+8*(q+1))*(8*(q+1)*Real.pi)))*
    (576000*(q+1)^5/(δ^3*q^⌊ε*q/4⌋₊))

theorem firstLoss_tendsto {ε δ : ℝ} (C₀ : ℝ) (h : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (firstLoss ε δ C₀ h) atTop (𝓝 0) := by
  let B : ℝ := 2*C₀^2+9
  let A : ℝ := 2*(1+h.factorial)*(8*Real.pi)*576000*720*Real.exp 1/δ^3
  have hB : 0 < B := by positivity
  have hA : 0 < A := by positivity
  have hlog : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun q : ℕ => A*Real.exp (B-(q:ℝ))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun q : ℕ => B-(q:ℝ)) atTop atBot :=
      by
      simp only [sub_eq_add_neg]
      exact tendsto_atBot_add_const_left _ _
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using (Real.tendsto_exp_atBot.comp h₁).const_mul A
  refine squeeze_zero' (Eventually.of_forall fun q => by unfold firstLoss; positivity) ?_ hlim
  filter_upwards [hlog.eventually_ge_atTop (8*(B+1)/ε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8/ε),eventually_ge_atTop 1] with q h₁ h₂ h₃
  have hq : (1:ℝ) ≤ q := by exact_mod_cast h₃
  have hq₀ : (0:ℝ) < q := by linarith
  rw [div_le_iff₀ hε] at h₁ h₂
  have h₄ : Real.exp ((B+1)*q) ≤ (q:ℝ)^⌊ε*q/4⌋₊ := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hq₀,Real.exp_le_exp]
    have h₅ : ε*q/8 ≤ (⌊ε*q/4⌋₊:ℝ) := by
      have := Nat.lt_floor_add_one (ε*q/4); linarith
    have h₆ : 0 ≤ Real.log q := Real.log_nonneg hq
    calc
      (B+1)*q = 8*(B+1)*(q/8) := by ring
      _ ≤ Real.log q*ε*(q/8) := by gcongr
      _ = Real.log q*(ε*q/8) := by ring
      _ ≤ _ := by gcongr
  have h₇ : ((q:ℝ)+1)^6 ≤ 720*Real.exp (q+1) := by
    have := Real.pow_div_factorial_le_exp ((q:ℝ)+1) (by positivity) 6
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this ⊢; linarith
  unfold firstLoss
  calc
    _ = 2*(1+h.factorial)*(8*Real.pi)*576000/δ^3*
        (Real.exp (2*C₀^2*(q+1))*Real.exp (1+8*(q+1)))*((q:ℝ)+1)^6/(q:ℝ)^⌊ε*q/4⌋₊ := by
      field_simp
    _ ≤ 2*(1+h.factorial)*(8*Real.pi)*576000/δ^3*
        (Real.exp (2*C₀^2*(q+1))*Real.exp (1+8*(q+1)))*(720*Real.exp (q+1))/
          Real.exp ((B+1)*q) := by gcongr
    _ = A*Real.exp (B-(q:ℝ)) := by
      have h₈ : Real.exp (2*C₀^2*(q+1))*Real.exp (1+8*(q+1))*Real.exp (q+1) =
          Real.exp 1*Real.exp (B-q)*Real.exp ((B+1)*q) := by
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
        congr 1; simp only [B]; ring
      rw [div_eq_iff (Real.exp_pos _).ne']
      simp only [A]
      linear_combination (2*(1+h.factorial)*(8*Real.pi)*576000/δ^3*720)*h₈

theorem node_data {s : HomogeneousSequence} {i m K : ℕ} {I O : Type*} [Fintype I] {γ : ℝ}
    (hi : Good s i) (hm : 5*m ≤ 3*s.r i) (hn : Node (s.N i) (s.d i) m K I O γ) :
    PoolData K I O (s.coeff i) (γ*m*s.d i) (s.d i) m (s.tau i) := by
  have hS := scores_of_good hi
  refine ⟨hn.ordered,hn.cap,by rw [hn.size]; push_cast; ring,by exact_mod_cast hi.d_pos,hS.zero,
    hS.norm,hS.bound,?_⟩
  rw [hn.size]
  have : 5*(m*s.d i) ≤ 3*s.N i := by
    calc
      5*(m*s.d i) = 5*m*s.d i := by ring
      _ ≤ 3*s.r i*s.d i := Nat.mul_le_mul_right _ hm
      _ = _ := by unfold HomogeneousSequence.N; ring
  exact_mod_cast this

/-- **(18.2)**, the consequence of Lemma 18.5 at a first group of `q` or `q+1` rows: loss of the
mean and of the `h`-th moment at most `a_qξ+o(ξ)` with `a_q → 0`. -/
theorem first_group_loss {ε δ C₀ R γ : ℝ} (h : ℕ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hC₀ : 0 < C₀) (hR : 0 ≤ R) (hγ : 0 < γ) (hγ₁ : γ ≤ 1/5) {q m : ℕ} (hq : 2 ≤ q)
    (hq₁ : 4 ≤ ε*q) (hm : m = q ∨ m = q+1) {s : HomogeneousSequence} (hs : s.Valid ε)
    {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ i in atTop, ∀ {K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I]
      [Fintype O] [DecidableEq I] [DecidableEq O], Node (s.N i) (s.d i) m K I O γ →
      nodeLoss K I O (s.coeff i) (γ*m*s.d i) (s.d i) (R*√(Real.log (1/s.tau i))) h
        (fun U => (δ/2 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*m) ∧
          ¬Repairable (support s i) (s.d i) m U (allowed ε q m)) ≤
        (firstLoss ε δ C₀ h q+κ)*s.xi i := by
  have hqm : q ≤ m := by omega
  have hq₀ : 0 < q := by omega
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hmr : (q:ℝ) ≤ m := by exact_mod_cast hqm
  have hmr₁ : (m:ℝ) ≤ q+1 := by exact_mod_cast (by omega : m ≤ q+1)
  have hm₁ : (1:ℝ) ≤ m := hqr.trans hmr
  set j := ⌊ε*q/4⌋₊ with hj
  have hj₀ : 0 < j := Nat.floor_pos.mpr (by linarith)
  have hjJ : j ≤ allowed ε q m := by
    unfold allowed; rw [Nat.le_div_iff_mul_le hq₀]; exact Nat.mul_le_mul_left _ hqm
  obtain ⟨B,hB,hnode⟩ := node_loss_bound.{u₁,u₂} m R γ C₀ h hm₁ hR hγ hγ₁
  set F := 2*Real.exp (2*C₀^2*m)*gauss m h 0 with hF
  have hg : 0 ≤ F := by have := gauss_nonneg m h 0; positivity
  let κ' := κ/(2*(F+1))
  have hκ' : 0 < κ' := by positivity
  have hF' : F*κ' ≤ κ/2 := by
    simp only [κ']; rw [mul_div_assoc',div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have ht : Tendsto s.tau atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs.2.2.2.1,by
      filter_upwards [eventually_good hs] with i hi using (scores_of_good hi).tau_pos⟩
  have hBt : ∀ᶠ i in atTop, B*s.tau i ≤ κ/2 := by
    have := hs.2.2.2.1.const_mul B
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  filter_upwards [first_group_pools hδ hδ₁ hC₀ hκ' (by omega : 2 ≤ m) hj₀ hjJ hs,
    ht.eventually hnode,eventually_good hs,hs.1.eventually_ge_atTop (2*m),hBt]
    with i h₁ h₂ hi hr h₃
  intro K I O _ _ _ _ hn
  have hτ := (scores_of_good hi).tau_pos
  have hξ := tau_le_xi (s := s) (i := i)
  have h₄ := h₂ (s.coeff i) _ _ (node_data hi (by omega) hn) rfl
    (fun U => (δ/2 ≤ score (s.coeff i) U ∧ score (s.coeff i) U ≤ C₀*m) ∧
      ¬Repairable (support s i) (s.d i) m U (allowed ε q m))
    (fun U hU => ⟨by linarith [hU.1.1],hU.1.2⟩)
  rw [hn.size] at h₄
  refine h₄.trans ?_
  have h₅ : F*(576000*m^5/(δ^3*m^j)) ≤ firstLoss ε δ C₀ h q := by
    unfold firstLoss
    have hg₁ := gauss_le hm₁ h
    have hF₁ : F ≤ 2*Real.exp (2*C₀^2*(q+1))*((1+h.factorial)*(Real.exp (1+8*(q+1))*
        (8*(q+1)*Real.pi))) := by
      refine mul_le_mul ?_ (hg₁.trans ?_) (gauss_nonneg _ _ _) (by positivity)
      · gcongr
      · gcongr
    refine mul_le_mul hF₁ ?_ (by positivity) (by positivity)
    gcongr
  have hξ₀ : 0 ≤ s.xi i := hτ.le.trans hξ
  calc
    _ ≤ F*((576000*m^5/(δ^3*m^j)+κ')*s.xi i)+B*s.tau i^2 := by
      have := mul_le_mul_of_nonneg_left h₁ hg; linarith
    _ = (F*(576000*m^5/(δ^3*m^j))+F*κ')*s.xi i+B*s.tau i*s.tau i := by ring
    _ ≤ (firstLoss ε δ C₀ h q+κ/2)*s.xi i+κ/2*s.xi i := by gcongr
    _ = _ := by ring

end WindowRepairs
