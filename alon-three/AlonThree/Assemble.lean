module

public import AlonThree.FixSchedule
public import AlonThree.Physical
public import AlonThree.Uniform

@[expose] public section

/-! # The descent and the recursive construction -/

namespace AlonThree.Plan
open Stage Descent Finset
open scoped Classical

theorem list_count {b v τ D loss : ℕ} {X : Type} [Fintype X] {col : X → Fin 3}
    (u : Setup b v τ X col D loss) :
    (Fintype.card (ListIndex u.C u.K) : ℝ) ≤ 2^(τ+2*Setup.r b v+2) := by
  simp only [ListIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,u.units,u.indices]
  norm_cast
  rw [pow_add _ _ 2]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right τ (2*Setup.r b v))
  omega

set_option maxHeartbeats 1600000 in
theorem single_step : Single := by
  intro b C D E v y n τ c p Δ a r child u hC hv hc hp hp' hd rate surv win height num lower budget upper
  obtain ⟨j⟩ := inner_exists r rate surv
  obtain ⟨t,ht⟩ := r.margin rate surv
  obtain ⟨lo,hi,many,few⟩ := counts r child j u hC num.units
  have hm := counts_real r child j u hC num.units
  have fit := descend hc win (by omega) num.grows height num.radius num.omitted child.fits lo hi
  let m := order₀ r child j u
  let R := Amplify.nextZ v (τ/v^4) (z D E (C*v) (y-τ))
  have hx : 1 ≤ (m:ℝ)/2^R := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (budget.trans upper)).trans
      (fit.half win)
  obtain ⟨w,hs⟩ := Physical.exists_trial (s' := τ/v^4) (z := z D E (C*v) (y-τ))
    (send u.roster) (Fintype.card child.P) child.col hp.le (by linarith)
    t j.trial (t.fail r.next.A.bad) j.bad r.next.A j.F j.e
    (fun i hi => fun h => hi ((t.mem_fail _ i).mpr h)) j.reserve
    (slotRate_pos b (C*v)).le (slotRate_le_one b (C*v)) hd (by linarith) ht j.small
    num.slots (list_budget r child num) (by omega) hm (by positivity)
    (by exact_mod_cast num.order) (list_count u)
  obtain ⟨spl,addr,π,small⟩ := fix_schedule r child j u num (by omega) hd lower m hm hx w hs
  obtain ⟨proper,contact⟩ := assembled_proper r child j u spl addr π
  let F := assembled r child j u spl addr π
  let k := (2^τ-Setup.H b v τ)*child.k
  refine ⟨⟨Out r child j u,Rem r child j u,F,assembledColor r child j u,k,proper,contact,
    assembled_balanced r child j u,assembled_cap r child j u spl addr π num.pay,
    fit,few,many,w.trial,
    univ.filter fun i => ¬ F.Success a.s a.L k (w.trial.sites i) (w.trial.slots i),?_,?_⟩⟩
  · refine small.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_div]
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) budget)
  · intro i hi
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ i,h⟩)

theorem uniform : UniformDescent := uniform_of_single single_step

end AlonThree.Plan
