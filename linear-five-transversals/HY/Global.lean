module
public import HY.Incidence
public import HY.Odd
public import HY.Vertex

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical

variable {α : Type*} [DecidableEq α] {V T : Finset α} {E : Finset (Finset α)}

theorem payment_sum (S : State V E T)
    (bad : 580*V.card+735*E.card ≤ 3520*tau V E) :
    (E.card : ℤ) * (735 * scale) ≤
    ∑ x ∈ V, (if x ∈ T then (2940:ℤ) else -580)*scale := by
  have cnt : (V.filter fun x => x ∈ T) = T := by
    ext x
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨S.opt.1 h,h⟩⟩
  have split := card_filter_add_card_filter_not (s := V) (fun x => x ∈ T)
  rw [cnt,S.opt.2.2] at split
  rw [←sum_mul,sum_ite,cnt,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,S.opt.2.2]
  unfold scale
  omega

theorem critical_sum (S : State V E T) (many : 2 ≤ E.card)
    (c : Critical V E) (con : Connected E) (bad : 580*V.card+735*E.card ≤ 3520*tau V E) :
    (∑ x ∈ V, ((if x ∈ T then (42:ℤ) else 0) -
      2 * (if (star E x).card = 1 then 1 else 0))*criticalPrice) ≤
    (E.card : ℤ) * (22 * criticalPrice) := by
  have oddBound := odd_row S.five S.lin many c con bad
  rw [←sum_mul,sum_sub_distrib,←mul_sum,sum_boole,
    sum_ite_mem V T (fun _ => (42:ℤ)),inter_eq_right.mpr S.opt.1,sum_const,
    nsmul_eq_mul,S.opt.2.2]
  unfold criticalPrice star
  omega

theorem color_sum_lt (S : State V E T) (p : E.Nonempty) :
    (∑ x ∈ V, ∑ e ∈ star E x, color E T x e) + (E.card : ℤ) * (22*criticalPrice) <
      (E.card : ℤ) * (735*scale) := by
  have strict := sum_lt_sum_of_nonempty p (fun _ he => color_lt S he)
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at strict
  have changeOrder : (∑ x ∈ V, ∑ e ∈ star E x, color E T x e) =
      ∑ e ∈ E, ∑ x ∈ e, color E T x e := by
    simp only [star,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [sum_ite_mem,inter_eq_right.mpr (S.five e he).1]
  rw [changeOrder]
  exact strict

/-- Summing the vertex inequalities for a single minimum leaves a
strictly positive discrepancy if the disputed bound fails. -/
theorem discrepancy (S : State V E T) (many : 2 ≤ E.card)
    (c : Critical V E) (con : Connected E) (bad : 580*V.card+735*E.card ≤ 3520*tau V E)
    (localBound : ∀ x ∈ V, (if x ∈ T then (2940:ℤ) else -580)*scale ≤
      ((if x ∈ T then (42:ℤ) else 0) - 2 * (if (star E x).card = 1 then 1 else 0))*criticalPrice +
      flow V E T x - pairTerm E T x + ∑ e ∈ star E x,
        (color E T x e - fee E T x e + exchangeTerm E T x e)) :
    0 < (∑ x ∈ V, flow V E T x) - (∑ x ∈ V, pairTerm E T x) -
      (∑ x ∈ V, ∑ e ∈ star E x, fee E T x e) +
      (∑ x ∈ V, ∑ e ∈ star E x, exchangeTerm E T x e) := by
  have low := (payment_sum S bad).trans (sum_le_sum localBound)
  simp only [sum_add_distrib,sum_sub_distrib] at low
  have cap := critical_sum S many c con bad
  have edge := color_sum_lt S (card_pos.mp (by omega))
  omega

/-- The net discrepancy cannot be positive when summed over all minimum
transversals. Flows cancel by reversal, fees are nonnegative and the
exchange terms are bounded by the pair terms. -/
theorem global_bound
    (vertex : ∀ {V : Finset α} {E : Finset (Finset α)} {T : Finset α} {x : α},
      State V E T → x ∈ V → (if x ∈ T then (2940:ℤ) else -580)*scale ≤
        ((if x ∈ T then (42:ℤ) else 0) - 2 * (if (star E x).card = 1 then 1 else 0))*criticalPrice +
        flow V E T x - pairTerm E T x + ∑ e ∈ star E x,
          (color E T x e - fee E T x e + exchangeTerm E T x e))
    (fees : ∀ {V : Finset α} {E : Finset (Finset α)} {x : α},
      Five V E → Linear E → Bounded V E 3 → support E = V → x ∈ V →
        0 ≤ ∑ T ∈ minima V E, ∑ e ∈ star E x, fee E T x e)
    (exch : ∀ {V : Finset α} {E : Finset (Finset α)},
      Five V E → Linear E → Bounded V E 3 → support E = V →
        (∑ T ∈ minima V E, ∑ x ∈ V, ∑ e ∈ star E x, exchangeTerm E T x e) ≤
          ∑ T ∈ minima V E, ∑ x ∈ V, pairTerm E T x) :
    CoreGoal α := by
  intro V E h l many b c con s
  by_contra! bad
  have nonempty : (minima V E).Nonempty := by
    obtain ⟨T,ts,th,tc⟩ := optimum h
    exact ⟨T,mem_minima.mpr ⟨ts,th,tc⟩⟩
  have state : ∀ T ∈ minima V E, State V E T :=
    fun _ ht => ⟨h,l,b,s,mem_minima.mp ht⟩
  have strict := sum_pos (fun T ht => discrepancy (state T ht) many c con bad
    (fun _ hx => vertex (state T ht) hx)) nonempty
  simp only [sum_add_distrib,sum_sub_distrib] at strict
  have cancel : (∑ T ∈ minima V E, ∑ x ∈ V, flow V E T x) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun x _ => flow_zero h l x
  have charge : 0 ≤ ∑ T ∈ minima V E, ∑ x ∈ V, ∑ e ∈ star E x, fee E T x e := by
    rw [sum_comm]
    exact sum_nonneg fun _ hx => fees h l b s hx
  have exchange := exch h l b s
  omega

end HenningYeo.Prices
