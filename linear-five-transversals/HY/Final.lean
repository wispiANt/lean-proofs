module
public import HY.Selected
public import HY.Global
public import HY.Stationary
public import HY.ExchangePayment

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T : Finset α} {E : Finset (Finset α)}
  {x : α}

theorem outside_sum (S : State V E T) (hx : x ∈ V) (xt : x ∉ T) (w : ℕ → ℕ → ℤ) :
    (∑ e ∈ star E x, w (mult T e) (owner (mult T e) (red E T e))) =
      (incoming E T x).card * w 1 1 +
      (labels.map fun j => ((freq (profile E T x) j : ℤ) -
        (if j = 1 then (incoming E T x).card else 0 : ℤ)) * w j 0).sum := by
  have eq : ∀ e : Finset α, w (mult T e) (owner (mult T e) (red E T e)) =
      w (mult T e) 0 + if owner (mult T e) (red E T e) = 1 then w 1 1 - w 1 0 else 0 := by
    intro e
    unfold owner
    split
    · rename_i h
      rw [h.1]; simp
    · simp
  rw [sum_congr rfl (fun e _ => eq e),sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    ← incoming_count S xt,profile_sum S hx (fun j => w j 0)]
  simp [labels,sub_mul,mul_sub]
  omega

theorem external_vertex (S : State V E T) (hx : x ∈ V) (xt : x ∉ T) :
    externalCost (profile E T x) (incoming E T x).card +
      (∑ e ∈ star E x, localCost E T x e) =
    -2*lone (profile E T x)*criticalPrice + flow V E T x - pairTerm E T x +
    ∑ e ∈ star E x, net E T x e := by
  let w := outsidePrice (profile E T x) (incoming E T x).card
  have eq : ∀ e : Finset α, localCost E T x e =
      w (mult T e) (owner (mult T e) (red E T e)) + net E T x e := by
    intro e
    simp only [localCost,w,net,color,fee,exchangeTerm,xt,↓reduceIte,outsideCost]
    omega
  rw [sum_congr rfl (fun e _ => eq e),sum_add_distrib,outside_sum S hx xt w,flow_out S xt]
  simp only [externalCost,arrive,w,pairTerm,xt,false_and,↓reduceIte]
  omega

theorem vertex_bound (S : State V E T) (hx : x ∈ V) :
    (if x ∈ T then (2940:ℤ) else -580)*scale ≤
      ((if x ∈ T then (42:ℤ) else 0) - 2 * (if (star E x).card = 1 then 1 else 0))*criticalPrice +
      flow V E T x - pairTerm E T x + ∑ e ∈ star E x,
        (color E T x e - fee E T x e + exchangeTerm E T x e) := by
  have pos : 0 ≤ ∑ e ∈ star E x, localCost E T x e :=
    sum_nonneg fun _ he => incidence_nonneg S (mem_filter.mp he).1 (mem_filter.mp he).2
  have adm := S.adm hx
  have p := (S.spec hx).1
  have lone_eq : (if (star E x).card = 1 then (1 : ℤ) else 0) = lone (profile E T x) := by
    rw [lone,(S.spec hx).2.1]
  rw [lone_eq]
  by_cases xt : x ∈ T
  · simp only [xt,↓reduceIte] at adm ⊢
    exact (le_add_of_le_of_nonneg (selected_check _ p adm) pos).trans_eq (selected_vertex S xt)
  · simp only [xt,↓reduceIte,zero_sub,← neg_mul] at adm ⊢
    have price := external_check _ p adm _ (List.mem_range.mpr (Nat.lt_succ_of_le (incoming_le S hx xt)))
    exact (le_add_of_le_of_nonneg price pos).trans_eq (external_vertex S hx xt)

theorem low : LowGoal α :=
  low_of_core (global_bound vertex_bound fee_nonneg exchange_le)

end HenningYeo.Prices
