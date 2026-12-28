module

public import Joined.TrialExchangePositions
public import Joined.TrialFilteredExchange

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_split_exchange {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s t k m : ℤ)
    (hk : 1 ≤ k) (hks : k ≤ s) (hs : s ≤ Fintype.card α)
    (hm : 0 ≤ m) (hmt : m < t) (ht : t ≤ Fintype.card β)
    (p : TrialOrders α β) (f : Finset α → Finset β → ℝ)
    (W : Finset α → Finset α → Finset β → Finset β → ℝ) :
    let X (o : TrialOrders α β) (a : ℤ) := (trialFront α a).map (p*o).1.toEmbedding
    let Y (o : TrialOrders α β) (a : ℤ) := (trialBack α s (s-a)).map (p*o).1.toEmbedding
    let U (o : TrialOrders α β) (b : ℤ) := (trialFront β b).map (p*o).2.toEmbedding
    let V (o : TrialOrders α β) (b : ℤ) := (trialBack β t (t-b)).map (p*o).2.toEmbedding
    let d (o : TrialOrders α β) (a b : ℤ) := W (X o a) (Y o a) (U o b) (V o b)
    (𝔼 o ∈ trialOrdersAt α β s t, f (X o k) (U o m) * (d o k m - d o (k-1) (m+1))) =
      (𝔼 o ∈ trialOrdersAt α β s t, f (X o k) (U o m) *
        (𝔼 x ∈ X o k, 𝔼 y ∈ V o m, (d o k m -
          W ((X o k).erase x) (insert x (Y o k)) (insert y (U o m)) ((V o m).erase y)))) := by
  intro X Y U V d
  obtain ⟨ha,_,hc,_,x,hx,_,hx₀,hx₁⟩ := trial_exchange_positions α s k hk hks hs
  obtain ⟨_,_,_,_,y,hy,hyn,hy₀,hy₁⟩ := trial_exchange_positions β t (m+1)
    (by omega) (by omega) ht
  rw [show m+1-1=m by omega] at hy₀
  rw [show t-(m+1)+1=t-m by omega] at hy₁
  have hy' : y ∈ trialBack β t (t-m) := hy₁.symm ▸ mem_insert_self _ _
  have hy₂ : trialFront β (m+1) = insert y (trialFront β m) := by rw [hy₀,insert_erase hy]
  have hy₃ : trialBack β t (t-(m+1)) = (trialBack β t (t-m)).erase y := by
    rw [hy₁,erase_insert hyn]
  have hb : trialBack β t (t-m) ⊆ trialFront β t := sdiff_subset
  have hu : trialFront β m = trialFront β t \ trialBack β t (t-m) := by
    unfold trialBack
    rw [show t-(t-m)=m by omega]
    have hsub : trialFront β m ⊆ trialFront β t := trialFront_mono hmt.le
    ext w
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨hsub h,fun u => u.2 h⟩,
      fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩
  let R := (trialFront α s).map p.1.toEmbedding
  let T := (trialFront β t).map p.2.toEmbedding
  let F (A : Finset α) (D : Finset β) (a : α) (b : β) :=
    f A (T \ D) * (W A (R \ A) (T \ D) D -
      W (A.erase a) (insert a (R \ A)) (insert b (T \ D)) (D.erase b))
  have eq (o : TrialOrders α β) (ho : o ∈ trialOrdersAt α β s t) :
      R \ X o k = Y o k ∧ T \ V o m = U o m := by
    obtain ⟨e₁,e₂⟩ := (trial_order_preserves s t).2 p o ho
    constructor
    · unfold Y X R
      rw [hc,Finset.map_sdiff]
      exact congrArg (fun r => r \ _) e₁.symm
    · unfold U V T
      rw [hu,Finset.map_sdiff]
      exact congrArg (fun r => r \ _) e₂.symm
  refine Eq.trans ?_ ((trial_filtered_exchange s t p _ _ ha hb x y hx hy' F).trans ?_)
  · refine expect_congr rfl fun o ho => ?_
    change _ = F (X o k) (V o m) _ _
    unfold F
    rw [(eq o ho).1,(eq o ho).2]
    unfold d X Y U V
    rw [show s-(k-1)=s-k+1 by omega,hx₀,hx₁,hy₂,hy₃,map_erase,map_insert,map_insert,map_erase]
    rfl
  · refine expect_congr rfl fun o ho => ?_
    change (𝔼 a ∈ X o k, 𝔼 b ∈ V o m, F (X o k) (V o m) a b) = _
    simp only [F,(eq o ho).1,(eq o ho).2,mul_expect,d]

end Window.Pairs
