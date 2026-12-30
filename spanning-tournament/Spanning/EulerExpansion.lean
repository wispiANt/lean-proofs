module

public import Spanning.EulerRisk

@[expose] public section
namespace Spanning.Euler
open Classical

theorem expand_of_budget {n k : Nat} (bk : Budget k) : BalancedExpansion n k := by
  intro D P sc np size inside degree
  obtain ⟨d,c,hd,sum,cap⟩ := bk
  have pos : 0 < pairSum (tokens D P) (base D P) :=
    balance_positive (sites_nd n) (even_tokens sc np inside)
  have good := union_bound (tokens D P) P np size (base D P) pos (Risk D P k) c hd sum
    (fun X sub nx lo hi => risk_bound sc np inside degree sub nx lo (by omega) (cap _ lo hi))
  obtain ⟨s,ns,sel,win⟩ := Triple.positive_nodup (tokens_nodup sc np) _ good
  split at win
  case isFalse => contradiction
  rename_i avoid
  unfold base charge at win
  split at win
  case isFalse => contradiction
  rename_i bal
  refine ⟨orient D s,orient_tournament sc np inside sel,orient_subgraph sc np sel,?_⟩
  intro X Y bad sub hi
  obtain ⟨lo,lim,fail⟩ := euler_bad sc np inside degree sel ns bal bad sub
  obtain ⟨Z,zp,pm⟩ := subset_perm_sublist np bad.nx sub
  have eq := pm.length_eq
  have fz := (fails_perm pm).mp fail
  apply avoid Z zp (by omega) (by omega)
  refine ⟨fun i iz => ?_,?_,fz⟩
  · rw [← eq]
    exact lim _ (pm.mem_iff.mpr iz)
  have := fz.1
  omega

end Spanning.Euler
