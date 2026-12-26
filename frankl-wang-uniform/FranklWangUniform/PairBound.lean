module

public import FranklWangUniform.ModelCost

@[expose] public section

namespace FranklWangUniform
open Finset
namespace Deletion
variable {n d l a t : ℕ} {Q : Finset (Fin n)} {v : Fin n} {F : Family n}

theorem choose_outcome (hv : v ∉ Q) (hq : 0 < Q.card)
    (hf : F ⊆ (insert v Q).powerset) (t a : ℕ) (c : ℤ)
    (hc : (∑ S ∈ Q.powerset, loss t a Q F v S) ≤ (↑(n-Q.card : ℕ) : ℤ)*Q.card*c) :
    ∃ u, ∃ w ∈ Q, (count a (insert v Q) F : ℤ) - count a Q (outcome t a Q F v u w) ≤ c := by
  have hn : Q.card+1 ≤ n := by simpa [card_insert_of_notMem hv] using card_le_univ (insert v Q)
  rw [total_loss _ _ hv hf] at hc
  by_contra! h
  have e : (↑(n-Q.card : ℕ) : ℤ)*Q.card*c = ∑ _u ∈ range (n-Q.card), ∑ _w ∈ Q, c := by
    simp [mul_assoc]
  rw [e] at hc
  exact (not_lt.mpr hc) (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    fun u _ => sum_lt_sum_of_nonempty (card_pos.mp hq) (h u))

theorem support_bound (hn : n = d+l+t-1) (ha : a = l+t-1)
    (ht : 1 ≤ t) (hl : 1 ≤ l) (hd : l ≤ d)
    {D : Finset (Fin n)} {F : Family n} (hD : t ≤ D.card) (hf : F ⊆ D.powerset)
    (hm : IncreasingOn D F) (hi : PairwiseIntersecting t F) :
    ∃ i < l, t+2*i ≤ D.card ∧ count a D F ≤ model n a t i := by
  have han : a ≤ n := by omega
  by_cases base : D.card = t
  · refine ⟨0,hl,by omega,?_⟩
    rw [← model_eq a han (show D.card = t+2*0 by omega)]
    apply card_le_card
    intro A h
    obtain ⟨hA,hF⟩ := mem_filter.mp h
    have h := hi _ hF _ hF
    rw [inter_self] at h
    exact mem_filter.mpr ⟨hA,h⟩
  have hne := card_pos.mp (show 0 < D.card by omega)
  let v := D.max' hne
  let Q := D.erase v
  have hv : v ∉ Q := notMem_erase _ _
  have hvD : v ∈ D := max'_mem _ _
  have eD : insert v Q = D := insert_erase hvD
  have hq : Q.card+1 = D.card := by unfold Q; rw [card_erase_of_mem hvD]; omega
  have ho : ∀ x ∈ Q, x < v := fun x hx =>
    lt_of_le_of_ne (le_max' D x (mem_of_mem_erase hx)) (mem_erase.mp hx).1
  obtain ⟨G,hg,gi,gm,gs,ge⟩ := Shifts.reshift hf hi hm
  have e : count a D G = count a D F := by rw [count_sum a hg,count_sum a hf,ge]
  rw [← e,← eD]
  rw [← eD] at hg gm gs
  rw [card_insert_of_notMem hv]
  have next (u) (w) (hw : w ∈ Q) :
      ∃ i < l, t+2*i ≤ Q.card ∧ count a Q (outcome t a Q G v u w) ≤ model n a t i := by
    obtain ⟨hm',hi'⟩ := outcome_ok u hw ht (by omega : 2*a ≤ n+t-1) hv ho gs gm gi
    exact support_bound hn ha ht hl hd (by omega : t ≤ Q.card) (outcome_sub _ _ _ _) hm' hi'
  by_cases hp : ∃ S ∈ Q.powerset, 0 < loss t a Q G v S
  · obtain ⟨S,hs,he⟩ := hp
    rw [loss_formula a t hv ht (by omega) gm (mem_powerset.mp hs)] at he
    split at he
    swap
    · omega
    rename_i h
    let i := S.card-t
    have hm' : Q.card+1 = t+2*(i+1) := by unfold i; omega
    have hr : S.card = t+i := by omega
    rw [hr] at he
    obtain ⟨hil,hel⟩ := cost_sign hn ha ht hd hm' he
    have hle := (sum_le_sum (positive_loss ht hv hm' gm he)).trans_eq (rule_loss han ht hv hm')
    obtain ⟨u,w,hw,huw⟩ := choose_outcome hv (by omega) hg t a _ hle
    obtain ⟨j,hj,hjq,hj'⟩ := next u w hw
    have hji := model_chain hn ha ht hd (by omega : i < l)
      ((Nat.mul_le_mul_right _ (Nat.le_succ i)).trans hel.le) (by omega : j ≤ i)
    exact ⟨i+1,hil,by omega,by omega⟩
  · push Not at hp
    obtain ⟨u,w,hw,huw⟩ := choose_outcome hv (by omega) hg t a 0 (by
      rw [mul_zero]; exact sum_nonpos hp)
    obtain ⟨j,hj,hjq,hj'⟩ := next u w hw
    exact ⟨j,hj,by omega,by omega⟩
termination_by D.card
decreasing_by exact card_erase_lt_of_mem hvD

theorem layer_bound (hn : n = d+l+t-1) (ha : a = l+t-1)
    (ht : 1 ≤ t) (hl : 1 ≤ l) (hd : l ≤ d) (hu : Uniform a F) (hi : PairwiseIntersecting t F) :
    ∃ i < l, F.card ≤ model n a t i := by
  let G := (univ : Finset (Fin n)).powerset.filter fun X => ∃ A ∈ F, A ⊆ X
  have hm : IncreasingOn univ G := by
    intro A ha B hb hs
    obtain ⟨X,hX,hx⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_powerset.mpr hb,X,hX,hx.trans hs⟩
  have hI : PairwiseIntersecting t G := by
    intro A ha B hb
    obtain ⟨X,hX,hx⟩ := (mem_filter.mp ha).2
    obtain ⟨Y,hY,hy⟩ := (mem_filter.mp hb).2
    exact (hi X hX Y hY).trans (card_le_card (inter_subset_inter hx hy))
  obtain ⟨i,h,_,hc⟩ := support_bound hn ha ht hl hd (D := univ) (F := G)
    (by rw [card_univ,Fintype.card_fin]; omega) (filter_subset _ _) hm hI
  refine ⟨i,h,le_trans (card_le_card ?_) hc⟩
  intro A hA
  exact mem_filter.mpr ⟨hu hA,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),A,hA,by simp⟩⟩

end Deletion

theorem pairwiseModelBound : PairwiseModelBound := by
  intro d l t ht hl hd F hu hi
  obtain ⟨i,hle,h⟩ := Deletion.layer_bound (d := d) (l := l) rfl rfl ht hl hd hu hi
  refine ⟨i,hle,?_⟩
  unfold pairwiseModelDensity
  dsimp only
  unfold Uniform layer at hu
  unfold layer
  rw [density,density,inter_eq_left.mpr hu,inter_eq_left.mpr (filter_subset _ _)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

end FranklWangUniform
