module

public import Weighted.Dual

@[expose] public section

open Finset
namespace Weighted
variable {n k r : ℕ} {H F : Family n} {S T : PointSet n}

@[simp] lemma mem_layer {X : PointSet n} :
    X ∈ layer k S H ↔ #X = k ∧ X ∩ S ∈ H := by simp [layer]

lemma fibers {α β : Type} [DecidableEq β] {F : Finset α} {S : Finset β}
    (f : α → β) (h : ∀ X ∈ F, f X ∈ S) :
    #F = ∑ T ∈ S, #(F.filter fun X => f X = T) := card_eq_sum_card_fiberwise h

/-- Count a trace class by removing its prescribed core points. -/
lemma trace_count (h : T ⊆ S) (hk : #T ≤ k) :
    #(layer k S {T}) = (n-#S).choose (k-#T) := by
  have e : #Sᶜ = n - #S := by simp [card_compl]
  rw [← e,← card_powersetCard]
  apply card_nbij' (fun X => X \ S) (fun X => T ∪ X)
  · intro X hx
    obtain ⟨a,b⟩ := mem_layer.mp hx
    rw [mem_singleton] at b
    have := card_inter_add_card_sdiff X S
    rw [b] at this
    exact mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,by dsimp; omega⟩
  · intro X hx
    obtain ⟨a,b⟩ := mem_powersetCard.mp hx
    have d : Disjoint X S := disjoint_left.mpr fun i hi => mem_compl.mp (a hi)
    apply mem_layer.mpr
    rw [card_union_of_disjoint (d.symm.mono_left h),b,union_inter_distrib_right,
      inter_eq_left.mpr h,disjoint_iff_inter_eq_empty.mp d,union_empty,mem_singleton]
    exact ⟨by omega,rfl⟩
  · intro X hx
    change T ∪ (X \ S) = X
    rw [← mem_singleton.mp (mem_layer.mp hx).2]
    ext; simp; tauto
  · intro X hx
    have a := (mem_powersetCard.mp hx).1
    change (T ∪ X) \ S = X
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨u,v⟩ => u.resolve_left (fun t => v (h t)),
      fun u => ⟨Or.inr u,mem_compl.mp (a u)⟩⟩

lemma layer_count (h : OnLayer S r H) (hk : r ≤ k) :
    #(layer k S H) = #H * (n-#S).choose (k-r) := by
  rw [fibers (fun X => X ∩ S) (fun X hx => (mem_layer.mp hx).2),← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro T ht
  obtain ⟨s,t⟩ := h _ ht
  have e : (layer k S H).filter (fun X => X ∩ S = T) = layer k S {T} := by
    ext X; simp only [mem_filter,mem_layer,mem_singleton]; grind
  rw [e,trace_count s (by omega),t]

lemma layer_degree (h : OnLayer S r H) (hk : r ≤ k) {i} (hi : i ∈ S) :
    deg (layer k S H) i = deg H i * (n-#S).choose (k-r) := by
  have e : (layer k S H).filter (fun X => i ∈ X) = layer k S (H.filter fun X => i ∈ X) := by
    ext X; simp [hi,and_assoc]
  unfold deg
  rw [e,layer_count (r := r) (fun T ht => h _ (mem_filter.mp ht).1) hk]

def extCount (n k t : ℕ) := if t ≤ k then (n-t).choose (k-t) else 0

lemma extension_bound (size : ∀ X ∈ F, #X = k) (sub : ∀ X ∈ F, T ⊆ X) :
    #F ≤ extCount n k #T := by
  unfold extCount
  split
  next h =>
    rw [← trace_count (Subset.rfl : T ⊆ T) h]
    exact card_le_card fun X hx => mem_layer.mpr ⟨size X hx,
      mem_singleton.mpr (inter_eq_right.mpr (sub X hx))⟩
  next h =>
    by_contra! big
    obtain ⟨X,hx⟩ := card_pos.mp big
    exact h ((card_le_card (sub X hx)).trans (size X hx).le)

lemma ext_step (hn : k ≤ n) {t : ℕ} (ht : t < k) :
    extCount n k (t+1) * (n-t) = extCount n k t * (k-t) := by
  unfold extCount
  rw [ite_eq_left (show t+1 ≤ k from ht),ite_eq_left ht.le]
  have e := Nat.add_one_mul_choose_eq (n-(t+1)) (k-(t+1))
  rw [show n-(t+1)+1 = n-t by omega,show k-(t+1)+1 = k-t by omega,mul_comm] at e
  exact e

lemma mono_ext (hn : k ≤ n) : Antitone (extCount n k) := by
  apply antitone_nat_of_succ_le
  intro t
  by_cases h : t < k
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < n-t by omega)
    rw [ext_step hn h]
    exact Nat.mul_le_mul_left _ (by omega)
  simp [extCount,show ¬ t+1 ≤ k by omega]

lemma layer_outside (h : OnLayer S r H) {i} (hi : i ∉ S)
    : deg (layer k S H) i ≤ #H * extCount n k (r+1) := by
  unfold deg
  rw [fibers (fun X => X ∩ S) (S := H) (fun X hx => (mem_layer.mp (mem_filter.mp hx).1).2),
    ← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro T ht
  obtain ⟨s,t⟩ := h _ ht
  have it : i ∉ T := fun u => hi (s u)
  rw [← t,← card_insert_of_notMem it]
  apply extension_bound
  · intro X hx
    exact (mem_layer.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  intro X hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  exact insert_subset (mem_filter.mp m).2 (e ▸ inter_subset_left (s₁ := X) (s₂ := S))
end Weighted
