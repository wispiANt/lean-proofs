module

public import Myers.Reduction
public import Myers.Expectation

@[expose] public section

namespace Myers.Sampling
open Finset
variable {n k : ℕ}

def onto (k m : ℕ) := #{f : Fin k → Fin m | univ.image f = univ}

theorem fibre (k : ℕ) (s : Finset (Fin n)) :
    #{v : Fin k → Fin n | univ.image v = s} = onto k #s := by
  let e := s.orderIsoOfFin rfl
  have em (v : Fin k → Fin n) (hv : v ∈ univ.filter (fun v : Fin k → Fin n => univ.image v = s)) (i : Fin k) : v i ∈ s := by
    rw [← (mem_filter.mp hv).2]
    exact mem_image_of_mem v (mem_univ i)
  apply card_bij (fun v hv i => e.symm ⟨v i, em v hv i⟩)
  · intro v hv
    refine mem_filter.mpr ⟨mem_univ _, eq_univ_of_forall fun j => ?_⟩
    have hj : (e j).val ∈ univ.image v := by rw [(mem_filter.mp hv).2]; exact (e j).property
    obtain ⟨i, hi, he⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨i, hi, e.symm_apply_eq.mpr (Subtype.ext he)⟩
  · intro v hv w hw he
    funext i
    exact congrArg Subtype.val (e.symm.injective (congrFun he i))
  · intro f hf
    let v := fun i => (e (f i)).val
    have hv : v ∈ univ.filter (fun v : Fin k → Fin n => univ.image v = s) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x
      constructor
      · rintro hx
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact (e (f i)).property
      · intro hx
        have hj : e.symm ⟨x,hx⟩ ∈ univ.image f := by rw [(mem_filter.mp hf).2]; simp
        obtain ⟨i, hi, he⟩ := mem_image.mp hj
        exact mem_image.mpr ⟨i, hi, by simp [v, he]⟩
    exact ⟨v, hv, funext fun i => e.symm_apply_eq.mpr (Subtype.ext rfl)⟩

theorem onto_table :
    onto 2 1 = 1 ∧ onto 2 2 = 2 ∧ onto 3 1 = 1 ∧ onto 3 2 = 6 ∧ onto 3 3 = 6 ∧
    onto 4 1 = 1 ∧ onto 4 2 = 14 ∧ onto 4 3 = 36 ∧ onto 4 4 = 24 := by decide +kernel

def chain (r : Fin n → Fin n → Prop) (s : Finset (Fin n)) :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → r x y
instance (r : Fin n → Fin n → Prop) [DecidableRel r] (s : Finset (Fin n)) :
    Decidable (chain r s) := by unfold chain; infer_instance

def weight (r : Fin n → Fin n → Prop) [DecidableRel r] (J : ℕ → ℤ)
    (v : Fin k → Fin n) : ℤ :=
  if chain r (univ.image v) then J #(univ.image v) else 0

theorem support_sum (r : Fin n → Fin n → Prop) [DecidableRel r] [IsTrans (Fin n) r]
    (hlt : ∀ x y, r x y → x < y) (J : ℕ → ℤ) (hk : 0 < k) :
    ∑ v : Fin k → Fin n, weight r J v =
    ∑ i ∈ range k, (tot r i univ : ℤ) * (onto k (i+1) * J (i+1)) := by
  let g := fun v : Fin k → Fin n => univ.image v
  have hg : ∀ v ∈ univ, #(g v) - 1 ∈ range k := by
    intro v _
    have h : #(g v) ≤ k := card_image_le.trans (by simp)
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to (g := fun v => #(g v)-1) hg]
  refine sum_congr rfl fun i _ => ?_
  have hs : ∀ v ∈ univ.filter (fun v => #(g v)-1 = i), g v ∈ powersetCard (i+1) univ := by
    intro v hv
    have he := (mem_filter.mp hv).2
    have hn : 0 < #(g v) := card_pos.mpr ⟨v ⟨0,hk⟩, mem_image_of_mem _ (mem_univ _)⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
  rw [← sum_fiberwise_of_maps_to hs, tot_card r hlt, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun s h => ?_
  have hc := (mem_powersetCard.mp h).2
  have hfilter : {v ∈ univ.filter (fun v => #(g v)-1 = i) | g v = s} = univ.filter (fun v => g v = s) := by
    ext v; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro he; rw [he, hc]; omega
  rw [hfilter, sum_congr rfl (fun v hv => show weight r J v = if chain r s then J (i+1) else 0 by
    change (if chain r (g v) then J #(g v) else 0) = _
    rw [(mem_filter.mp hv).2, hc]), sum_const, nsmul_eq_mul]
  unfold g chain; rw [fibre, hc]; split <;> simp
