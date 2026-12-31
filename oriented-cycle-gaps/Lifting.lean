module

public import Weighted

@[expose] public section

namespace YK3.Net
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} (G : Net k) {T : Type} [Fintype T] [Nonempty T]
variable (v : G.E → T × T → ℝ)

abbrev Copies := {p : G.E × T × T // 0 < v p.1 p.2}

def lift : Net k where
  V := G.V × T
  E := G.Copies v
  vertices := inferInstance
  arcs := inferInstance
  pos := inferInstance
  src a := (G.src a.val.1,a.val.2.1)
  dst a := (G.dst a.val.1,a.val.2.2)
  loopless a h := G.loopless a.val.1 (congrArg Prod.fst h)
  w a := G.w a.val.1 * v a.val.1 a.val.2
  x a := G.x a.val.1
  hw a := mul_pos (G.hw _) a.property
  hx _ := G.hx _
  mark z := G.mark (fun i => (z i).val.1) ∧
    ∀ i, (z i).val.2.2 = (z (finRotate k i)).val.2.1
  simple _ h := fun _ _ he => G.simple _ h.1 (congrArg Prod.fst he)
  follows _ h i := Prod.ext (G.follows _ h.1 i) (h.2 i)
  high _ h := G.high _ h.1

def marks : Finset (Finset G.E) :=
  univ.filter fun A => ∃ z, G.mark z ∧ A = univ.image z

omit [Nonempty T] in
lemma lift_sum (hv : ∀ e z, 0 ≤ v e z) (d : G.E → T × T → ℝ) :
    ∑ a : G.Copies v, v a.val.1 a.val.2 * d a.val.1 a.val.2 =
      ∑ e, ∑ z, v e z * d e z := by
  let p : G.E × T × T → Prop := fun a => 0 < v a.1 a.2
  let f : G.E × T × T → ℝ := fun a => v a.1 a.2 * d a.1 a.2
  change ∑ a : Subtype p, f a.val = _
  rw [← sum_subtype (univ.filter p) (by simp : ∀ a, a ∈ univ.filter p ↔ p a) f]
  have h : ∑ a ∈ univ.filter p, f a = ∑ a, f a := by
    apply sum_subset (filter_subset _ _)
    intro a ha hn
    have h0 : v a.1 a.2 = 0 :=
      le_antisymm (le_of_not_gt fun ht => hn (mem_filter.mpr ⟨ha,ht⟩)) (hv _ _)
    simp [f,h0]
  rw [h, ← univ_product_univ, sum_product]

lemma lift_charge (hv : ∀ e z, 0 ≤ v e z) :
    ∑ e, G.w e * G.x e * Transfer.avg (v e) =
     (∑ a, (G.lift v).w a * (G.lift v).x a) / (Fintype.card (T × T) : ℝ) := by
  have he := G.lift_sum v hv (fun e _ => G.w e * G.x e)
  simp only [Transfer.avg, ← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  refine Eq.trans ?_ (Eq.trans he.symm ?_)
  · exact sum_congr rfl fun e _ => sum_congr rfl fun z _ => mul_comm _ _
  exact sum_congr rfl fun a _ => by
    change _ = G.w a.val.1 * v a.val.1 a.val.2 * G.x a.val.1
    rw [mul_left_comm, mul_assoc]

def kept (U : Finset (G.Copies v)) (e : G.E) (z : T × T) :=
  if (e,z) ∈ U.image Subtype.val then 0 else v e z

lemma lift_cost (hv : ∀ e z, 0 ≤ v e z) (U : Finset (G.Copies v)) :
    ∑ e, G.w e * (Transfer.avg (v e) - Transfer.avg (G.kept v U e)) =
      (∑ a ∈ U, (G.lift v).w a) / (Fintype.card (T × T) : ℝ) := by
  let d (e : G.E) (z : T × T) := if (e,z) ∈ U.image Subtype.val then G.w e else 0
  simp only [Transfer.avg, ← sub_div, ← mul_div_assoc, ← sum_div, ← sum_sub_distrib, mul_sum]
  congr 1
  refine Eq.trans ?_ (Eq.trans (G.lift_sum v hv d).symm ?_)
  · apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro z _
    unfold d kept
    split <;> simp [mul_comm]
  change _ = ∑ a ∈ U, G.w a.val.1 * v a.val.1 a.val.2
  conv_rhs => rw [← show univ.filter (fun a => a ∈ U) = U by simp]
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  have hi : (a.val.1,a.val.2) ∈ U.image Subtype.val ↔ a ∈ U :=
    by simp [mem_image, a.property]
  simp only [d,hi]
  split
  · exact mul_comm _ _
  · exact mul_zero _

lemma lift_zero (U : Finset (G.Copies v))
    (hc : ∀ z, (G.lift v).mark z → ∃ i, z i ∈ U)
    (hv : ∀ e z, 0 ≤ v e z) (z : Fin k → G.E) (hz : G.mark z) (t : Fin k → T) :
    ∏ i, G.kept v U (z i) (edge t i) = 0 := by
  by_cases h : ∀ i, 0 < v (z i) (edge t i)
  · let y : Fin k → G.Copies v := fun i => ⟨(z i,edge t i),h i⟩
    obtain ⟨i,hi⟩ := hc y ⟨hz,fun _ => rfl⟩
    apply prod_eq_zero (mem_univ i)
    exact ite_eq_left (mem_image_of_mem Subtype.val hi)
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply prod_eq_zero (mem_univ i)
  simp [kept,le_antisymm hi (hv _ _)]

theorem transfer {C : ℝ} {r : Transfer.Regime} (hk : 0 < k)
    (count : Transfer.Counting k r) (hc : 0 ≤ C) (old : G.Expensive C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {R : Type} [Fintype R] [Nonempty R] (m : G.E → R × R → ℝ),
      (∀ e z, 0 ≤ m e z) → (∀ e, Cut.Bound (fun z => m e z - 1) ρ) →
      (∀ z, G.mark z → r.good (m ∘ z)) → (G.lift m).Expensive C := by
  have ne : ∀ A ∈ G.marks, A.Nonempty := by
    intro A hA
    obtain ⟨z,_,rfl⟩ := (mem_filter.mp hA).2
    exact ⟨_,mem_image_of_mem z (mem_univ ⟨0,hk⟩)⟩
  have gap : ∀ U : Finset G.E, (∀ A ∈ G.marks, ¬ A ⊆ U) →
      C * (∑ e, G.w e * G.x e) < (∑ e, G.w e) - ∑ e ∈ U, G.w e := by
    intro U hU
    rw [← eq_sub_of_add_eq (sum_compl_add_sum U G.w)]
    apply old
    intro z hz
    by_contra! bad
    apply hU (univ.image z) (mem_filter.mpr ⟨mem_univ _,z,hz,rfl⟩)
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    simpa using bad i
  obtain ⟨ρ,hρ,ht⟩ := Transfer.cut_transfer count G.src G.dst G.loopless
    (fun e => (G.hw e).le) G.hx hc ne gap
  refine ⟨ρ,hρ,?_⟩
  intro R _ _ m hm cut good U cover
  have hf (e a) : 0 ≤ G.kept m U e a ∧ G.kept m U e a ≤ m e a := by
    unfold kept
    split <;> simp [hm e a]
  have h := ht m (G.kept m U) cut hf (by
    intro A hA
    obtain ⟨z,hz,rfl⟩ := (mem_filter.mp hA).2
    exact ⟨z,rfl,G.simple z hz,G.follows z hz,G.lift_zero m U cover hm z hz,good z hz⟩)
  rw [G.lift_charge m hm,G.lift_cost m hm U,← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right (by positivity)).mp h

end
end YK3.Net
