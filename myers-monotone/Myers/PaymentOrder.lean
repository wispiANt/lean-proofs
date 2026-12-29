module

public import Myers.PaymentAlign
public import Myers.PaymentMixed
public import Myers.Reduction

@[expose] public section

namespace Myers.Payment
open Finset
variable {α : Type*} [LinearOrder α] [Fintype α]

private theorem ordered_list :
    ∃ l : List α, l.Nodup ∧ (∀ z, z ∈ l) ∧
      ∀ c y a, l = c ++ y :: a → ∀ x, x < y ↔ x ∈ a := by
  let l := (univ : Finset α).sort (· ≥ ·)
  have hm (z : α) : z ∈ l := by simp [l]
  refine ⟨l, sort_nodup _ _, hm, ?_⟩
  intro c y a he x
  have hp : l.Pairwise (· > ·) := (univ : Finset α).sortedGT_sort.pairwise
  rw [he, List.pairwise_append, List.pairwise_cons] at hp
  constructor
  · intro h
    have hx := hm x
    rw [he, List.mem_append, List.mem_cons] at hx
    exact (hx.resolve_left fun hx' => h.not_gt (hp.2.2 x hx' y (by simp))).resolve_left h.ne
  · exact hp.2.1.1 _

variable (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]
  [IsTrans α red] [IsTrans α blue] [Std.Irrefl red] [Std.Irrefl blue]
/-- A wrapper prevents the scan order from becoming the ambient value order. -/
structure ScanOrder (β : Type*) where
  order : LinearOrder β

variable (ord : ScanOrder α)
  (hr : ∀ x y, red x y ↔ @LT.lt α ord.order.toLT x y ∧ x < y)
  (hb : ∀ x y, blue x y ↔ @LT.lt α ord.order.toLT x y ∧ y < x)
include hr hb

omit [DecidableRel red] [DecidableRel blue] [IsTrans α red] [IsTrans α blue]
  [Std.Irrefl red] [Std.Irrefl blue] in
theorem scan_exists :
    ∃ l : List α, l.Nodup ∧ Aligned red blue l ∧ l.toFinset = univ := by
  obtain ⟨l,hd,hm,he⟩ := @ordered_list α ord.order _
  refine ⟨l,hd,?_,by ext; simp [hm]⟩
  intro c y a hy x
  rw [hr,hb,he c y a hy x]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem gains_le (hL : Lines red blue 2) (h : ℕ) :
    (∑ x, Hodd 2 (ch red 2 univ x) (ch blue 3 univ x) h) +
    (∑ x, Hodd 2 (ch blue 2 univ x) (ch red 3 univ x) h) +
    (∑ x, (gain red blue univ 2 h x + gain blue red univ 2 h x)) ≤ 12 * w 7 h := by
  have hlt (x y : α) (hxy : @LT.lt α ord.order.toLT x y) : red x y ∨ blue x y := by
    have hn : x ≠ y := by
      let _inst : LinearOrder α := ord.order
      exact ne_of_lt hxy
    exact (lt_or_gt_of_ne hn).imp (fun h => (hr x y).mpr ⟨hxy,h⟩)
      (fun h => (hb x y).mpr ⟨hxy,h⟩)
  have hL' : Lines blue red 2 := fun W r => by rw [add_comm (tot blue _ _)]; exact hL W r
  have ha := @mixed_gain α ord.order red blue _ _ _ _ _ _ 2 h univ hlt
    (fun W _ r => thresh red blue hL W r)
  have hb' := @mixed_gain α ord.order blue red _ _ _ _ _ _ 2 h univ
    (fun x y hxy => (hlt x y hxy).symm) (fun W _ r => thresh blue red hL' W r)
  simp only [sum_add_distrib] at ha hb' ⊢
  norm_num at ha hb'
  have same (r b : α → α → Prop) [DecidableRel r] [DecidableRel b] (x : α) :
      @gain α ord.order r b _ _ univ 2 h x = gain r b univ 2 h x := by
    unfold gain
    apply sum_congr rfl
    intro i _
    by_cases hx : x ∈ up b univ i <;> simp [diff,hx]
  simp only [same] at ha hb'
  omega

end Myers.Payment
