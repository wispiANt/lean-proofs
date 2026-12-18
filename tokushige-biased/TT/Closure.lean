module

public import TT.Shift
public import TT.Models

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Closure.
 Complement masses, downclosure and the reduction to shifted families. -/
namespace TT
open Finset
variable {n r u : ℕ} {p : ℝ}

def closure (E : Family n) := E.biUnion Finset.powerset

theorem sub_closure (E : Family n) : E ⊆ closure E :=
  fun X h => mem_biUnion.mpr ⟨X,h,mem_powerset.mpr (Subset.refl _)⟩

theorem down_closure (E : Family n) : Downward (closure E) := by
  intro X hx Y hy
  obtain ⟨Z,hz,hs⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨Z,hz,mem_powerset.mpr (hy.trans (mem_powerset.mp hs))⟩

theorem UnionBound.closure_all {F : Fin r → Family n} (h : UnionBound u F) :
    UnionBound u (fun i => closure (F i)) := by
  intro X hx
  choose Y hy hs using fun i => mem_biUnion.mp (hx i)
  apply le_trans _ (h Y hy)
  apply card_le_card
  intro x h
  obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,hi,mem_powerset.mp (hs i) hx⟩

theorem mass_strict (hp : 0 < p) (hu : p < 1) {E F : Family n} (hs : E ⊂ F) :
    mass p E < mass p F := by
  obtain ⟨X,hx,hn⟩ := not_subset.mp hs.2
  have hd : 0 < mass p (F \ E) := by
    apply sum_pos
    · intro Y _
      positivity
    · exact ⟨X,mem_sdiff.mpr ⟨hx,hn⟩⟩
  unfold mass at *
  exact lt_of_lt_of_eq (lt_add_of_pos_left _ hd) (sum_sdiff hs.1)

theorem mass_dual (p : ℝ) (E : Family n) : mass (1-p) (dual E) = mass p E := by
  unfold mass dual
  rw [sum_image (show Set.InjOn (fun X : PointSet n => Xᶜ) ↑E from
    fun X _ Y _ h => by simpa using congrArg (fun Z : PointSet n => Zᶜ) h)]
  apply sum_congr rfl
  intro X _
  rw [card_compl, Fintype.card_fin, Nat.sub_sub_self (card_finset_fin_le X), sub_sub_cancel,
    mul_comm]

theorem mass_shift (p : ℝ) (E : Family n) (x y : Fin n) :
    mass p (shift x y E) = mass p E := by
  unfold mass shift
  rw [sum_image (step_inj x y E)]
  exact sum_congr rfl fun A _ => by rw [card_step]

theorem Reachable.mass_eq {F G : Fin r → Family n} (h : Reachable F G) (p : ℝ) (i : Fin r) :
    mass p (G i) = mass p (F i) := by
  induction h with
  | refl => rfl
  | next _ _ ih => exact (mass_shift _ _ _ _).trans ih

theorem shifted_reduction (hn : 3 ≤ n) {F : Fin 3 → Family n} (hc : Cross F)
    (hne : ∀ i, (F i).Nonempty) :
    ∃ G : Fin 3 → Family n, Reachable (fun i => closure (dual (F i))) G ∧
      UnionBound (n-3) G ∧ (∀ i, Right (G i)) ∧ (∀ i, Downward (G i)) ∧
      (∀ i, (G i).Nonempty) ∧
      ∀ i, mass P (F i) ≤ mass (1-P) (G i) ∧
        (mass P (F i) = mass (1-P) (G i) ↔ Downward (dual (F i))) := by
  obtain ⟨G,hr,hs⟩ := shift_exists (fun i => closure (dual (F i)))
  obtain ⟨hu,hd,hw⟩ := hr.invariants ((cross_iff hn F).mp hc).closure_all
    (fun _ => down_closure _) (1 : ℕ)
  refine ⟨G,hr,hu,hs,hd,?_,?_⟩
  · intro i
    have he := hw i
    simp only [weight_one] at he
    rw [← card_pos, he]
    apply card_pos.mpr
    exact ((hne i).image _).mono (sub_closure _)
  intro i
  rw [hr.mass_eq, ← mass_dual P (F i)]
  have hsub := sub_closure (dual (F i))
  by_cases hd : Downward (dual (F i))
  · have he : closure (dual (F i)) = dual (F i) := by
      refine Subset.antisymm ?_ hsub
      intro X hx
      obtain ⟨Y,hy,hxy⟩ := mem_biUnion.mp hx
      exact hd Y hy X (mem_powerset.mp hxy)
    simp [he,hd]
  have hlt := mass_strict (sub_pos.mpr P_lt_one) (sub_lt_self 1 P_pos)
    (show dual (F i) ⊂ closure (dual (F i)) from ⟨hsub,fun h =>
      hd ((Subset.antisymm h hsub) ▸ down_closure _)⟩)
  exact ⟨hlt.le,iff_of_false hlt.ne hd⟩

theorem mass_split (p : ℝ) (F : Family (n+1)) :
    mass p F = (1-p)*mass p (absent F) + p*mass p (present F) := by
  have dis : Disjoint ((absent F).image liftSet) ((present F).image withLast) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨A,_,rfl⟩ := mem_image.mp hx
    obtain ⟨B,_,he⟩ := mem_image.mp hy
    exact last_out A (he ▸ (show Fin.last n ∈ withLast B from mem_insert_self _ _))
  unfold mass
  conv_lhs => rw [split_family F]
  rw [sum_union dis,sum_image lift_inj.injOn,sum_image withLast_inj.injOn,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro A _
    rw [liftSet,card_map,Nat.succ_sub (card_finset_fin_le A),pow_succ]
    ring
  · apply sum_congr rfl
    intro A _
    rw [withLast,card_insert_of_notMem (last_out _),liftSet,card_map,
      Nat.add_sub_add_right,pow_succ]
    ring

end TT
