module

public import KLM.Cycle

@[expose] public section

noncomputable section
namespace KLM
open Finset
open scoped Classical
namespace Template
variable {I V S E : Type} (T : Template I V S E)

/-- The leaf property of forests, with parallel copies of an edge allowed.
Only a single leaf is needed. Isolated vertices are immaterial. -/
def HasLeaf : Prop :=
  ∃ u v, u ≠ v ∧ ∀ e, (T.src e = u → T.dst e = v) ∧ (T.dst e = u → T.src e = v)

end Template

namespace Cycle

theorem cycle_template : Presents P (Equiv.refl I) alternating.row := by
  intro x
  rw [equations]
  simp [Fin.forall_fin_succ, Template.row, alternating, coord, sub_eq_zero]

/-- Even an equivalent generating family with a single leaf is impossible.
The tuples need not exhaust the coordinates. -/
theorem no_leaf {J U S E : Type} [Fintype U] [Fintype S] [Nonempty S]
    (e : J ≃ I) (T : Template J U S E) (h : Presents P e T.row) :
    ¬ T.HasLeaf := by
  classical
  rintro ⟨u,v,huv,leaf⟩
  let p : U × S → I := fun w => e (T.pos w.1 w.2)
  have hp : Function.Injective p := e.injective.comp T.disjoint
  let col (s : S) := univ.image (fun w => p (w,s))
  have hc : ∀ w s t, p (w,s) ∈ col t ↔ s = t := by
    intro w s t
    simp [col, hp.eq_iff, eq_comm]
  have size : 4 ≤ Fintype.card U := by
    let s := Classical.arbitrary S
    let x (i : I) : F := if i ∈ col s then 1 else 0
    have sol : P x := by
      apply (h x).mpr
      intro r
      change T.form r (fun t => x (p (T.src r,t))) - T.form r (fun t => x (p (T.dst r,t))) = 0
      simp [x,hc]
    have nx : x ≠ 0 := by
      intro hz
      have := congrFun hz (p (u,s))
      simp [x,hc] at this
    exact (distance x sol nx).trans ((card_le_card (t := col s) (by
      intro i hi
      by_contra hn
      exact (mem_filter.mp hi).2 (by simp [x,hn]))).trans
        (card_image_le.trans_eq card_univ))
  have small : Fintype.card S ≤ 2 := by
    have H := Fintype.card_le_of_injective p hp
    rw [Fintype.card_prod, Fintype.card_fin] at H
    have := (Nat.mul_le_mul_right (Fintype.card S) size).trans H
    omega
  let s := Classical.arbitrary S
  obtain ⟨x,hx,ne⟩ := irredundant (p (u,s)) (p (v,s)) (by simp [hp.eq_iff, huv])
  let y (i : I) := if hi : ∃ t, i = p (u,t) then x (p (v,hi.choose)) else x i
  have hy (w : U) (t : S) : y (p (w,t)) = x (p (if w = u then v else w,t)) := by
    unfold y
    split
    next he =>
      have eq := hp he.choose_spec
      have hw : w = u := congrArg Prod.fst eq
      have ht : t = he.choose := congrArg Prod.snd eq
      rw [if_pos hw, ← ht]
    next he => rw [if_neg (show w ≠ u from fun hw => he ⟨t, by rw [hw]⟩)]
  have sol : P y := by
    apply (h y).mpr
    intro r
    change T.form r (fun t => y (p (T.src r,t))) - T.form r (fun t => y (p (T.dst r,t))) = 0
    simp_rw [hy]
    by_cases h₁ : T.src r = u
    · simp [h₁, (leaf r).1 h₁, Ne.symm huv]
    by_cases h₂ : T.dst r = u
    · simp [h₂, (leaf r).2 h₂, Ne.symm huv]
    simp only [if_neg h₁, if_neg h₂]
    exact (h x).mp hx r
  have diff : P (x-y) := by
    unfold P at *
    rw [map_sub,hx,sol,sub_self]
  have nz : x-y ≠ 0 := by
    intro he
    apply ne
    exact (congrFun (sub_eq_zero.mp he) (p (u,s))).trans (by simp [hy])
  have upper : #{i | (x-y) i ≠ 0} ≤ Fintype.card S := by
    refine (card_le_card (t := univ.image fun t => p (u,t)) ?_).trans
      (card_image_le.trans_eq card_univ)
    intro i hi
    by_contra hn
    have no : ¬ ∃ t, i = p (u,t) := fun ⟨t,ht⟩ => hn (mem_image.mpr ⟨t,mem_univ _,ht.symm⟩)
    exact (mem_filter.mp hi).2 (by simp [y,no])
  have := (distance _ diff nz).trans upper
  omega

end Cycle
end KLM
