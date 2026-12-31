module

public import AlonThree.Reduction
public import AlonThree.OpenFrame

@[expose] public section

namespace AlonThree.Plan
open Finset Stage Rise

variable {c p : ℝ} {v b C : ℕ} {a : Stage c v}

/-- The graph on the next level can be reopened along the very same
physical coordinates. Reservations are required only on good trials. -/
structure Inner (r : Stage.Step b C a) (p : ℝ) where
  Y : Type
  Q : Type
  [fy : Fintype Y]
  [fq : Fintype Q]
  [dy : DecidableEq Y]
  [dq : DecidableEq Q]
  F : Frame Y Q a.V
  e : Frame.Site Y Q a.V ≃ r.next.V
  col : Y → Fin 3
  proper : ∀ ⦃x y⦄, F.exterior.Adj x y → col x ≠ col y
  contact : ∀ x u w, F.contact x u w → col x ≠ a.A.color w
  balanced : Descent.Balanced col
  outer : ∀ y, r.next.A.color (e (.inl y)) = col y
  slot : ∀ q w, r.next.A.color (e (.inr ⟨q,w⟩)) = a.A.color w
  cap : F.Cap a.s r.next.s
  fraction : Fintype.card Y * 2^v = Fintype.card r.next.V
  trial : MixedTrial Y Q p (slotRate b v)
  bad : Finset trial.Ω
  small : (∑ i ∈ bad, trial.w i) ≤ slotRate b (C*v)/4
  reserve : ∀ i ∉ bad, ∀ A : Finset r.next.V, A.card ≤ 2*r.next.L →
    ∃ (E : Finset Y) (D : Finset Q), F.Success a.s a.L r.next.s E D ∧
      (∀ y, y ∈ trial.sites i ∨ e (.inl y) ∈ A → y ∈ E) ∧
      ∀ q, q ∈ trial.slots i ∨ (∃ u, e (.inr ⟨q,u⟩) ∈ A) → q ∈ D

attribute [instance] Inner.fy Inner.fq Inner.dy Inner.dq

theorem inner_exists (r : Stage.Step b C a) (rate : RateBounds b C v)
    (h : a.Survives b p) : Nonempty (Inner r p) := by
  obtain ⟨S,mark,T,hs,hl,_,color⟩ := r.realized
  let d := (Stage.units v)^b
  let H := omitCount v
  let col : Outer S d a.V → Fin 3 := fun x => a.A.color x.val.2.2
  have fit : H ≤ Fintype.card (Fin (Stage.units v)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega : 8*v ≤ 16*v)
  have cap := frame_cap a.A T
  rw [Fintype.card_fin] at cap
  obtain ⟨u,K,small,good⟩ := h.frame_margin rate S
  refine ⟨⟨Outer S d a.V, Slot S d, frame a.A T, physical S d a.V, col,
    (fun _ _ e => outer_proper a.A T e), (fun _ _ _ e => contact_proper a.A T e),
    outer_balanced a.A S d, (fun y => color y.val),
    (fun q w => color (atSlot q w)), cap, ?_, u,K,small, ?_⟩⟩
  · rw [outer_card,hs]
    change _ = Fintype.card (Sites b v a.V)
    rw [sites_card]
    unfold d Stage.units
    rw [show 16*v = 15*v+v by omega, pow_add]
    ac_rfl
  · intro i hi A size
    have success := reservation a.A T hl (M := H/4) (by change 3*(H/4) ≤ H; omega) fit _ _ (good i hi) A size
    rw [Fintype.card_fin] at success
    refine ⟨_,_,success,?_,?_⟩
    · intro y hy
      rcases hy with hy|hy
      · exact mem_union_left _ hy
      · apply mem_union_right
        simpa only [mem_filter,mem_univ,true_and] using! hy
    · rintro q (hq|⟨w,hw⟩)
      · exact mem_union_left _ hq
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          mem_image.mpr ⟨atSlot q w,hw,rfl⟩⟩)

end AlonThree.Plan
