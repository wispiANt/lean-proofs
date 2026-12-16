module

public import KLM.Forest
public import KLM.Count
public import KLM.Obstruction

@[expose] public section

/-! Affirmative witnesses to KLM Questions 5.5 and 5.4 over the field of order three. -/
namespace KLM

namespace Cycle

theorem no_forest {J U S E : Type} [Fintype U] [Fintype S] [Nonempty S]
    (e : J ≃ I) (T : Template J U S E) (h : Presents P e T.row) : ¬ T.Forest := by
  intro hf
  have edges : (Set.univ : Set E).Nonempty := by
    by_contra he
    have all (x) : P x := (h x).mpr (fun r => False.elim (he ⟨r,Set.mem_univ _⟩))
    have bad := (equations _).mp (all ![1,0,0,0,0,0,0,0])
    simp at bad
  obtain ⟨u,v,ne,_,leaf⟩ := hf _ edges
  exact no_leaf e T h ⟨u,v,ne,fun r => leaf r (Set.mem_univ _)⟩

end Cycle

namespace Connected
theorem connected {J E : Type} (e : J ≃ I) (M : E → (J → F) →ₗ[F] F)
    (pres : Presents P e M) (side : J → Bool) (blocks : Blocks M side) :
    ∀ i j, side i = side j := by
  let m (i : I) : F := if side (e.symm i) then 1 else 0
  have hm (x) (hx : P x) : P (m*x) := by
    apply (pres _).mpr
    intro r
    obtain ⟨b,hb⟩ := blocks r
    cases b
    · rw [hb _ 0 (by intro i hi; simp [m,hi]),map_zero]
    · rw [hb _ (x ∘ e) (by intro i hi; simp [m,hi])]
      exact (pres x).mp hx r
  intro i j
  have h := (rigid m hm (e i)).trans (rigid m hm (e j)).symm
  cases hi : side i <;> cases hj : side j <;> simp_all [m]
end Connected

theorem question55 :
    Function.Surjective Cycle.system ∧ Irredundant Cycle.P ∧ Sidorenko Cycle.P 4 ∧
    Presents Cycle.P (Equiv.refl Cycle.I) Cycle.alternating.row ∧
    ∀ {J U S E : Type} [Fintype U] [Fintype S] [Nonempty S]
      (e : J ≃ Cycle.I) (T : Template J U S E), Presents Cycle.P e T.row → ¬ T.Forest :=
  ⟨Cycle.full_rank,Cycle.irredundant,Cycle.sidorenko,Cycle.cycle_template,
    fun e T h => Cycle.no_forest e T h⟩

theorem question54 :
    Fintype.card Connected.Row = 13 ∧ Fintype.card Connected.I = 36 ∧
    Function.Surjective Connected.system ∧ Irredundant Connected.P ∧ Sidorenko Connected.P 13 ∧
    ∀ {J E : Type} [Fintype J] (e : J ≃ Connected.I) (M : E → (J → F) →ₗ[F] F),
      Presents Connected.P e M →
      (¬ ∀ r, Sidorenko (fun x => M r x = 0) 1) ∧
      ∀ side, Blocks M side → ∀ i j, side i = side j :=
  ⟨Connected.rows,Connected.num_vars,Connected.full_rank,Connected.irredundant,
    Connected.sidorenko,fun e M p => ⟨Connected.no_presentation e M p,
      Connected.connected e M p⟩⟩

end KLM
