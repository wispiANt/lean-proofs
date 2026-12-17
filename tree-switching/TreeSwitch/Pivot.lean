module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TreeSwitch
open Finset Module
variable {V ι : Type*} [Fintype V]

noncomputable def pairing (s : V → ℤˣ) (x : V → ℝ) : ℝ :=
  ∑ v, ((s v : ℤ) : ℝ) * x v

lemma fresh_coordinate (E : Submodule ℝ (V → ℝ)) (B : Finset V)
    (h : B.card < finrank ℝ E) :
    ∃ x ∈ E, (∀ v ∈ B, x v = 0) ∧ ∃ p, x p ≠ 0 := by
  let f : E →ₗ[ℝ] (↥B → ℝ) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : f.ker ≠ ⊥ := by
    intro he
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [finrank_pi, Fintype.card_coe] at hle
    exact h.not_ge hle
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨x.val, x.property, fun v hv => ?_, ?_⟩
  · exact congrFun (LinearMap.mem_ker.mp hx) ⟨v,hv⟩
  by_contra! he
  exact hn (Subtype.ext (funext he))

lemma pairing_change [DecidableEq V] (s : V → ℤˣ) (p : V) (a : ℤˣ) (x : V → ℝ) :
    pairing (Function.update s p a) x =
      pairing s x - ((s p : ℤ) : ℝ) * x p + ((a : ℤ) : ℝ) * x p := by
  unfold pairing
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add univ
    (fun v => ((s v : ℤ) : ℝ) * x v) (mem_univ p)]
  rw [Function.update_self, add_sub_cancel_right]
  congr 1
  exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

/-- Simultaneous witnesses can avoid any reserved coordinates when each
space has dimension at least the reserve size plus the number of demands. -/
theorem pivot_signing (E : ι → Submodule ℝ (V → ℝ)) (I : Finset ι) (B : Finset V)
    (h : ∀ i ∈ I, B.card + I.card ≤ finrank ℝ (E i)) :
    ∃ s : V → ℤˣ, ∀ i ∈ I, ∃ x ∈ E i, (∀ v ∈ B, x v = 0) ∧ pairing s x ≠ 0 := by
  classical
  induction I using Finset.induction_on generalizing B with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert i I hi ih =>
    simp only [card_insert_of_notMem hi] at h
    obtain ⟨x,hx,hB,p,hp⟩ := fresh_coordinate (E i) B (by
      have := h i (mem_insert_self _ _)
      omega)
    obtain ⟨s,hs⟩ := ih (insert p B) (by
      intro j hj
      have := h j (mem_insert_of_mem hj)
      have := card_insert_le p B
      omega)
    have ha : ∃ a : ℤˣ, pairing (Function.update s p a) x ≠ 0 := by
      by_contra! hzero
      have h₁ := hzero 1
      have h₂ := hzero (-1)
      rw [pairing_change] at h₁ h₂
      simp at h₁ h₂
      exact hp (by linarith)
    obtain ⟨a,ha⟩ := ha
    refine ⟨Function.update s p a, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨x,hx,hB,ha⟩
    obtain ⟨y,hy,hby,hsy⟩ := hs j hj
    refine ⟨y,hy,fun v hv => hby v (mem_insert_of_mem hv), ?_⟩
    simpa [pairing_change, hby p (mem_insert_self _ _)] using hsy

end TreeSwitch
