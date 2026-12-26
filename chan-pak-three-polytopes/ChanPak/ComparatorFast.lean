module

public import ChanPak.ComparatorBasic

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

@[expose] public section


noncomputable section
open Computability PaperLib.Computability
open scoped Classical
namespace ChanPak
variable {α Γ : Type} {ea : α → List Γ} {P : α → Marked}

theorem FastMarked.comp {β Δ : Type} [Finite Γ] [Finite Δ] {eb : β → List Δ} {f : β → α}
    (h : FastMarked ea P) (hf : ComputableInPolyTime eb ea f) : FastMarked eb (P ∘ f) := by
  obtain ⟨F,hF,hm⟩ := h
  refine ⟨fun x => F (f x), ⟨hf.comp hF.len, ?_⟩,fun x => hm (f x)⟩
  let B := encodeProdList eb unaryUnit
  have h1 := ((computableInPolyTime_fst eb unaryUnit).comp hf).prodMk
    (computableInPolyTime_snd eb unaryUnit)
  exact (((computableInPolyTime_fst B unaryUnit).comp h1).prodMk
    (computableInPolyTime_snd B unaryUnit)).comp hF.cmp

theorem FastMarked.size (h : FastMarked ea P) :
    ComputableInPolyTime ea unaryUnit (fun x => ChanPak.size (P x)) := by
  obtain ⟨F,hF,_⟩ := h
  have he : (fun x => ChanPak.size (P x)) = fun x => (F x).n := by
    funext x
    exact (Fintype.card_congr (F x).label.symm).trans (Fintype.card_fin _)
  rw [he]
  exact hF.len

namespace Comparator
abbrev query (ea : α → List Γ) := encodeProdList (encodeProdList ea unaryUnit) unaryUnit

theorem fast_of_test [Finite Γ] (ea : α → List Γ) (P : α → Marked)
    (n : α → ℕ) (hn : ∀ x, size (P x) = n x)
    (f : ∀ x, ℕ → (P x).carrier) (fzero : ∀ x, f x 0 = (P x).mark)
    (surj : ∀ x a, ∃ i < n x, f x i = a) (test : α → ℕ → ℕ → Bool)
    (spec : ∀ x i j, i < n x → j < n x → (test x i j = true ↔ f x i ≤ f x j))
    (flen : ComputableInPolyTime ea unaryUnit n)
    (ftime : ComputableInPolyTime (query ea) encodeBool (fun y => test y.1.1 y.1.2 y.2)) :
    FastMarked ea P := by
  let F (x : α) : Presentation (P x).carrier :=
    ⟨n x, Equiv.ofBijective (fun i => f x i.val) (by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨fun a => ?_,(Fintype.card_fin _).trans (hn x).symm⟩
      obtain ⟨i,hi,h⟩ := surj x a
      exact ⟨⟨i,hi⟩,h⟩)⟩
  refine ⟨F, ⟨flen,?_⟩,fun x => ⟨⟨0,(Gadget.size_pos (P x)).trans_eq (hn x)⟩,rfl,fzero x⟩⟩
  let b := encodeProdList ea unaryUnit
  have h := computableInPolyTime_fst b unaryUnit
  have hn' := h.comp ((computableInPolyTime_fst ea unaryUnit).comp flen)
  have hi := h.comp (computableInPolyTime_snd ea unaryUnit)
  have hj := computableInPolyTime_snd b unaryUnit
  have htime := ((polyTime_lt hi hn').and (polyTime_lt hj hn')).and ftime
  convert htime using 1
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [Presentation.rel,F,Equiv.ofBijective_apply,Function.comp_apply,
    Bool.and_eq_true,decide_eq_true_eq]
  split_ifs with h₁ h₂
  · simp [h₁,h₂,spec _ _ _ h₁ h₂]
  · simp [h₂]
  · simp [h₁]
end Comparator
end ChanPak
