module

public import Shen.Long.Halving.Order
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace BrualdiShen.Long.Halving
open Finset

/-- I indexes a column together with a pair of matching copies. Label
both sides by X. The Boolean distinguishes even identical parallel copies. -/
abbrev Edge (I X : Type*) := Bool × I × X

variable {I X : Type*} (F : Bool → I → Equiv.Perm X)

def dst (e : Edge I X) : X := F e.1 e.2.1 e.2.2

/-- Follow the common tail, then follow the common head backwards. -/
def step : Equiv.Perm (Edge I X) where
  toFun
    | (true,i,x) => (false,i,x)
    | (false,i,x) => (true,i,(F true i).symm (F false i x))
  invFun
    | (false,i,x) => (true,i,x)
    | (true,i,x) => (false,i,(F false i).symm (F true i x))
  left_inv := by rintro ⟨_ | _,i,x⟩ <;> simp
  right_inv := by rintro ⟨_ | _,i,x⟩ <;> simp

theorem step_flip (e : Edge I X) : (step F e).1 = !e.1 := by
  rcases e with ⟨_ | _,i,x⟩ <;> rfl

def Free (s : Finset (Edge I X)) : Prop := ∀ e ∈ s, step F e ∉ s

theorem tails {s : Finset (Edge I X)} (hs : Free F s) : Set.InjOn (fun a : Edge I X => a.2) s := by
  rintro ⟨b,x⟩ hb ⟨c,y⟩ hc h
  change x = y at h
  subst y
  cases b <;> cases c
  · rfl
  · exact False.elim (hs _ hc hb)
  · exact False.elim (hs _ hb hc)
  · rfl

theorem heads {s : Finset (Edge I X)} (hs : Free F s) :
    Set.InjOn (fun e : Edge I X => (e.2.1, dst F e)) s := by
  rintro ⟨b,i,x⟩ hx ⟨c,j,y⟩ hy he
  obtain ⟨hij,h⟩ := Prod.mk.inj he
  change i = j at hij
  subst j
  change F b i x = F c i y at h
  have aux (a b : X) (he : F false i a = F true i b) :
      step F (false,i,a) = (true,i,b) := by simp [step,he]
  cases b <;> cases c
  · rw [(F false i).injective h]
  · exact False.elim (hs _ hx (by rw [aux x y h]; exact hy))
  · exact False.elim (hs _ hy (by rw [aux y x h.symm]; exact hx))
  · rw [(F true i).injective h]

/-- Complete by exchanging images. Previously fixed edges avoid both
images by tail and head injectivity. -/
theorem complete (s : Finset (Edge I X)) (hs : Free F s) :
    ∃ G : I → Equiv.Perm X, ∀ e ∈ s, G e.2.1 e.2.2 = dst F e := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨F false, by simp⟩
  | @insert e s he ih =>
    obtain ⟨G,hG⟩ := ih fun a ha h => hs a (mem_insert_of_mem ha) (mem_insert_of_mem h)
    let i := e.2.1
    let x := e.2.2
    let H := fun j => if j = i then (G j).trans (Equiv.swap (G i x) (dst F e)) else G j
    refine ⟨H, ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simp [H,i,x]
    have hn : a ≠ e := fun h => he (h ▸ ha)
    have ha' : a ∈ insert e s := mem_insert_of_mem ha
    have he' := mem_insert_self e s
    by_cases h : a.2.1 = i
    · have hx : G i a.2.2 ≠ G i x := fun eq => hn (tails F hs ha' he'
        (Prod.ext h ((G i).injective eq)))
      have hd : G i a.2.2 ≠ dst F e := by
        rw [← h,hG a ha]
        exact fun eq => hn (heads F hs ha' he' (Prod.ext h eq))
      have hh := hG a ha
      rw [h] at hh
      rw [h]
      simp only [H, ↓reduceIte, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx hd]
      exact hh
    · simpa [H,h] using hG a ha

end BrualdiShen.Long.Halving
