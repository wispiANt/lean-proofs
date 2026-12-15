module

public import Lee.Partition
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Finset Function

structure Grid (Y L : Type) [Fintype Y] [DecidableEq L] (q R : ℕ) where
  lines : Finset L
  through : Y → Finset L
  sub : ∀ y, through y ⊆ lines
  size : ∀ y, (through y).card = q
  unique : ∀ y z, y ≠ z → (through y ∩ through z).card ≤ 1
  regular : ∀ l ∈ lines, (univ.filter fun y => l ∈ through y).card = R

namespace Grid

variable {q R m : ℕ}

abbrev Point (m q R : ℕ) := Fin m × (Fin q → Fin R)
abbrev Line (m q R : ℕ) := Fin q × Point m q R

def project (o : Fin R) (y : Point m q R) (j : Fin q) : Line m q R :=
  (j,y.1,update y.2 j o)

lemma project_inj (o : Fin R) (y : Point m q R) : Injective (project o y) :=
  fun _ _ h => congrArg Prod.fst h

lemma two_lines (o : Fin R) (y z : Point m q R) {i j : Fin q}
    (hi : project o y i = project o z i) (hj : project o y j = project o z j)
    (hne : i ≠ j) : y = z := by
  simp only [project, Prod.mk.injEq] at hi hj
  apply Prod.ext hi.2.1
  funext a
  by_cases ha : a = i
  · subst a
    simpa [update_of_ne hne] using congrFun hj.2.2 i
  · simpa [update_of_ne ha] using congrFun hi.2.2 a

lemma line_fiber (o : Fin R) (y : Point m q R) (j : Fin q) :
    (univ.filter fun z : Point m q R => project o y j ∈ univ.image (project o z)).card = R := by
  let f := fun a : Fin R => (y.1,update y.2 j a)
  have hf : Injective f := by
    intro a b h
    simpa [f] using congrArg (fun z : Point m q R => z.2 j) h
  have he : (univ.filter fun z : Point m q R => project o y j ∈ univ.image (project o z)) =
      univ.image f := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i,h⟩
      have hi : i = j := congrArg Prod.fst h
      subst i
      simp only [project, Prod.mk.injEq] at h
      refine ⟨z.2 j, Prod.ext h.2.1.symm ?_⟩
      change update y.2 j (z.2 j) = z.2
      funext a
      by_cases ha : a = j
      · simp [ha]
      · simpa [update_of_ne ha] using congrFun h.2.2.symm a
    · rintro ⟨a,rfl⟩
      exact ⟨j,by simp [f,project]⟩
  rw [he, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

def coordinate (m q : ℕ) (o : Fin R) : Grid (Point m q R) (Line m q R) q R where
  lines := univ.biUnion fun y => univ.image (project o y)
  through y := univ.image (project o y)
  sub y := subset_biUnion_of_mem (fun z => univ.image (project o z)) (mem_univ y)
  size y := by rw [card_image_of_injective _ (project_inj o y), card_univ, Fintype.card_fin]
  unique y z h := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    obtain ⟨hb,hb'⟩ := mem_inter.mp hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    obtain ⟨i',_,hi⟩ := mem_image.mp ha'
    obtain ⟨j',_,hj⟩ := mem_image.mp hb'
    have hi' : i' = i := congrArg Prod.fst hi
    have hj' : j' = j := congrArg Prod.fst hj
    subst i' j'
    by_cases he : i = j
    · rw [he]
    exact (h (two_lines o y z hi.symm hj.symm he)).elim
  regular l hl := by
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact line_fiber o y j

lemma balance {Y L : Type} [Fintype Y] [DecidableEq L] (G : Grid Y L q R) :
    G.lines.card * R = Fintype.card Y * q := by
  calc
    _ = ∑ l ∈ G.lines, (univ.filter fun y => l ∈ G.through y).card := by
      rw [sum_congr rfl G.regular]; simp
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]
      have h : ∀ y : Y, (∑ l ∈ G.lines, if l ∈ G.through y then 1 else 0) = q := by
        intro y
        rw [← card_filter, show G.lines.filter (· ∈ G.through y) = G.through y by
          ext l; exact mem_filter.trans ⟨And.right, fun h => ⟨G.sub y h,h⟩⟩, G.size]
      simp [h]

end Grid
end Lee
