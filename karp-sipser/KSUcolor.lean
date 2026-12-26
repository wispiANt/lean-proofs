module
public import KSUcomponent
@[expose] public section

/-! A maximum cut has the same connected components as the whole graph.
Otherwise flipping a component would strictly enlarge the cut. -/
namespace U
open Finset KS

private def crossing {V : Type} (Q : Finset (V × V)) (f : V → Bool) :=
  Q.filter (fun e => f e.1 ≠ f e.2)

private theorem spanning_cut {V : Type} [DecidableEq V] (Q : Finset (V × V)) :
    ∃ f : V → Bool, ∀ Y : Finset V,
      (∀ e ∈ crossing Q f, e.1 ∈ Y ↔ e.2 ∈ Y) → ∀ e ∈ Q, e.1 ∈ Y ↔ e.2 ∈ Y := by
  classical
  let F := Q.powerset.filter (fun T => ∃ f, T = crossing Q f)
  have valid (g : V → Bool) : crossing Q g ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),g,rfl⟩
  obtain ⟨T,ht,mx⟩ := exists_max_image F Finset.card ⟨_,valid (fun _ => false)⟩
  obtain ⟨f,rfl⟩ := (mem_filter.mp ht).2
  refine ⟨f,?_⟩
  intro Y cl e he
  let g := fun x => if x ∈ Y then !(f x) else f x
  have sub : crossing Q f ⊆ crossing Q g := by
    intro a ha
    obtain ⟨q,d⟩ := mem_filter.mp ha
    have eq := cl a ha
    refine mem_filter.mpr ⟨q,?_⟩
    by_cases h : a.2 ∈ Y <;> simp [g,eq,h,d]
  have eq := eq_of_subset_of_card_le sub (mx _ (valid g))
  by_cases d : f e.1 = f e.2
  · by_contra no
    have yes : e ∈ crossing Q g := by
      refine mem_filter.mpr ⟨he,?_⟩
      by_cases a : e.1 ∈ Y <;> by_cases b : e.2 ∈ Y <;> simp [g,a,b,d] at no ⊢
    rw [← eq] at yes
    exact (mem_filter.mp yes).2 d
  exact cl e (mem_filter.mpr ⟨he,d⟩)

open scoped Classical in
theorem color_bound {V : Type} [LinearOrder V] (E : V → V → Prop)
    (sym : KS.rev E = E) (X : Finset V) (L : ℕ)
    (far : ∀ Y ⊆ X, Y.Nonempty → (∀ i ∈ X, ∀ j ∈ X, E i j → (i ∈ Y ↔ j ∈ Y)) → L ≤ Y.card) :
    ∃ f : V → Bool, L*((((X ×ˢ X).filter (fun e => e.1 < e.2 ∧ E e.1 e.2 ∧ f e.1 = f e.2))).card +
      X.card) ≤ L*((X ×ˢ X).filter (fun e => e.1 < e.2 ∧ E e.1 e.2)).card + X.card := by
  let Q := (X ×ˢ X).filter fun e => e.1 < e.2 ∧ E e.1 e.2
  obtain ⟨f,hf⟩ := spanning_cut Q
  refine ⟨f,?_⟩
  have inc : ∀ e ∈ crossing Q f, e.1 ∈ X ∧ e.2 ∈ X :=
    fun _ he => mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1
  have b := component_aux (crossing Q f) X L inc (by
    intro Y sub hn cl
    apply far Y sub hn
    intro i hi j hj e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact hf Y cl (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt,e⟩)
    · rw [eq]
    have e' : E j i := by rw [← sym]; exact e
    exact (hf Y cl (j,i) (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,gt,e'⟩)).symm)
  have decomp : ((X ×ˢ X).filter (fun e => e.1 < e.2 ∧ E e.1 e.2 ∧ f e.1 = f e.2)).card +
      (crossing Q f).card = Q.card := by
    have h := card_filter_add_card_filter_not (s := Q) (fun e => f e.1 = f e.2)
    simpa only [crossing,Q,filter_filter,and_assoc,ne_eq] using h
  rw [Nat.mul_comm X.card, Nat.mul_comm (crossing Q f).card] at b
  change _ ≤ L * Q.card + X.card
  rw [Nat.mul_add,← decomp,Nat.mul_add]
  omega

end U
