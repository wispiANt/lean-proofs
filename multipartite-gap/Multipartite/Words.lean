module
public import Multipartite.Basic
@[expose] public section
namespace Gap.Graph
open Finset Relation
variable {k r : ℕ} (G : Graph k r)
theorem reverse {c x y} (h : G.Reach c x y) : G.Reach c y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨e.1.symm, (G.symm _ _).trans e.2⟩ ih

noncomputable def rep (c : Fin r) (x : G.V) :=
  @Classical.choose G.V (G.Reach c x) ⟨x, .refl⟩

theorem rep_reach (c x) : G.Reach c (G.rep c x) x :=
  G.reverse (@Classical.choose_spec G.V (G.Reach c x) ⟨x, .refl⟩)

theorem rep_eq {c x y} (h : G.Reach c x y) : G.rep c x = G.rep c y := by
  have e : G.Reach c x = G.Reach c y := by
    funext z
    exact propext ⟨fun a => (G.reverse h).trans a, fun a => h.trans a⟩
  unfold rep
  congr 1

open scoped Classical
noncomputable def word (x : G.V) : Finset (Fin r × G.V) :=
  univ.image (fun c => (c, G.rep c x))

theorem size (x) : (G.word x).card = r := by
  unfold word
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem meet {x y} (h : G.part x ≠ G.part y) :
    (G.word x ∩ G.word y).Nonempty := by
  let c := G.color x y
  exact ⟨(c,G.rep c x), mem_inter.mpr
    ⟨mem_image.mpr ⟨c,mem_univ _,rfl⟩,
      mem_image.mpr ⟨c,mem_univ _,Prod.ext rfl (G.rep_eq (.single ⟨h,rfl⟩)).symm⟩⟩⟩

theorem hit {S : Finset (Fin r × G.V)} (h : ∀ y, (S ∩ G.word y).Nonempty) :
    G.cost ≤ S.card := by
  apply G.cost_le
  intro y
  obtain ⟨p,hp⟩ := h y
  obtain ⟨a,b⟩ := mem_inter.mp hp
  obtain ⟨c,_,rfl⟩ := mem_image.mp b
  exact ⟨_, a, G.rep_reach c y⟩

theorem endpoints {x y} (h : G.part x ≠ G.part y) :
    G.cost + (G.word x ∩ G.word y).card ≤ 2*r := by
  have h₁ : G.cost ≤ (G.word x ∪ G.word y).card := by
    apply G.hit
    intro z
    by_cases hz : G.part x = G.part z
    · obtain ⟨p,hp⟩ := G.meet (x := y) (y := z) (by grind)
      exact ⟨p, inter_subset_inter (subset_union_right) (Subset.refl _) hp⟩
    · obtain ⟨p,hp⟩ := G.meet hz
      exact ⟨p, inter_subset_inter (subset_union_left) (Subset.refl _) hp⟩
  have := card_union_add_card_inter (G.word x) (G.word y)
  rw [G.size,G.size] at this
  omega

theorem bound (hk : 2 ≤ k) : G.cost ≤ 2*r-1 := by
  obtain ⟨x,hx⟩ := G.onto ⟨0, by omega⟩
  obtain ⟨y,hy⟩ := G.onto ⟨1, by omega⟩
  have h : G.part x ≠ G.part y := by rw [hx,hy]; simp
  have := G.endpoints h
  have := card_pos.mpr (G.meet h)
  omega
end Gap.Graph
