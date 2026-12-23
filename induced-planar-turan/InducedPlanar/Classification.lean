module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Copy

@[expose] public section

open SimpleGraph

namespace PlanarTuran
variable {V : Type*} (F : SimpleGraph V)

/-- Gaps between the components give an induced embedding of any finite
linear forest into the natural-number ray. -/
def LinearOn (s : Set V) : Prop :=
  ∃ f : V → ℕ, Set.InjOn f s ∧ ∀ x ∈ s, ∀ y ∈ s,
    F.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x

def Universal (v : V) : Prop := ∀ x, x ≠ v → F.Adj v x

def Small (s : Set V) : Prop :=
  ∀ t : Finset V, (t : Set V) ⊆ s → ¬ F.IsNIndepSet 3 t

def InClass : Prop :=
  LinearOn F Set.univ ∨ ∃ v, Universal F v ∧
    LinearOn F {x | x ≠ v} ∧ Small F {x | x ≠ v}

variable {F}

/-- In a claw-free, K4-free graph with two universal vertices, deleting
one leaves a star with at most two leaves. -/
theorem two_hubs {a b : V} (ha : Universal F a) (hb : Universal F b)
    (hab : a ≠ b) (hc : F.CliqueFree 4) (hs : Small F {x | x ≠ a}) :
    LinearOn F {x | x ≠ a} := by
  classical
  let s : Set V := {x | x ≠ a ∧ x ≠ b}
  have hi : F.IsIndepSet s := by
    intro x hx y hy hxy he
    apply hc {a,b,x,y}
    refine ⟨?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      refine ⟨⟨⟨isClique_singleton _, ?_⟩, ?_⟩, ?_⟩
      · rintro _ rfl _; exact he
      · exact fun z _ h => hb z h.symm
      · exact fun z _ h => ha z h.symm
    · exact Finset.card_eq_four.mpr ⟨a,b,x,y,hab,hx.1.symm,hy.1.symm,
        hx.2.symm,hy.2.symm,hxy,rfl⟩
  have thin (x y z : V) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
      (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
    by_contra hyz
    have hsub : (↑({x,y,z} : Finset V) : Set V) ⊆ s := by
      intro w hw
      simp at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    exact hs {x,y,z} (fun _ h => (hsub h).1)
      ⟨fun _ hu _ hv huv => hi (hsub hu) (hsub hv) huv,
       Finset.card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩⟩
  obtain ⟨f,hf,hr⟩ : ∃ f : V → ℕ, Set.InjOn f s ∧ ∀ x ∈ s, f x = 0 ∨ f x = 2 := by
    by_cases h : s.Nonempty
    · obtain ⟨z,hz⟩ := h
      refine ⟨fun x => if x = z then 0 else 2, ?_, by intro x _; dsimp; split <;> simp⟩
      intro x hx y hy he
      dsimp at he
      split at he <;> split at he <;> first | omega | grind
    · exact ⟨fun _ => 0, fun x hx => (h ⟨x,hx⟩).elim, fun _ _ => .inl rfl⟩
  refine ⟨fun x => if x = b then 1 else f x, ?_, ?_⟩
  · intro x hx y hy he
    change x ≠ a at hx
    change y ≠ a at hy
    dsimp at he
    split at he <;> split at he
    · grind
    · rename_i _ h
      have := hr y ⟨hy,h⟩
      omega
    · rename_i h _
      have := hr x ⟨hx,h⟩
      omega
    · exact hf ⟨hx,by assumption⟩ ⟨hy,by assumption⟩ he
  · intro x hx y hy
    change x ≠ a at hx
    change y ≠ a at hy
    by_cases ex : x = b
    · subst x
      by_cases ey : y = b
      · subst y; simp
      · have := hr y ⟨hy,ey⟩
        simp only [hb y ey, ite_true, eq_self, ite_eq_right ey, true_iff]
        omega
    · have rx := hr x ⟨hx,ex⟩
      by_cases ey : y = b
      · subst y
        simp only [(hb x ex).symm, ite_true, eq_self, ite_eq_right ex, true_iff]
        omega
      have ry := hr y ⟨hy,ey⟩
      have hn : ¬ F.Adj x y := fun e => hi ⟨hx,ex⟩ ⟨hy,ey⟩ e.ne e
      simp only [ite_eq_right ex, ite_eq_right ey, hn, false_iff]
      omega

/-- The only structure needed from the two-hub path join is that hub
preimages are universal and the remaining positions induce a path subset. -/
theorem inClass_of_join {m : ℕ} (p : V → Fin 2 ⊕ Fin m) (hinj : Function.Injective p)
    (hub : ∀ a i, p a = .inl i → Universal F a)
    (spine : ∀ x y i j, p x = .inr i → p y = .inr j →
      (F.Adj x y ↔ (pathGraph m).Adj i j))
    (hc : F.CliqueFree 4) (hf : ∀ a, Small F (F.neighborSet a)) :
    InClass F := by
  have lin (s : Set V) (h : ∀ x ∈ s, ∀ i, p x ≠ .inl i) : LinearOn F s := by
    let f : V → ℕ := fun x => (p x).elim (fun _ => 0) Fin.val
    have pos (x) (hx : x ∈ s) : ∃ i : Fin m, p x = .inr i ∧ f x = i.val := by
      cases e : p x with
      | inl i => exact (h x hx i e).elim
      | inr i => exact ⟨i,rfl,by simp [f,e]⟩
    refine ⟨f, ?_, ?_⟩
    · intro x hx y hy he
      obtain ⟨i,hi,ei⟩ := pos x hx
      obtain ⟨j,hj,ej⟩ := pos y hy
      apply hinj
      rw [hi,hj,Fin.ext (ei.symm.trans (he.trans ej))]
    · intro x hx y hy
      obtain ⟨i,hi,ei⟩ := pos x hx
      obtain ⟨j,hj,ej⟩ := pos y hy
      rw [spine x y i j hi hj, pathGraph_adj, ei, ej]
  by_cases h : ∃ a i, p a = .inl i
  · obtain ⟨a,i,hi⟩ := h
    have ha := hub a i hi
    have hs : Small F {x | x ≠ a} := fun t ht => hf a t (fun x hx => ha x (ht hx))
    refine .inr ⟨a,ha,?_,hs⟩
    by_cases h' : ∃ b, b ≠ a ∧ ∃ j, p b = .inl j
    · obtain ⟨b,hb,j,hj⟩ := h'
      exact two_hubs ha (hub b j hj) hb.symm hc hs
    · exact lin _ (fun x hx i he => h' ⟨x,hx,i,he⟩)
  · exact .inl (lin _ (fun x _ i he => h ⟨x,i,he⟩))

end PlanarTuran
