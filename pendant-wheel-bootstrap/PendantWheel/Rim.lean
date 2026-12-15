module

public import PendantWheel.Core

@[expose] public section

noncomputable section
open Function Finset
namespace PendantWheel
variable {V : Type} {G : SimpleGraph V} {x y : V}

structure Chain (G : SimpleGraph V) (x y : V) (r : I → V) : Prop where
  inj : Injective r
  first : r 0 = x
  last : r 5 = y
  edge : ∀ i j : I, i.val + 1 = j.val → G.Adj (r i) (r j)

theorem Chain.copy {r : I → V} (h : Chain G x y r) : Copy C G x y r := by
  refine ⟨h.inj, ?_, 0, 5, .inr rfl, h.first, h.last⟩
  have next : ∀ i j : I, j = i + 1 → Plus G x y (r i) (r j) := by
    rintro i _ rfl
    by_cases hi : i = 5
    · subst i; exact .inr (.inr ⟨h.last,h.first⟩)
    · exact .inl (h.edge _ _ (by change i.val + 1 = (i.val + 1) % 6; fin_cases i <;> first | rfl | contradiction))
  intro i j e
  rcases e with e | e
  · exact next i j e
  · exact (next j i e).flip

private def order (i j k : I) := if i = j + 1 then i + k else i - k

set_option maxRecDepth 8000 in
private theorem orient : ∀ i j : I, (j = i + 1 ∨ i = j + 1) →
    order i j 0 = i ∧ order i j 5 = j ∧
    (∀ a b, order i j a = order i j b → a = b) ∧
    ∀ a b : I, a.val + 1 = b.val →
      (order i j b = order i j a + 1 ∨ order i j a = order i j b + 1) := by
  decide +kernel

theorem Copy.chain {r : I → V} (h : Copy C G x y r) :
    ∃ s, Chain G x y s ∧ ∀ k, ∃ i, s k = r i := by
  obtain ⟨i,j,e,hx,hy⟩ := h.hit
  obtain ⟨a,b,c,d⟩ := orient i j e
  refine ⟨r ∘ order i j, ⟨h.inj.comp (fun {_ _} => c _ _), congrArg r a |>.trans hx,
    congrArg r b |>.trans hy, ?_⟩, fun k => ⟨_,rfl⟩⟩
  intro k l kl
  rcases h.edges (show C.Adj _ _ from d k l kl) with t | ⟨u,v⟩ | ⟨u,v⟩
  · exact t
  · have hk := c k 0 ((h.inj (u.trans hx.symm)).trans a.symm)
    have hl := c l 5 ((h.inj (v.trans hy.symm)).trans b.symm)
    rw [hk,hl] at kl; contradiction
  · have hk := c k 5 ((h.inj (u.trans hy.symm)).trans b.symm)
    rw [hk] at kl; change 5 + 1 = l.val at kl; omega

def Universal (G : SimpleGraph V) (a : V) := ∀ b, a ≠ b → G.Adj a b

theorem Universal.mono {K : SimpleGraph V} {a : V} (h : Universal G a) (le : G ≤ K) :
    Universal K a := fun b ne => le (h b ne)

def pack (a z : V) (r : I → V) : Option (Option I) → V
  | none => z
  | some none => a
  | some (some i) => r i

theorem assemble {a z : V} {r : I → V} (inj : Injective r)
    (az : a ≠ z) (ar : ∀ i, a ≠ r i) (zr : ∀ i, z ≠ r i)
    (leaf : Plus G x y a z) (spoke : ∀ i, Plus G x y a (r i))
    (cycle : ∀ ⦃i j⦄, C.Adj i j → Plus G x y (r i) (r j))
    (hit : ∃ i j, F.Adj i j ∧ pack a z r i = x ∧ pack a z r j = y) :
    (step F G).Adj x y := by
  refine .inr ⟨pack a z r, ?_, ?_, hit⟩
  · rintro (_|(_|i)) (_|(_|j)) e <;> simp only [pack] at e <;>
      first | rfl | exact False.elim (az e) | exact False.elim (az e.symm)
            | exact False.elim (ar _ e) | exact False.elim (ar _ e.symm)
            | exact False.elim (zr _ e) | exact False.elim (zr _ e.symm)
            | exact congrArg rim (inj e)
  · rintro (_|(_|i)) (_|(_|j)) e
    · exact False.elim e
    · exact leaf.flip
    · change some j = (none : Option I) at e; contradiction
    · exact leaf
    · exact False.elim e
    · exact spoke j
    · change some i = (none : Option I) at e; contradiction
    · exact (spoke i).flip
    · exact cycle e

theorem liftRim [Fintype V] (size : 8 ≤ Fintype.card V) {a : V} (u : Universal G a)
    {r : I → V} (h : Chain G x y r) (avoid : ∀ i, a ≠ r i) :
    (step F G).Adj x y := by
  let f : Option I → V := fun i => pack a a r (some i)
  have : ¬ Surjective f := by
    intro hs
    have := Fintype.card_le_of_surjective f hs
    simp [I] at this
    omega
  unfold Surjective at this
  push Not at this
  obtain ⟨z,hz⟩ := this
  refine assemble h.inj (show a ≠ z from hz none) avoid
    (fun i => (hz (some i)).symm) (.inl (u z (hz none)))
    (fun i => .inl (u _ (avoid i))) h.copy.edges ?_
  exact ⟨rim 0,rim 5,show C.Adj 0 5 from .inr rfl,h.first,h.last⟩

/-- First complete the copy. Then reuse the same wheel with any missing neighbor
as the pendant vertex. -/
theorem twoRounds {f} (w : Copy F G x y f) :
    Universal (step F (step F G)) (f hub) := by
  have done : (step F G).Adj x y := .inr ⟨_,w⟩
  have edges : ∀ ⦃i j⦄, F.Adj i j → (step F G).Adj (f i) (f j) := by
    intro i j e
    rcases w.edges e with t | ⟨t,s⟩ | ⟨t,s⟩
    · exact .inl t
    · rw [t,s]; exact done
    · rw [t,s]; exact done.symm
  intro z ne
  by_cases hz : (step F G).Adj (f hub) z
  · exact .inl hz
  have sp (i : I) : (step F G).Adj (f hub) (f (rim i)) :=
    edges (show F.Adj hub (rim i) from trivial)
  refine assemble (r := f ∘ rim) (w.inj.comp (by intro i j e; simpa [rim] using e))
    ne (fun i => (sp i).ne) (fun i e => hz (e.symm ▸ sp i))
    (.inr (.inl ⟨rfl,rfl⟩)) (fun i => .inl (sp i)) ?_ ⟨hub,none,rfl,rfl,rfl⟩
  intro i j e
  exact .inl (edges (show F.Adj (rim i) (rim j) from e))

theorem extract {f} (w : Copy F G x y f) (miss : ¬ G.Adj x y)
    (u : Universal G (f hub)) :
    ∃ r, Chain G x y r ∧ ∀ i, f hub ≠ r i := by
  have ne : x ≠ y := (show (step F G).Adj x y from .inr ⟨_,w⟩).ne
  have nx : f hub ≠ x := fun e => miss (e ▸ u y (by rwa [e]))
  have ny : f hub ≠ y := fun e => miss (e ▸ (u x (by rw [e]; exact ne.symm)).symm)
  have c : Copy C G x y (f ∘ rim) := by
    refine ⟨w.inj.comp (by intro i j e; simpa [rim] using e),
      fun {i j} e => w.edges (show F.Adj (rim i) (rim j) from e), ?_⟩
    obtain ⟨(_|(_|i)), (_|(_|j)), e, a, b⟩ := w.hit
    · exact False.elim e
    · contradiction
    · change some j = (none : Option I) at e; contradiction
    · contradiction
    · contradiction
    · contradiction
    · change some i = (none : Option I) at e; contradiction
    · contradiction
    · exact ⟨i,j,e,a,b⟩
  obtain ⟨s,h,hs⟩ := c.chain
  refine ⟨s,h,fun i e => ?_⟩
  obtain ⟨j,ej⟩ := hs i
  have bad : hub = rim j := w.inj (e.trans ej)
  simp [hub,rim] at bad

end PendantWheel
