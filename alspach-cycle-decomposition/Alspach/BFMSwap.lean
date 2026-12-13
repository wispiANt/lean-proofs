module

public import Alspach.BFMExt

@[expose] public section

/-!
# BFM, part 6: moving a decomposition between the two views of a graph

* `swapHD`: an isomorphism `f : Γ(α, k, c) → Γ(α', k', c')` that sends first-kind edges to
  second-kind edges and back carries a Hamilton decomposition across (colour classes are kept;
  property P of the image is a hypothesis on first-kind edges of the source).
* `lemma1_row`: BFM Lemma 1 keeps the colours of the old first-kind edges, so a "row property"
  (both colours on a first-kind edge in a given set of rows) survives the insertion of columns.
* `conn_of_chain`: connectivity of one colour from a walk through all vertices.
-/

namespace Alspach
namespace BFM

theorem count_rot (x y z w : Bool) (h : [x, y, z, w].count true = 2) :
    [z, w, x, y].count true = 2 := by
  revert h; cases x <;> cases y <;> cases z <;> cases w <;> decide

section Swap

variable {α k α' k' : ℕ} [NeZero k] [NeZero k'] {c : ZMod k} {c' : ZMod k'}

theorem swap_step (H : HD α k c) (f : Vx α k → Vx α' k') (g : Vx α' k' → Vx α k)
    (hgf : ∀ v, g (f v) = v)
    (hA : ∀ v, f (A v) = B c' (f v)) (hB : ∀ v, f (B c v) = A (f v)) {b : Bool}
    {x y : Vx α k} (h : Step c H.cA H.cB b x y) :
    Step c' (fun w => H.cB (g w)) (fun w => H.cA (g w)) b (f x) (f y) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hA x, by simp only [hgf]; exact h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hA y, by simp only [hgf]; exact h⟩))
  · exact Or.inl ⟨hB x, by simp only [hgf]; exact h⟩
  · exact Or.inr (Or.inl ⟨hB y, by simp only [hgf]; exact h⟩)

/-- Transport of a Hamilton decomposition along an isomorphism that swaps the edge kinds. -/
def swapHD (H : HD α k c) (f : Vx α k → Vx α' k') (g : Vx α' k' → Vx α k)
    (hgf : ∀ v, g (f v) = v) (hfg : ∀ w, f (g w) = w)
    (hA : ∀ v, f (A v) = B c' (f v)) (hB : ∀ v, f (B c v) = A (f v))
    (hw : ∀ b, ∃ v, (f v).1.val + 1 = α' ∧ H.cA v = b) : HD α' k' c' where
  cA w := H.cB (g w)
  cB w := H.cA (g w)
  deg := by
    intro w
    have e1 : g (Ai w) = Bi c (g w) := by
      have h1 : A (f (Bi c (g w))) = w := by rw [← hB, B_Bi, hfg]
      have h2 := congrArg Ai h1
      rw [Ai_A] at h2
      rw [← h2, hgf]
    have e2 : g (Bi c' w) = Ai (g w) := by
      have h1 : B c' (f (Ai (g w))) = w := by rw [← hA, A_Ai, hfg]
      have h2 := congrArg (Bi c') h1
      rw [Bi_B] at h2
      rw [← h2, hgf]
    simp only [e1, e2]
    exact count_rot _ _ _ _ (H.deg (g w))
  conn := by
    intro b u w
    have key : ∀ y, Reach c H.cA H.cB b (g u) y →
        Reach c' (fun w => H.cB (g w)) (fun w => H.cA (g w)) b (f (g u)) (f y) := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact ih.tail (swap_step H f g hgf hA hB hs)
    have := key _ (H.conn b (g u) (g w))
    rwa [hfg, hfg] at this
  wrap := by
    intro b
    obtain ⟨v, h1, h2⟩ := hw b
    exact ⟨f v, h1, by show H.cA (g (f v)) = b; rw [hgf]; exact h2⟩

end Swap

section Row

variable {m k : ℕ} [NeZero k] {c : ZMod k}

/-- BFM Lemma 1 keeps the old first-kind colours: a row property survives. -/
theorem lemma1_row (H : HD (m + 1) k c) (P : ZMod k → Prop)
    (h : ∀ b, ∃ v : Vx (m + 1) k, P v.2 ∧ H.cA v = b) :
    ∀ b, ∃ v : Vx (m + 3) k, P v.2 ∧ (lemma1 H).cA v = b := by
  intro b
  obtain ⟨y, hy, hb⟩ := h b
  refine ⟨incl y, hy, ?_⟩
  show extA (l1A H) (l1W H) (incl y) = b
  rw [l1_E1 H _ (incl_lt _), proj_incl]
  exact hb

end Row

section Chain

/-- A Boolean check that consecutive vertices of a walk are related. -/
def chainB {V : Type} (R : V → V → Bool) : V → List V → Bool
  | _, [] => true
  | x, y :: l => R x y && chainB R y l

variable {α k : ℕ} [NeZero k] {c : ZMod k} {cA cB : Vx α k → Bool} {b : Bool}

instance (c : ZMod k) (cA cB : Vx α k → Bool) (b : Bool) : DecidableRel (Step c cA cB b) :=
  fun u v => by unfold Step; infer_instance

theorem reach_of_chain : ∀ (l : List (Vx α k)) (x : Vx α k),
    chainB (fun u v => decide (Step c cA cB b u v)) x l = true → ∀ y ∈ l, Reach c cA cB b x y := by
  intro l
  induction l with
  | nil => intro x _ y hy; simp at hy
  | cons z l ih =>
    intro x hc y hy
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Relation.ReflTransGen.single hc.1
    · exact (Relation.ReflTransGen.single hc.1).trans (ih z hc.2 y hy)

theorem conn_of_chain (x : Vx α k) (l : List (Vx α k))
    (hc : chainB (fun u v => decide (Step c cA cB b u v)) x l = true)
    (hall : ∀ v, v = x ∨ v ∈ l) : ∀ u v, Reach c cA cB b u v := by
  have r : ∀ u, Reach c cA cB b x u := by
    intro u
    rcases hall u with rfl | hu
    · exact Relation.ReflTransGen.refl
    · exact reach_of_chain l x hc u hu
  intro u v
  exact (r u).symm'.trans (r v)

end Chain

end BFM
end Alspach
