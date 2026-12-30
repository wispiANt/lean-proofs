module

public import Spanning.Mark
public import Spanning.PairCore

@[expose] public section
namespace Spanning

/-- Transfer the inductive tournament after deleting the pair. A marked vertex
retains both kinds of neighbor after fewer than k deletions. The neighbors
are unmarked by uniqueness and looplessness. -/
theorem marked_core {n k : Nat} {D : Digraph n} {x y : Fin n} {E : Fin n → Prop}
    (hk : 8 ≤ k) (hn : 2*k+4 ≤ n) (d : Semicomplete D) (h : Strong D (2*k-1))
    (ne : x ≠ y) (single : ∀ i j, E i → E j → i = j) (off : ∀ z, E z → z ≠ x ∧ z ≠ y)
    (ih : ∀ {m : Nat} (f : Fin m → Fin n), m+2 = n →
      (∀ i, f i ≠ x ∧ f i ≠ y) → (∀ i j, f i = f j → i = j) →
      Semicomplete (fun i j => D (f i) (f j)) → Strong (fun i j => D (f i) (f j)) (2*(k-1)-1) →
      ∃ M, Tournament M ∧ Subgraph M (fun i j => D (f i) (f j)) ∧ Strong M (k-1) ∧
        ∀ i, E (f i) → Mark M (k-1) i) :
    ∃ U : Digraph n, Subgraph U D ∧
      (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → a ≠ b → U a b ∨ U b a) ∧
      (∀ a b, U a b → ¬ U b a) ∧
      (∀ r : List (Fin n), r.Nodup → r.length < k-1 → Crosses U (x :: y :: r)) ∧
      ∀ z, E z → ∀ r : List (Fin n), r.length < k →
        (∃ i, i ≠ x ∧ i ≠ y ∧ i ∉ r ∧ ¬ E i ∧ U i z) ∧
        (∃ j, j ≠ x ∧ j ≠ y ∧ j ∉ r ∧ ¬ E j ∧ U z j) := by
  obtain ⟨m,f,g,size,avoid,gf,fg⟩ := core_labels (by omega) ne
  have inj (i j) (eq : f i = f j) : i = j := by rw [← gf i,eq,gf]
  have hd : Semicomplete (fun i j => D (f i) (f j)) :=
    ⟨fun _ => d.1 _,fun i j ne' => d.2 _ _ (fun e => ne' (inj i j e))⟩
  have strong := core_strong (k := k-1) (D := D) (by omega)
    (by rwa [show 2*(k-1)+1 = 2*k-1 by omega]) f g (by omega) avoid gf fg
  obtain ⟨M,t,sub,str,mark⟩ := ih f size avoid inj hd strong
  obtain ⟨sd,pairs,asym,cuts⟩ := lift_core (D := D) f g avoid gf fg t sub str
  refine ⟨_,sd,pairs,asym,cuts,?_⟩
  intro z ez r len
  have gz := fg z (off z ez).1 (off z ez).2
  have eg : E (f (g z)) := by rwa [gz]
  obtain ⟨⟨i,hi,iz⟩,⟨j,hj,zj⟩⟩ := mark (g z) eg (r.map g) (by rw [List.length_map]; omega)
  have live (u) (hu : u ∉ r.map g) : f u ∉ r :=
    fun e => hu (List.mem_map.mpr ⟨f u,e,gf u⟩)
  have unmarked (u) (nu : u ≠ g z) : ¬ E (f u) :=
    fun e => nu (inj u (g z) (single _ _ e eg))
  have ni : i ≠ g z := fun e => t.1.1 _ (e ▸ iz)
  have nj : j ≠ g z := fun e => t.1.1 _ (e ▸ zj)
  exact ⟨⟨f i,(avoid i).1,(avoid i).2,live i hi,unmarked i ni,
    by simp only [gf],gz,by rwa [gf]⟩,
    ⟨f j,(avoid j).1,(avoid j).2,live j hj,unmarked j nj,gz,
    by simp only [gf],by rwa [gf]⟩⟩

end Spanning
