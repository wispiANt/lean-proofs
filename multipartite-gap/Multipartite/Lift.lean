module
public import Multipartite.Graph
public import Multipartite.Basic
@[expose] public section
namespace Gap

namespace Lift
variable {r : ℕ}

-- Each clone carries a residue. The sum of two residues gets priority
-- among the colors for which the two clones agree on a label.
noncomputable def pick (j : Fin r) (P : Fin r → Prop) : Fin r := by
  classical
  exact if P j then j else if h : ∃ c, P c then h.choose else j

theorem pick_of {j : Fin r} {P : Fin r → Prop} (h : P j) : pick j P = j := by
  classical
  simp [pick, h]

theorem pick_spec {j : Fin r} {P : Fin r → Prop} (h : ∃ c, P c) : P (pick j P) := by
  classical
  unfold pick
  split
  · assumption
  · exact h.choose_spec

end Lift

open Lift in
theorem lift {k r n : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) {V L : Type} [Finite V]
    (p : V → Fin k) (hp : Function.Surjective p) (W : V → Finset L) (C : L → Fin r)
    (uniq : ∀ x, Set.InjOn C ↑(W x))
    (cross : ∀ x y, p x ≠ p y → ∃ a ∈ W x, a ∈ W y)
    (homit : ∀ i c, ∃ x, p x = i ∧ ∀ a ∈ W x, C a ≠ c)
    (lower : ∀ S : Finset L, (∀ x, ∃ a ∈ S, a ∈ W x) → n ≤ S.card) :
    ∃ G : Graph k r, G.Spanning ∧ n ≤ G.cost := by
  classical
  let : NeZero r := ⟨by omega⟩
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  -- A label shared across parts forces its use at its own color.
  let forced (x : V) (c : Fin r) (a : L) :=
    a ∈ W x ∧ C a = c ∧ ∃ y, p x ≠ p y ∧ a ∈ W y
  let ok (x : V) (c : Fin r) (a : L) :=
    a ∈ W x ∧ ∀ b, forced x c b → b = a
  let good (x : V) (c : Fin r) (a : L) :=
    ok x c a ∧ ∃ y, p x ≠ p y ∧ ok y c a
  have shared (x : V) (a : L) (hx : a ∈ W x) : ok x (C a) a :=
    ⟨hx, fun _ hb => uniq x hb.1 hx hb.2.1⟩
  have avail (x : V) (c : Fin r) : ∃ a, good x c a := by
    by_cases h : ∃ a, forced x c a
    · obtain ⟨a, hx, rfl, y, hxy, hy⟩ := h
      exact ⟨a, shared x a hx, y, hxy, shared y a hy⟩
    · obtain ⟨i, hi⟩ := exists_ne (p x)
      obtain ⟨y, hy, ho⟩ := homit i c
      have hxy : p x ≠ p y := hy.symm ▸ hi.symm
      obtain ⟨a, ha, hb⟩ := cross x y hxy
      exact ⟨a, ⟨ha, fun b hf => (h ⟨b, hf⟩).elim⟩, y, hxy,
        hb, fun b hf => (ho b hf.1 hf.2.1).elim⟩
  choose base base_good using avail
  let A (x : V) (c : Fin r) := {a : L // good x c a}
  have (x : V) (c : Fin r) : Finite (A x c) :=
    Finite.of_injective (fun a : A x c => (⟨a.val, a.property.1.1⟩ : ↥(W x)))
      (fun _ _ e => Subtype.ext (congrArg (fun a : ↥(W x) => a.val) e))
  -- A clone records a simultaneous choice of good labels, one for each color.
  let X := (Σ x : V, ∀ c : Fin r, A x c) × Fin r
  let clone (x : V) : X := (⟨x, fun c => ⟨base x c, base_good x c⟩⟩, 0)
  let part (u : X) := p u.1.1
  let label (u : X) (c : Fin r) := (u.1.2 c).val
  let edge (u v : X) := pick (u.2 + v.2) (fun c => label u c = label v c)
  have agree (u v : X) (h : part u ≠ part v) :
      label u (edge u v) = label v (edge u v) := by
    obtain ⟨a, hu, hv⟩ := cross _ _ h
    apply pick_spec (P := fun c => label u c = label v c)
    exact ⟨C a, ((u.1.2 (C a)).property.1.2 a ⟨hu, rfl, _, h, hv⟩).symm.trans
      ((v.1.2 (C a)).property.1.2 a ⟨hv, rfl, _, h.symm, hu⟩)⟩
  let G : Graph k r := {
    V := X
    part := part
    onto := by
      intro i
      obtain ⟨x, hx⟩ := hp i
      exact ⟨clone x, hx⟩
    color := edge
    symm := by
      intro u v
      unfold edge
      rw [add_comm]
      exact congrArg _ (funext fun _ => propext eq_comm) }
  refine ⟨G, ?_, ?_⟩
  · intro u c
    change X at u
    obtain ⟨hu, y, hxy, hy⟩ := (u.1.2 c).property
    -- Choose the opposite endpoint with a matching label and complementary residue.
    let b : A y c := ⟨label u c, hy, u.1.1, hxy.symm, hu⟩
    let v : X := (⟨y, Function.update (fun d => ⟨base y d, base_good y d⟩ : ∀ d, A y d) c b⟩,
      c - u.2)
    refine ⟨v, hxy, ?_⟩
    change edge u v = c
    unfold edge
    have hs : u.2 + v.2 = c := add_sub_cancel _ _
    rw [hs]
    apply pick_of
    simp [label, v, b]
  · have path (c : Fin r) (u v : X) (h : G.Reach c u v) : label u c = label v c := by
      induction h with
      | refl => rfl
      | tail _ e ih =>
        apply ih.trans
        rw [← e.2]
        exact agree _ _ e.1
    obtain ⟨S, hs, he⟩ := G.exists_min hr
    let f (q : Fin r × G.V) := label q.2 q.1
    rw [← he]
    apply le_trans (lower (S.image f) _) Finset.card_image_le
    intro x
    obtain ⟨q, hq, h⟩ := hs (clone x)
    refine ⟨f q, Finset.mem_image_of_mem _ hq, ?_⟩
    unfold f
    rw [path _ _ _ h]
    exact (base_good x q.1).1.1
end Gap
