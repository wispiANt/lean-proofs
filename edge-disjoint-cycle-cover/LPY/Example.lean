module

public import LPY.Cut

@[expose] public section

/-!
# A strongly connected counterexample on 12 vertices (`k = 3`)

`A = {0..4}` and `B = {5..9}` are complete digraphs; `10` and `11` receive arcs from all of `A`
and send arcs to all of `B`; the only arc from `B` back to `A` is `5 → 0`. Minimum semi-degree
is `4 = 12 / 3`. Each of `10`, `11` needs its own arc into `B`, and edge-disjoint cycles leave
`B` as often as they enter it, but there is only one exit arc.
-/

namespace LPY.Example

abbrev V := Fin 12
def A (v : V) : Bool := v.val < 5
def B (v : V) : Bool := 5 ≤ v.val && v.val < 10
def I (v : V) : Bool := 10 ≤ v.val

def adj (x y : V) : Bool :=
  (x != y && ((A x && A y) || (B x && B y))) ||
  (A x && I y) || (I x && B y) || (x == 5 && y == 0)

def graph : Digraph 12 := ⟨adj, by decide⟩

set_option maxRecDepth 4096 in
theorem minimum_four :
    (∀ v, 4 ≤ semiDegree graph v) ∧ (∃ v, semiDegree graph v = 4) := by
  refine ⟨?_, 1, ?_⟩ <;> decide +kernel

theorem threshold : ∀ v, 12 ≤ 3 * semiDegree graph v := by
  intro v
  have := minimum_four.1 v
  omega

private theorem from_I : ∀ x y, I x = true → adj x y = true →
    enters B (x, y) = true := by decide +kernel

private theorem only_exit : ∀ x y, adj x y = true → exits B (x, y) = true →
    (x, y) = (5, 0) := by decide +kernel

private theorem at_most_one {α : Type} {l : List α} (nd : l.Nodup)
    (a : α) (h : ∀ x ∈ l, x = a) : l.length ≤ 1 := by
  match l with
  | [] => simp
  | [_] => simp
  | x :: y :: ys =>
    have eq : x = y := (h x (by simp)).trans (h y (by simp)).symm
    exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))

private theorem at_least_two {α : Type} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) : 2 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [_] =>
    simp only [List.mem_singleton] at ha hb
    exact False.elim (ne (ha.trans hb.symm))
  | _ :: _ :: _ => simp

/-- Both of `10`, `11` force distinct entries into `B`. All exits are the same ordered pair,
so edge-disjointness permits only one exit. -/
theorem no_cover (cs : List (Cycle graph)) : ¬ Covers cs := by
  rintro ⟨nd, cover⟩
  have upper : (arcs cs).countP (exits B) ≤ 1 := by
    rw [List.countP_eq_length_filter]
    apply at_most_one (nd.sublist List.filter_sublist) (5, 0)
    rintro ⟨x, y⟩ he
    obtain ⟨hm, hx⟩ := List.mem_filter.mp he
    exact only_exit x y (valid_arc cs hm) hx
  have lower : 2 ≤ (arcs cs).countP (enters B) := by
    rw [List.countP_eq_length_filter]
    obtain ⟨y, hy⟩ := cover 10
    obtain ⟨z, hz⟩ := cover 11
    apply at_least_two (a := (10, y)) (b := (11, z))
    · exact List.mem_filter.mpr ⟨hy, from_I 10 y (by decide) (valid_arc cs hy)⟩
    · exact List.mem_filter.mpr ⟨hz, from_I 11 z (by decide) (valid_arc cs hz)⟩
    · intro h
      exact (by decide : (10 : V) ≠ 11) (congrArg Prod.fst h)
  rw [cut_balance B cs] at lower
  omega

private theorem to_zero :
    ∀ u : V, u = 0 ∨ adj u 0 = true ∨ (adj u 5 = true ∧ adj 5 0 = true) := by
  decide +kernel

private theorem from_zero :
    ∀ v : V, v = 0 ∨ adj 0 v = true ∨ (adj 0 10 = true ∧ adj 10 v = true) := by
  decide +kernel

/-- Every vertex reaches `0`, and `0` reaches every vertex. -/
theorem strongly_connected : StronglyConnected graph := by
  intro u v
  have h1 : Relation.ReflTransGen (fun x y => graph.arc x y = true) u 0 := by
    rcases to_zero u with rfl | h | ⟨h, h'⟩
    · exact .refl
    · exact .single h
    · exact .tail (.single (show graph.arc u 5 = true from h))
        (show graph.arc 5 0 = true from h')
  have h2 : Relation.ReflTransGen (fun x y => graph.arc x y = true) 0 v := by
    rcases from_zero v with rfl | h | ⟨h, h'⟩
    · exact .refl
    · exact .single h
    · exact .tail (.single (show graph.arc 0 10 = true from h))
        (show graph.arc 10 v = true from h')
  exact h1.trans h2

end LPY.Example

namespace LPY

theorem strongly_connected_counterexample_proof :
    ∃ G : Digraph 12, StronglyConnected G ∧ (∀ v, 12 ≤ 3 * semiDegree G v) ∧
      ∀ cs : List (Cycle G), ¬ Covers cs :=
  ⟨Example.graph, Example.strongly_connected, Example.threshold, Example.no_cover⟩

theorem not_conjecture92_proof : ¬ Conjecture92 := by
  intro conjecture
  obtain ⟨cs, _, h⟩ := conjecture 3 (by decide) 12 Example.graph Example.threshold
  exact Example.no_cover cs h

end LPY
