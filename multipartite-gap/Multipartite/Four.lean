module
public import Multipartite.Graph

@[expose] public section
namespace Gap.Four

def word : Fin 14 → Fin 4 → ℕ :=
  ![![0,0,3,0], ![0,3,2,0], ![0,4,0,2], ![1,1,1,3], ![1,2,1,1],
    ![1,4,4,1], ![2,0,0,0], ![3,1,1,2], ![4,0,0,4], ![4,1,2,1],
    ![0,0,1,1], ![1,1,0,0], ![1,0,2,2], ![4,4,1,0]]

def part (i : Fin 14) : Fin 3 :=
  if i.val < 10 then 0 else if i.val < 12 then 1 else 2

def color (x y : Fin 14) : Fin 4 :=
  if word x 0 = word y 0 then 0 else
  if word x 1 = word y 1 then 1 else
  if word x 2 = word y 2 then 2 else 3

set_option maxHeartbeats 2000000

def exampleGraph : Graph 3 4 where
  V := Fin 14
  part := part
  onto := by change ∀ j, ∃ i, part i = j; decide +kernel
  color := color
  symm := by decide +kernel

theorem compatible : ∀ x y, part x ≠ part y →
    word x (color x y) = word y (color x y) := by decide +kernel

theorem constant {c : Fin 4} {x y : Fin 14} (h : exampleGraph.Reach c x y) :
    word x c = word y c := by
  induction h with
  | refl => rfl
  | @tail a b _ h ih =>
    exact ih.trans (show word a c = word b c from by
      rw [← show color a b = c from h.2]
      exact compatible a b h.1)

/-- Branch on the color used to cover the first remaining vertex. -/
def escapes : ℕ → List (Fin 14) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | n+1, x :: xs => (List.finRange 4).all fun c =>
      escapes n (xs.filter fun y => word y c != word x c)

theorem checked : escapes 4 (List.finRange 14) = true := by decide +kernel

theorem escapes_sound (n : ℕ) (xs : List (Fin 14))
    (h : escapes n xs = true) (S : Finset (Fin 4 × Fin 14)) (hs : S.card ≤ n)
    (cov : ∀ y ∈ xs, ∃ p ∈ S, exampleGraph.Reach p.1 p.2 y) : False := by
  induction n generalizing xs S with
  | zero =>
    cases xs with
    | nil => simp [escapes] at h
    | cons x xs =>
      obtain ⟨p,hp,_⟩ := cov x (by simp)
      exact Nat.not_lt_of_ge hs (Finset.card_pos.mpr ⟨p,hp⟩)
  | succ n ih =>
    cases xs with
    | nil => simp [escapes] at h
    | cons x xs =>
      obtain ⟨p,hp,hx⟩ := cov x (by simp)
      rw [escapes, List.all_eq_true] at h
      apply ih _ (h p.1 (by simp)) (S.erase p) (by rw [Finset.card_erase_of_mem hp]; omega)
      intro y hy
      obtain ⟨hy,hn⟩ := List.mem_filter.mp hy
      obtain ⟨q,hq,hr⟩ := cov y (by simp [hy])
      refine ⟨q, Finset.mem_erase.mpr ⟨?_,hq⟩,hr⟩
      rintro rfl
      exact (bne_iff_ne.mp hn) ((constant hr).symm.trans (constant hx))

theorem lower (S : Finset (Fin 4 × exampleGraph.V)) (h : exampleGraph.Covers S) :
    5 ≤ S.card := by
  by_contra! hs
  exact escapes_sound _ _ checked S (Nat.le_of_lt_succ hs) (fun y _ => h y)


def centers : Finset (Fin 4 × Fin 14) := {(0,10),(0,11),(0,13),(0,6),(0,7)}

theorem upper : exampleGraph.Covers centers := by
  have cert : ∀ y : Fin 14, ∃ x : Fin 14, (0,x) ∈ centers ∧
      (x = y ∨ (part x ≠ part y ∧ color x y = 0) ∨
      ∃ z, (part x ≠ part z ∧ color x z = 0) ∧ (part z ≠ part y ∧ color z y = 0)) := by
    decide +kernel
  intro y
  obtain ⟨x,hx,h⟩ := cert y
  refine ⟨(0,x),hx,?_⟩
  rcases h with rfl | h | ⟨z,hz,hy⟩
  · exact .refl
  · exact .single h
  · exact .tail (.single (show exampleGraph.Adj 0 x z from hz)) hy

theorem cost : exampleGraph.cost = 5 := by
  let T := {n | ∃ S, exampleGraph.Covers S ∧ S.card = n}
  have hm : 5 ∈ T := ⟨centers,upper,by change centers.card = 5; decide +kernel⟩
  change sInf T = 5
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨S,hS,h⟩ := Nat.sInf_mem (show T.Nonempty from ⟨5,hm⟩)
  exact h ▸ lower S hS

end Gap.Four
