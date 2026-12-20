module
public import Multipartite.Graph

@[expose] public section
namespace Gap.Four.Two

def word : Fin 27 → Fin 4 → ℕ :=
  ![![0, 0, 0, 0],
    ![1, 1, 1, 1],
    ![2, 2, 2, 2],
    ![0, 1, 2, 3],
    ![0, 1, 4, 2],
    ![0, 2, 1, 5],
    ![0, 6, 1, 2],
    ![0, 2, 7, 1],
    ![0, 8, 2, 1],
    ![1, 0, 2, 9],
    ![1, 0, 10, 2],
    ![2, 0, 1, 11],
    ![12, 0, 1, 2],
    ![2, 0, 13, 1],
    ![14, 0, 2, 1],
    ![1, 2, 0, 15],
    ![1, 16, 0, 2],
    ![2, 1, 0, 17],
    ![18, 1, 0, 2],
    ![2, 19, 0, 1],
    ![20, 2, 0, 1],
    ![1, 2, 21, 0],
    ![1, 22, 2, 0],
    ![2, 1, 23, 0],
    ![24, 1, 2, 0],
    ![2, 25, 1, 0],
    ![26, 2, 1, 0]]

def part (i : Fin 27) : Fin 2 := if i.val < 3 then 0 else 1

def color (x y : Fin 27) : Fin 4 :=
  if word x 0 = word y 0 then 0 else
  if word x 1 = word y 1 then 1 else
  if word x 2 = word y 2 then 2 else 3

set_option maxHeartbeats 20000000

def exampleGraph : Graph 2 4 where
  V := Fin 27
  part := part
  onto := by change ∀ j, ∃ i, part i = j; decide +kernel
  color := color
  symm := by decide +kernel

theorem compatible : ∀ x y, part x ≠ part y →
    word x (color x y) = word y (color x y) := by decide +kernel

theorem constant {c : Fin 4} {x y : Fin 27} (h : exampleGraph.Reach c x y) :
    word x c = word y c := by
  induction h with
  | refl => rfl
  | @tail a b _ h ih =>
    exact ih.trans (show word a c = word b c from by
      rw [← show color a b = c from h.2]
      exact compatible a b h.1)

/-- Branch on the color used to cover the first remaining vertex. -/
def escapes : ℕ → List (Fin 27) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | n+1, x :: xs => (List.finRange 4).all fun c =>
      escapes n (xs.filter fun y => word y c != word x c)

theorem checked : escapes 5 (List.finRange 27) = true := by decide +kernel

theorem escapes_sound (n : ℕ) (xs : List (Fin 27))
    (h : escapes n xs = true) (S : Finset (Fin 4 × Fin 27)) (hs : S.card ≤ n)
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
    6 ≤ S.card := by
  by_contra! hs
  exact escapes_sound _ _ checked S (Nat.le_of_lt_succ hs) (fun y _ => h y)


def centers : Finset (Fin 4 × Fin 27) := {(0,0),(1,0),(2,0),(3,0),(0,1),(0,2)}

theorem upper : exampleGraph.Covers centers := by
  have cert : ∀ y : Fin 27, ∃ c : Fin 4, ∃ x : Fin 3, (c,x.castLE (by decide)) ∈ centers ∧
      (x.castLE (by decide) = y ∨ (part (x.castLE (by decide)) ≠ part y ∧
        color (x.castLE (by decide)) y = c)) := by
    decide +kernel
  intro y
  obtain ⟨c,x,hx,h⟩ := cert y
  refine ⟨(c,x.castLE (by decide)),hx,?_⟩
  rcases h with rfl | h
  · exact .refl
  · exact .single h

theorem cost : exampleGraph.cost = 6 := by
  let T := {n | ∃ S, exampleGraph.Covers S ∧ S.card = n}
  have hm : 6 ∈ T := ⟨centers,upper,by change centers.card = 6; decide +kernel⟩
  change sInf T = 6
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨S,hS,h⟩ := Nat.sInf_mem (show T.Nonempty from ⟨6,hm⟩)
  exact h ▸ lower S hS

end Gap.Four.Two
