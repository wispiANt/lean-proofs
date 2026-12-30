module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning

/-- Compose three directed triangles cyclically, then reverse the triangle
through the first vertex of each block. -/
def model (x y : Fin 9) : Prop :=
  if x.val / 3 = y.val / 3 then (x.val + 1) % 3 = y.val % 3
  else if x.val % 3 = 0 ∧ y.val % 3 = 0 then (y.val / 3 + 1) % 3 = x.val / 3
  else (x.val / 3 + 1) % 3 = y.val / 3

instance : DecidableRel model := fun x y => by
  unfold model
  infer_instance

set_option maxHeartbeats 1000000 in
theorem model_tournament : Tournament model := by
  unfold Tournament Semicomplete
  decide +kernel

private def chain (y : Fin 9) : Fin 9 → List (Fin 9) → Bool
  | x, [] => decide (model x y)
  | x, z :: zs => decide (model x z) && chain y z zs

/-- Four internally disjoint routes for each missing arc, recorded by
their internal vertices in traversal order. -/
private def routes (x y : Fin 9) : List (List (Fin 9)) :=
  match x.val, y.val with
  | 0, 2 => [[1], [4, 7], [5, 8], [6]]
  | 0, 3 => [[1], [4, 7, 2], [5], [6]]
  | 0, 7 => [[1, 3], [4], [5], [6]]
  | 0, 8 => [[1, 3], [4], [5], [6, 7]]
  | 1, 0 => [[2], [3], [4, 7], [5, 8]]
  | 1, 6 => [[2, 0], [3, 8], [4], [5]]
  | 1, 7 => [[2, 0, 6], [3], [4], [5]]
  | 1, 8 => [[2, 0, 6, 7], [3], [4], [5]]
  | 2, 1 => [[0], [3, 7], [4, 6], [5, 8]]
  | 2, 6 => [[0], [3, 8], [4], [5]]
  | 2, 7 => [[0, 6], [3], [4], [5]]
  | 2, 8 => [[0, 6, 7], [3], [4], [5]]
  | 3, 1 => [[0], [4, 6], [7], [8]]
  | 3, 2 => [[0, 1], [4, 6], [7], [8]]
  | 3, 5 => [[0], [4], [7, 1], [8, 2]]
  | 3, 6 => [[0], [4], [7, 1, 5], [8]]
  | 4, 0 => [[5, 3], [6, 2], [7], [8]]
  | 4, 1 => [[5, 3, 0], [6], [7], [8]]
  | 4, 2 => [[5, 3, 0, 1], [6], [7], [8]]
  | 4, 3 => [[5], [6], [7, 1], [8, 2]]
  | 5, 0 => [[3], [6, 2], [7], [8]]
  | 5, 1 => [[3, 0], [6], [7], [8]]
  | 5, 2 => [[3, 0, 1], [6], [7], [8]]
  | 5, 4 => [[3], [6, 1], [7, 0], [8, 2]]
  | 6, 0 => [[1, 4, 8], [2], [3], [7]]
  | 6, 4 => [[1], [2], [3], [7, 0]]
  | 6, 5 => [[1], [2], [3, 4], [7, 0]]
  | 6, 8 => [[1, 4], [2, 5], [3], [7]]
  | 7, 3 => [[0, 5], [1], [2], [8, 6]]
  | 7, 4 => [[0], [1], [2], [8, 6, 3]]
  | 7, 5 => [[0], [1], [2], [8, 6, 3, 4]]
  | 7, 6 => [[0], [1, 4], [2, 5], [8]]
  | 8, 3 => [[0, 5], [1], [2], [6]]
  | 8, 4 => [[0], [1], [2], [6, 3]]
  | 8, 5 => [[0], [1], [2], [6, 3, 4]]
  | 8, 7 => [[0, 4], [1, 3], [2, 5], [6]]
  | _, _ => []

private instance routes_disjoint_decidable : DecidableRel (fun p q : List (Fin 9) => ∀ z ∈ p, z ∉ q) := fun p q => by infer_instance

set_option maxHeartbeats 3000000 in
private theorem routes_checked : ∀ x y : Fin 9, x ≠ y → ¬ model x y →
    (routes x y).length = 4 ∧
    (∀ p ∈ routes x y, chain y x p = true) ∧
    (routes x y).Pairwise (fun p q => ∀ z ∈ p, z ∉ q) := by
  decide +kernel

private theorem follow_chain {s : List (Fin 9)} {x y u : Fin 9} {p : List (Fin 9)}
    (hx : Reach model s u x) (hy : y ∉ s)
    (ok : chain y x p = true) (clearPath : ∀ z ∈ p, z ∉ s) : Reach model s u y := by
  induction p generalizing x with
  | nil => exact .step hx (of_decide_eq_true ok) hy
  | cons z zs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (.step hx ok.1 (clearPath z (by simp))) ok.2
      (fun w hw => clearPath w (by simp [hw]))

private theorem hit_count {s : List (Fin 9)} {paths : List (List (Fin 9))}
    (disj : paths.Pairwise (fun p q => ∀ z ∈ p, z ∉ q))
    (hit : ∀ p ∈ paths, ∃ z ∈ p, z ∈ s) : paths.length ≤ s.length := by
  induction paths generalizing s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨sep,rest⟩ := List.pairwise_cons.mp disj
    obtain ⟨z,zp,zs⟩ := hit p (by simp)
    have smaller : ps.length ≤ (s.erase z).length := by
      apply ih rest
      intro q hq
      obtain ⟨w,wq,ws⟩ := hit q (by simp [hq])
      have ne : w ≠ z := fun eq => sep q hq z zp (eq ▸ wq)
      exact ⟨w,wq,(List.mem_erase_of_ne ne).mpr ws⟩
    rw [List.length_erase_of_mem zs] at smaller
    have := List.length_pos_of_mem zs
    rw [List.length_cons]
    omega

theorem model_strong : Strong model 4 := by
  refine ⟨by decide,?_⟩
  intro s _ hs x y hx hy
  by_cases eq : x = y
  · subst y
    exact .refl hx
  by_cases arc : model x y
  · exact .step (.refl hx) arc hy
  obtain ⟨len,chains,disj⟩ := routes_checked x y eq arc
  apply Classical.byContradiction
  intro bad
  have hit : ∀ p ∈ routes x y, ∃ z ∈ p, z ∈ s := by
    intro p hp
    apply Classical.byContradiction
    intro none
    exact bad (follow_chain (.refl hx) hy (chains p hp)
      (fun z hz zs => none ⟨z,hz,zs⟩))
  have := hit_count disj hit
  omega

end Spanning
