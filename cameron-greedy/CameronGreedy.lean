module
public import CameronGreedy.Run

@[expose] public section
namespace CameronGreedy
open Equiv
variable {n r : ℕ} {G : Type} [Group G] (ρ : G →* Perm (Fin n))

/-- Reserve the last choice without imposing a symmetric tie rule on it. -/
theorem run_bound (hr : 2 ≤ r) (hn : 2*r < n)
    (hb : ∀ B : Finset (Point n r), IsBase ρ B → IsBase (alt n) B)
    (ha : ∀ B : Finset (Point n r), IsBase (sym n) B → IsBase ρ B)
    (hm : ∀ (B : Finset (Point n r)) (x : Point n r), ¬ IsBase ρ (insert x B) →
      (∀ y, orbitSize ρ B y ≤ orbitSize ρ B x) → Best B x)
    (seq : List (Point n r)) (h : IsGreedySequence ρ seq) :
    seq.length < 5 * minBaseSize ρ r := by
  obtain ⟨D,hD,hd⟩ := min_attained h
  rw [← hd]
  have d := hb D hD
  clear hd hD
  induction seq using List.reverseRecOn with
  | nil =>
    have k := coverage D hr hn d
    have hz : D.card ≠ 0 := by intro e; rw [e,zero_mul] at k; omega
    simp [Nat.pos_of_ne_zero hz]
  | append_singleton l z _ =>
    have active (p : List (Point n r)) (q : List (Point n r))
        (e : l = p ++ q) : ¬ IsBase ρ p.toFinset := by
      cases q with
      | nil => exact (h.2 p z [] (by simp [e])).1
      | cons y q => exact (h.2 p y (q ++ [z]) (by simp [e])).1
    have hp : Prefix l := by
      intro p x q e
      have a := active (p ++ [x]) q (by simp [e])
      rw [append_point] at a
      exact ⟨hm _ _ a (h.2 p x (q ++ [z]) (by simp [e])).2, mt (ha _) a⟩
    rw [List.length_append, List.length_singleton]
    exact finish hr hn D d l hp (mt (ha _) (active l [] (by simp)))

end CameronGreedy
