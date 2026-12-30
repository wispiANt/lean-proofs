module

public import Spanning.HalfPairs

@[expose] public section
namespace Spanning.Euler
open Classical
variable {α β : Type}

/-- Endpoints in the selection located at the specified vertex. -/
noncomputable def countAt (loc : α → β) (s : List α) (v : β) : Nat :=
  (s.filter fun i => decide (loc i = v)).length

/-- An unoriented edge between two specified locations. -/
def Joins (loc : α → β) (u v : β) (e : α × α) : Prop :=
  (loc e.1 = u ∧ loc e.2 = v) ∨ (loc e.1 = v ∧ loc e.2 = u)

/-- The positions giving a positive contribution all have the same
number of selected endpoints at each of the indicated vertices. -/
def FixedCounts (loc : α → β) (L : List β) (f : List α → Nat) : Prop :=
  ∀ s t, 0 < f s → 0 < f t → ∀ v ∈ L, countAt loc s v = countAt loc t v

theorem FixedCounts.of_prescribed {loc : α → β} {L : List β} {f : List α → Nat}
    (target : β → Nat) (prescribed : ∀ s, 0 < f s →
      ∀ v ∈ L, countAt loc s v = target v) : FixedCounts loc L f :=
  fun s t hs ht v hv => (prescribed s hs v hv).trans (prescribed t ht v hv).symm

theorem FixedCounts.after {loc : α → β} {L : List β} {f : List α → Nat}
    (fixed : FixedCounts loc L f) (exposed : List α) :
    FixedCounts loc L (fun s => f (exposed ++ s)) := by
  intro s t hs ht v hv
  have eq := fixed (exposed ++ s) (exposed ++ t) hs ht v hv
  simp only [countAt,List.filter_append,List.length_append] at eq ⊢
  omega

private theorem same_prefix {loc : α → β} {L : List β} {f : List α → Nat}
    (c : FixedCounts loc L f) (x : α) : FixedCounts loc L (fun s => f (x :: s)) := by
  intro s t hs ht v hv
  have eq := c (x :: s) (x :: t) hs ht v hv
  by_cases e : loc x = v <;> simpa [countAt,e] using eq

/-- Summing over a star edge costs no factor of two. Its leaf has
a prescribed indegree, and the other leaves keep their prescriptions. -/
private theorem absorb {loc : α → β} {L : List β} {f : List α → Nat}
    {x y : α} {w v : β} (c : FixedCounts loc L f) (small : ∀ s, f s ≤ 1)
    (nd : L.Nodup) (outside : w ∉ L) (hv : v ∈ L) (edge : Joins loc w v (x,y)) :
    (∀ s, f (x :: s) + f (y :: s) ≤ 1) ∧
    FixedCounts loc (L.erase v) (fun s => f (x :: s) + f (y :: s)) := by
  have ne : w ≠ v := fun e => outside (e.symm ▸ hv)
  change (loc x = w ∧ loc y = v) ∨ (loc x = v ∧ loc y = w) at edge
  constructor
  · intro s
    have := small (x :: s)
    have := small (y :: s)
    apply Nat.le_of_not_lt
    intro high
    have eq := c (x :: s) (y :: s) (by omega) (by omega) v hv
    rcases edge with ⟨a,b⟩|⟨a,b⟩ <;> simp [countAt,a,b,ne] at eq
  intro s t hs ht u hu
  have ul := List.mem_of_mem_erase hu
  have uv := (nd.mem_erase_iff.mp hu).1
  have uw : w ≠ u := fun e => outside (e.symm ▸ ul)
  have xu : loc x ≠ u := by grind
  have yu : loc y ≠ u := by grind
  change 0 < f (x :: s) + f (y :: s) at hs
  change 0 < f (x :: t) + f (y :: t) at ht
  have a : 0 < f (x :: s) ∨ 0 < f (y :: s) := by omega
  have b : 0 < f (x :: t) ∨ 0 < f (y :: t) := by omega
  rcases a with a|a <;> rcases b with b|b
  · simpa [countAt,xu] using c (x :: s) (x :: t) a b u ul
  · simpa [countAt,xu,yu] using c (x :: s) (y :: t) a b u ul
  · simpa [countAt,xu,yu] using c (y :: s) (x :: t) a b u ul
  · simpa [countAt,yu] using c (y :: s) (y :: t) a b u ul

/-- A star with distinct leaves fixes one independent bit per leaf.
The remaining pairs need not be simple, and their endpoints may have
arbitrary locations. -/
theorem star_count {loc : α → β} {E : List (α × α)} {L : List β} {w : β}
    {f : List α → Nat} (nd : L.Nodup) (outside : w ∉ L)
    (star : ∀ v ∈ L, ∃ e ∈ E, Joins loc w v e)
    (small : ∀ s, f s ≤ 1) (fixed : FixedCounts loc L f) :
    pairSum E f * 2^L.length ≤ 2^E.length := by
  induction E generalizing L f with
  | nil =>
    have eq : L = [] := by
      cases L with
      | nil => rfl
      | cons v L => obtain ⟨e,he,_⟩ := star v (by simp); simp at he
    simpa [eq,pairSum] using small []
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    rw [List.length_cons,Nat.pow_succ,pairSum]
    by_cases hit : ∃ v ∈ L, Joins loc w v (x,y)
    · obtain ⟨v,hv,edge⟩ := hit
      have rest (u) (hu : u ∈ L.erase v) : ∃ e ∈ E, Joins loc w u e := by
        obtain ⟨ne,ul⟩ := nd.mem_erase_iff.mp hu
        obtain ⟨e,he,join⟩ := star u ul
        rcases List.mem_cons.mp he with rfl|p
        · have nw : w ≠ v := fun e => outside (e.symm ▸ hv)
          unfold Joins at edge join
          grind
        exact ⟨e,p,join⟩
      obtain ⟨cap,keep⟩ := absorb fixed small nd outside hv edge
      have bound := ih (nd.erase v) (fun h => outside (List.mem_of_mem_erase h)) rest cap keep
      have len : L.length = (L.erase v).length + 1 := by
        rw [List.length_erase_of_mem hv]
        have := List.length_pos_of_mem hv
        omega
      rw [← pairSum_add,len,Nat.pow_succ,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right 2 bound
    have rest (u) (hu : u ∈ L) : ∃ e ∈ E, Joins loc w u e := by
      obtain ⟨e,he,join⟩ := star u hu
      exact ⟨e,(List.mem_cons.mp he).resolve_left (fun p => hit ⟨u,hu,p ▸ join⟩),join⟩
    have a := ih nd outside rest (fun s => small (x :: s)) (same_prefix fixed x)
    have b := ih nd outside rest (fun s => small (y :: s)) (same_prefix fixed y)
    rw [Nat.add_mul]
    omega

end Spanning.Euler
