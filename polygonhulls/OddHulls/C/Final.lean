module

public import OddHulls.C.FourSmall
public import OddHulls.C.Large
public import OddHulls.C.DataA
public import OddHulls.C.DataB
public import OddHulls.C.DataC
public import OddHulls.C.DataD
public import OddHulls.Derived

/-! `loses_seven`: every pair of an odd `k ≥ 7` and `m ≥ 3`. -/

@[expose] public section

set_option autoImplicit false
namespace OddHulls.C
open Check

/-- The rows of a list that hold `m = 4, …, N + 3` in their first entry `m - 1`. -/
theorem pick {α : Type} {rs : List α} {f : α → ℕ} {N : ℕ} (h : (List.range N).all (fun i => rs.any fun r => f r == i + 3) = true) {k m : ℕ}
    (H : ∀ r ∈ rs, Loses k (f r + 1)) (h4 : 4 ≤ m) (hN : m < N + 4) : Loses k m := by
  obtain ⟨r, hr, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h (m - 4) (List.mem_range.2 (by omega)))
  have e := eq_of_beq e
  exact (show f r + 1 = m by omega) ▸ H r hr

/-- `9 ≤ k ≤ 29`, `5 ≤ n ≤ 39`. -/
theorem loses_middle (g : Given) (hP : Target.path_value) {k m : ℕ} (hk : 9 ≤ k) (hk' : k ≤ 29) (ho : Odd k) (h4 : 4 ≤ m) (h38 : m ≤ 38) : Loses k m := by
  have ho := Nat.odd_iff.1 ho
  have hm : m < 35 + 4 := by omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨
    k = 25 ∨ k = 27 ∨ k = 29 := by omega
  · exact pick (by decide +kernel) (loses_9 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_11 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_13 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_15 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_17 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_19 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_21 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_23 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_25 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_27 g hP) h4 hm
  · exact pick (by decide +kernel) (loses_29 g hP) h4 hm

/-- For odd `k ≥ 7` and `n ≥ 4`, every arrangement that is not one-sided has a smaller hull than some path polygon. -/
theorem loses_seven (tree : Target.tree) (walk : Target.walk) (missing : Target.missing) (degrees : Target.degrees) (bipartite : Target.bipartite)
    (types : Target.contact_types) (disc : Target.disc) (nodes : Target.nodes_seven) (path_value : Target.path_value) (words : Target.words_seven)
    (block : Target.block) (uniform : Target.uniform) : Target.loses_seven := fun k m P σ hk ho hm => by
  have g : Given := ⟨tree, walk, contact_of_types types, missing⟩
  have gL : GivenLarge := ⟨nodes, tree, walk, disc, missing, bipartite⟩
  have g4 : GivenFour := ⟨g, bipartite, types, degrees⟩
  suffices h : Loses k m from h P σ
  have h2 := Nat.odd_iff.1 ho
  have cases : (m = 3 ∧ k ≤ 37) ∨ (m = 3 ∧ 39 ≤ k) ∨ (k = 7 ∧ 4 ≤ m ∧ m < 17 + 4) ∨ (k = 7 ∧ 21 ≤ m) ∨ (9 ≤ k ∧ k ≤ 29 ∧ 4 ≤ m ∧ m ≤ 38) ∨
      (31 ≤ k ∧ 4 ≤ m ∧ m ≤ 18) ∨ (9 ≤ k ∧ 39 ≤ m ∧ k ≤ m ∨ 31 ≤ k ∧ 19 ≤ m) := by omega
  rcases cases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c⟩ | h
  · obtain ⟨X, h4⟩ := four_small path_value words hk ho h
    exact h4.loses g4 (by omega) ho
  · exact (four_large uniform h ho).loses g4 (by omega) ho
  · exact pick (f := fun r : ℕ × ℕ × ℕ => r.1) (by decide +kernel) (loses_7 g words) h h'
  · exact loses7 gL words h
  · exact loses_middle g path_value a b ho c d
  · exact loses_31 g uniform a ho b c
  · exact loses_large gL uniform block ho h

end OddHulls.C
