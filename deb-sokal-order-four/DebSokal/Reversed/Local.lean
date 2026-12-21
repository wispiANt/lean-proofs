module

public import DebSokal.Reversed.LargeIncrements
public import DebSokal.OrderFour.Matrix
public import Mathlib.Tactic.FinCases
public import DebSokal.OrderFour.FillGaps

/-!
# From local weight conditions to all reversed minors

For bounded increments use interpolation. For regular weights use the reciprocal sum
estimate when the increment exceeds eight. Factor the first row, apply the local identity
to consecutive quadruples, then use the order-three result to fill arbitrary row gaps.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (row family)
open Join

structure Verified : Prop where
  d01 : Propagates tab01
  d10 : Propagates tab10
  d11 : Propagates tab11
  d20 : Propagates tab20

def LocalFour (s : ℕ → ℝ) := ∀ (n : ℕ) (l : List ℝ), Three.Simple s n l →
  Strong l.length (combination l (s n) (s (n+1)-s n))

def Bounded (s : ℕ → ℝ) := ∀ i, 1 ≤ s i ∧ 0 ≤ s (i+1)-s i ∧ s (i+1)-s i ≤ 8

lemma bounded_local (h : Verified) {s : ℕ → ℝ} (e : Bounded s) : LocalFour s := by
  intro n l hl
  exact low h.d01 h.d10 h.d11 h.d20 l hl.2.1.all (e n).1 (e n).2.1 (e n).2.2

lemma regular_local (h : Verified) (p : Ten) (q : Twenty)
    {s : ℕ → ℝ} (e : Regular s) : LocalFour s := by
  intro n l hl
  rcases le_or_gt (s (n+1)-s n) 8 with small|large
  · exact low h.d01 h.d10 h.d11 h.d20 l hl.2.1.all (e n).1 (e n).2.1 small
  have hs : ∀ i, 0 < s i := fun i => zero_lt_one.trans_le (e i).1
  apply high h.d10 h.d20 p q l hl.2.1.all (budget hs hl (history e large)) (e n).1 (e n).2.1
  rw [hl.1]
  exact (e n).2.2

theorem row_four {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h : LocalFour s) (n : ℕ) :
    Strong n (det (row s n) (row s (n+1)) (row s (n+2)) (row s (n+3))) := by
  obtain ⟨l,hl⟩ := Three.roots hs n
  have t := h n l hl
  rw [← local_four l (s n) (s (n+1)) (s (n+2))] at t
  rw [hl.1,Three.coeff hl,← Three.evolve,← Three.evolve,← Three.evolve] at t
  exact t

lemma adjacent_four {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h : LocalFour s) :
    Adjacent (family s) := by
  intro n c hc he
  have eq : (fun i j : Fin 4 => family s (n+i.val) (c j)) =
      (fun i j : Fin 4 => (![row s n,row s (n+1),row s (n+2),row s (n+3)] i) (c j)) := by
    funext i j
    rw [← Three.entry]
    fin_cases i <;> rfl
  rw [Triangles.det,eq,matrix_four]
  apply row_four hs h
  · omega
  · exact_mod_cast hc (by decide : (0 : Fin 4) < 1)
  · exact_mod_cast hc (by decide : (1 : Fin 4) < 2)
  · exact_mod_cast hc (by decide : (2 : Fin 4) < 3)
  · exact_mod_cast (show c 3 ≤ n+3 from he 3)

theorem all_four {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h : LocalFour s) {m : ℕ} (hm : m ≤ 4) :
    Exact (family s) m := by
  rcases (show m ≤ 3 ∨ m = 4 by omega) with h3|rfl
  · exact Three.varying hs h3
  exact arbitrary (fun _ _ hi => Three.vanishing _ hi)
    (Three.varying hs le_rfl) (adjacent_four hs h)

end DebSokal.Four
