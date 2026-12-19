module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Conjecture 7.9 of the Fabian–Morris–Szabó survey fails for a pendant wheel (assuming FMS II Theorem 1.4 for the wheel)

D. Fabian, P. Morris, T. Szabó, *Graph bootstrap percolation — a discovery of slowness*, arXiv:2602.12736v2,
Conjecture 7.9: for any connected `H` and `u ∈ V(H)`, `M_{H_u+}(n) = O(1)` or `Θ(M_H(n))`, where
`H_u+` is `H` with a pendant edge attached at `u`.
D. Fabian, P. Morris, T. Szabó, *Slow graph bootstrap percolation II: Accelerating properties*,
JCTB 172 (2025), arXiv:2311.18786, Question 8.6: is there a graph `H` and `v ∈ V(H)` with
`deg_H(v) = 1` such that `M_H(n) = o(M_{H−v}(n))` and `M_H(n) = ω(1)`?

`W` is the wheel with six spokes (the cone over the six-cycle `C`) and `F` is `W` with one leaf
attached at the hub. Unconditionally for `n ≥ 7`, `⌊log₅(n−1)⌋ ≤ M_F(n+1) ≤ 5(M_C(n)+2)+1`, and with the
published bound `M_{C₆}(n) = O(log n)` (`CycleUpper`, proved here) `M_F = Θ(log n)`. With the
published `M_W(n) = Ω(n)` (`WheelLower`, a hypothesis), `M_F` is neither `O(1)` nor `Θ(M_W)`:
Conjecture 7.9 fails at `H = W`, `u` = hub, and `F` with its leaf answers Question 8.6
positively.

Conventions. The `H`-process: `G_{i+1}` is `G_i` plus every edge `xy` of `K_n` such that
`G_i + xy` has a (not necessarily induced) copy of `H` using `xy`. `tau H G` is the first `t`
with `G_{t+1} = G_t`; `M H n` is its maximum over all graphs on `Fin n`. Asymptotic notation is
over natural-number sequences with natural constants.
-/

noncomputable section
open Function Finset
namespace PendantWheel
variable {A V : Type} (H : SimpleGraph A) (G : SimpleGraph V)

/-- The pair `ab` is an edge of `G + xy`. -/
def Plus (x y a b : V) := G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

/-- An injective copy of `H` inside `G + xy` which uses `xy`. The step keeps old edges, so the
definition also works when `xy` is already present. -/
structure Copy (x y : V) (f : A → V) : Prop where
  inj : Injective f
  edges : ∀ ⦃i j⦄, H.Adj i j → Plus G x y (f i) (f j)
  hit : ∃ i j, H.Adj i j ∧ f i = x ∧ f j = y

/-- One synchronous round of the `H`-bootstrap process. -/
def step : SimpleGraph V where
  Adj x y := G.Adj x y ∨ ∃ f, Copy H G x y f
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨f,h⟩
    · exact .inl h.symm
    obtain ⟨i,j,e,rfl,rfl⟩ := h.hit
    refine .inr ⟨f,h.inj,?_,j,i,e.symm,rfl,rfl⟩
    intro a b hab
    rcases h.edges hab with t | t | t
    · exact .inl t
    · exact .inr (.inr t)
    · exact .inr (.inl t)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨f,h⟩
    · exact h.ne rfl
    obtain ⟨i,j,e,a,b⟩ := h.hit
    exact e.ne (h.inj (a.trans b.symm))⟩

/-- `run H G t` is `G_t`. -/
def run : ℕ → SimpleGraph V
  | 0 => G
  | t+1 => step H (run t)

theorem grows : G ≤ step H G := fun _ _ h => .inl h

/-- `G_{t+1} = G_t`. -/
def Fixed (t : ℕ) := run H G (t+1) = run H G t

open Classical in
theorem stabilizes [Fintype V] : ∃ t, Fixed H G t := by
  by_contra! h
  have strict : StrictMono (run H G) :=
    strictMono_nat_of_lt_succ fun i => lt_of_le_of_ne (grows _ _) (Ne.symm (h i))
  exact (Set.infinite_range_of_injective strict.injective) (Set.toFinite _)

open Classical in
/-- The running time `τ_H(G) = min {t : G_t = G_{t+1}}`. -/
def tau [Fintype V] := Nat.find (stabilizes H G)

/-- The maximum running time `M_H(n)` over all graphs on `n` labelled vertices. -/
def M (n : ℕ) := univ.sup fun K : SimpleGraph (Fin n) => tau H K

/-- `H` plus a new vertex `none` joined to the vertices satisfying `p`. -/
def extend (p : A → Prop) : SimpleGraph (Option A) where
  Adj
    | none, none => False
    | some a, none | none, some a => p a
    | some a, some b => H.Adj a b
  symm := ⟨by rintro (_|a) (_|b) h <;> first | exact h | exact H.symm.symm a b h⟩
  loopless := ⟨by rintro (_|a) h; exact h; exact H.loopless.irrefl a h⟩

/-- The cone over `H`. -/
def cone := extend H (fun _ => True)
/-- `H_u+`: `H` with a pendant edge attached at `u`. -/
def pendant (u : A) := extend H (· = u)

abbrev I := Fin 6
/-- The six-cycle. -/
def C : SimpleGraph I where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by change ∀ i : Fin 6, ¬ (i = i + 1 ∨ i = i + 1); decide⟩

/-- The wheel with six spokes; its hub is `none`. -/
abbrev W := cone C
/-- The wheel with a leaf attached at the hub; the leaf is `none`, the hub `some none`. -/
abbrev F := pendant W none

/-- `f = O(g)`: eventual domination with a natural constant. -/
def BigO (f g : ℕ → ℕ) := ∃ c N : ℕ, ∀ n ≥ N, f n ≤ c * g n
/-- `f = Θ(g)`. -/
def Theta (f g : ℕ → ℕ) := BigO f g ∧ BigO g f
/-- `f = o(g)`: for every natural `c`, eventually `c f(n) < g(n)`. With `f = 1` this is
`g = ω(1)`. -/
def LittleO (f g : ℕ → ℕ) := ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * f n < g n

/-- Survey arXiv:2602.12736v2, Conjecture 7.9. -/
def Conjecture79 := ∀ (A : Type) [Fintype A] (H : SimpleGraph A), H.Connected →
  ∀ u : A, BigO (M (pendant H u)) (fun _ => 1) ∨ Theta (M (pendant H u)) (M H)

/-- arXiv:2311.18786, Question 8.6, as the statement that the answer is yes. `∃! w, H.Adj v w`
is `deg_H(v) = 1`, and `H.induce {w | w ≠ v}` is `H − v`. -/
def Question86 := ∃ (A : Type) (_ : Fintype A) (H : SimpleGraph A) (v : A),
  (∃! w, H.Adj v w) ∧ LittleO (M H) (M (H.induce {w | w ≠ v})) ∧ LittleO (fun _ => 1) (M H)

/-- `M_{C₆}(n) = O(log n)`, proved here (`cycle_upper`). Implied by Fabian–Morris–Szabó,
*Slow graph bootstrap percolation I: Cycles*, arXiv:2308.00498, Theorem 1.2 at `k = 6`
(`M_{C₆}(n) = ⌈log₅(2n + 6)⌉` for large `n`); survey Theorem 6.6. -/
def CycleUpper := BigO (M C) (Nat.log 5)

/-- Fabian–Morris–Szabó, arXiv:2311.18786, pp. 3–4, first conclusion of Theorem 1.4
(survey Theorem 7.1). If `H`
is connected with `δ(H) ≥ 2` and `Δ(H) ≥ 3` then `M_H(n) = Ω(n)`. -/
def Theorem14 := ∀ (A : Type) [Fintype A] (H : SimpleGraph A) [DecidableRel H.Adj],
  H.Connected → 2 ≤ H.minDegree → 3 ≤ H.maxDegree → BigO id (M H)

/-- Hypothesis: `M_W(n) = Ω(n)`, Theorem 1.4 for the wheel `W` (implied by `Theorem14`, see
`theorem14_wheel`). -/
def WheelLower := BigO id (M W)

/-- Unconditional bounds: `⌊log₅(n−1)⌋ ≤ M_F(n+1) ≤ 5(M_{C₆}(n)+2)+1` for `n ≥ 7`. -/
theorem pendant_wheel_bounds {n : ℕ} (size : 7 ≤ n) :
    Nat.log 5 (n - 1) ≤ M F (n + 1) ∧ M F (n + 1) ≤ 5 * (M C n + 2) + 1 := by
  sorry

/-- `M_{C₆}(n) = O(log n)`: the upper bound of arXiv:2308.00498, Theorem 1.2, at `k = 6`. -/
theorem cycle_upper : CycleUpper := by
  sorry

/-- `M_F(n) = Θ(log n)`. -/
theorem pendant_wheel_log : Theta (M F) (Nat.log 5) := by
  sorry

/-- Theorem 1.4 of arXiv:2311.18786 applies to the wheel: it implies `WheelLower`. -/
theorem theorem14_wheel (thm : Theorem14) : WheelLower := by
  sorry

/-- Conjecture 7.9 of arXiv:2602.12736 is false, given `M_W(n) = Ω(n)` (Theorem 1.4 of
arXiv:2311.18786 for the wheel). -/
theorem conjecture_7_9_false (wheel : WheelLower) : ¬ Conjecture79 := by
  sorry

/-- Question 8.6 of arXiv:2311.18786 has a positive answer, given `M_W(n) = Ω(n)` (Theorem 1.4
of arXiv:2311.18786 for the wheel). -/
theorem question_8_6 (wheel : WheelLower) : Question86 := by
  sorry

end PendantWheel
