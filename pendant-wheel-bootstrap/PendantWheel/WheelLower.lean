module

public import PendantWheel.Core
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The linear lower bound for the six-spoke wheel

`M_W(n) ≥ (n-6)/4` for `n ≥ 7`. Start on `Fin n` from `i ~ j` when `|i-j| ≤ 2` or `i, j < 6`.
* `far_run`: every edge of `G_t` of span greater than two lies in `{0, …, 6+4t-1}`, because a hub
  needs five old neighbours while a vertex beyond that range has at most four.
* `clique_of_fixed`: a fixed graph containing the starting graph is complete.
The final graph therefore contains the long edge `{0, n-1}`, so `n ≤ 6 + 4τ`.
-/

noncomputable section
open Function Finset
namespace PendantWheel

/-- The starting graph: the square of the path, with a clique on the first six vertices. -/
def ladder (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2) ∨ (i.val < 6 ∧ j.val < 6))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every edge of span greater than two has both ends below `B`. -/
def Far {n : ℕ} (G : SimpleGraph (Fin n)) (B : ℕ) := ∀ ⦃i j⦄, G.Adj i j →
  (i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2) ∨ (i.val < B ∧ j.val < B)

/-- In a copy of `H`, every edge other than the added one is old. -/
theorem Copy.old {A V : Type} {H : SimpleGraph A} {G : SimpleGraph V} {f : A → V} {i j a b : A}
    (h : Copy H G (f i) (f j) f) (e : H.Adj a b) (ne : ¬ (a = i ∧ b = j))
    (ne' : ¬ (a = j ∧ b = i)) : G.Adj (f a) (f b) := by
  rcases h.edges e with o | ⟨p,q⟩ | ⟨p,q⟩
  · exact o
  · exact (ne ⟨h.inj p, h.inj q⟩).elim
  · exact (ne' ⟨h.inj p, h.inj q⟩).elim

/-- A hub with five old neighbours on the rim lies below `B`. -/
theorem hub_lt {n B : ℕ} {G : SimpleGraph (Fin n)} (far : Far G B) {f : Option I → Fin n}
    (inj : Injective f) (k : I) (old : ∀ i, i ≠ k → G.Adj (f none) (f (some i))) :
    (f none).val < B := by
  by_contra! big
  have sub : (univ.erase k).image (fun i : I => (f (some i)).val) ⊆
      {(f none).val - 2, (f none).val - 1, (f none).val + 1, (f none).val + 2} := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    have a := old i (ne_of_mem_erase hi)
    have ne : (f none).val ≠ (f (some i)).val := fun h => a.ne (Fin.ext h)
    have := far a
    simp only [mem_insert, mem_singleton]
    omega
  have c := card_le_card sub
  rw [card_image_of_injective _ fun i j h => Option.some_injective _ (inj (Fin.ext h)),
    card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin] at c
  have := c.trans card_le_four
  omega

/-- A new spoke has its hub below `B` and its rim end below `B + 4`. -/
theorem far_spoke {n B : ℕ} {G : SimpleGraph (Fin n)} (far : Far G B) {f : Option I → Fin n}
    {k : I} (h : Copy W G (f none) (f (some k)) f) :
    (f none).val < B ∧ (f (some k)).val < B + 4 := by
  have old : ∀ i, i ≠ k → G.Adj (f none) (f (some i)) := fun i hi =>
    h.old (show W.Adj none (some i) from trivial) (by simpa using hi) (by simp)
  have hb := hub_lt far h.inj k old
  have a := far (old (k+1) ((by decide : ∀ k : I, k + 1 ≠ k) k))
  have b := far (h.old (show W.Adj (some k) (some (k+1)) from .inl rfl) (by simp) (by simp))
  omega

/-- One round moves the frontier by at most four. -/
theorem far_step {n B : ℕ} {G : SimpleGraph (Fin n)} (far : Far G B) : Far (step W G) (B+4) := by
  rintro x y (h | ⟨f,h⟩)
  · have := far h
    omega
  obtain ⟨i,j,e,rfl,rfl⟩ := h.hit
  rcases i with _ | i <;> rcases j with _ | j
  · exact e.elim
  · have := far_spoke far h
    omega
  · have h' : Copy W G (f none) (f (some i)) f :=
      ⟨h.inj, fun a b e => (h.edges e).imp_right Or.symm, none, some i, trivial, rfl, rfl⟩
    have := far_spoke far h'
    omega
  · have old : ∀ k, G.Adj (f none) (f (some k)) := fun k =>
      h.old (show W.Adj none (some k) from trivial) (by simp) (by simp)
    have := hub_lt far h.inj 0 fun k _ => old k
    have := far (old i)
    have := far (old j)
    omega

theorem far_run (n t : ℕ) : Far (run W (ladder n) t) (6+4*t) := by
  induction t with
  | zero => exact fun _ _ h => h.2
  | succ t ih => exact far_step ih

/-- In a fixed graph, a hub `h` and a rim `r` with five old rim edges force the sixth. -/
theorem force {V : Type} {G : SimpleGraph V} (fix : step W G = G) (h : V) (r : I → V)
    (inj : Injective r) (spoke : ∀ i, G.Adj h (r i)) (old : ∀ i, i ≠ 0 → G.Adj (r i) (r (i+1))) :
    G.Adj (r 0) (r 1) := by
  rw [← fix]
  refine .inr ⟨fun o => o.elim h r, ?_, ?_, some 0, some 1, .inl rfl, rfl, rfl⟩
  · rintro (_|i) (_|j) e
    · rfl
    · exact ((spoke j).ne e).elim
    · exact ((spoke i).ne e.symm).elim
    · exact congrArg some (inj e)
  · have edge : ∀ i, Plus G (r 0) (r 1) (r i) (r (i+1)) := fun i => by
      by_cases hi : i = 0
      · subst hi; exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inl (old i hi)
    rintro (_|i) (_|j) e
    · exact e.elim
    · exact .inl (spoke j)
    · exact .inl (spoke i).symm
    · rcases e with rfl | rfl
      · exact edge i
      · exact (edge j).flip

/-- A fixed graph containing the starting graph is complete. -/
theorem clique_of_fixed {n : ℕ} {G : SimpleGraph (Fin n)} (start : ladder n ≤ G)
    (fix : step W G = G) (m : ℕ) (hm : 6 ≤ m) :
    ∀ i j : Fin n, i ≠ j → i.val < m → j.val < m → G.Adj i j := by
  induction m, hm using Nat.le_induction with
  | base => exact fun i j ne hi hj => start ⟨ne, .inr ⟨hi,hj⟩⟩
  | succ m hm ih =>
    have new : ∀ x y : Fin n, x.val < m → y.val = m → G.Adj x y := by
      intro x y hx hy
      by_cases near : m ≤ x.val + 2
      · exact start ⟨fun h => by subst h; omega, .inl (by omega)⟩
      obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,ax,bx,cx⟩ : ∃ a b c : ℕ, a < 4 ∧ b < 4 ∧ c < 4 ∧ a ≠ b ∧
          a ≠ c ∧ b ≠ c ∧ a ≠ x.val ∧ b ≠ x.val ∧ c ≠ x.val := by
        by_cases h0 : x.val = 0
        · exact ⟨1,2,3, by omega⟩
        by_cases h1 : x.val = 1
        · exact ⟨0,2,3, by omega⟩
        by_cases h2 : x.val = 2
        · exact ⟨0,1,3, by omega⟩
        exact ⟨0,1,2, by omega⟩
      have yn := y.isLt
      let r : I → Fin n := ![x, y, ⟨m-2, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩]
      refine force fix ⟨m-1, by omega⟩ r ?_ ?_ ?_
      · intro i j e
        have e := congrArg Fin.val e
        fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [r] at e; omega)
      · intro i
        fin_cases i
        case «1» => exact start ⟨by simp [r, Fin.ext_iff]; omega, .inl (by simp [r]; omega)⟩
        all_goals exact ih _ _ (by simp [r, Fin.ext_iff]; omega) (by simp; omega) (by simp [r]; omega)
      · intro i hi
        fin_cases i
        case «0» => exact (hi rfl).elim
        case «1» => exact start ⟨by simp [r, Fin.ext_iff]; omega, .inl (by simp [r]; omega)⟩
        all_goals exact ih _ _ (by simp [r, Fin.ext_iff]; omega) (by simp [r]; omega) (by simp [r]; omega)
    intro i j ne hi hj
    have : i.val ≠ j.val := fun h => ne (Fin.ext h)
    by_cases h : i.val < m
    · by_cases h' : j.val < m
      · exact ih i j ne h h'
      · exact new i j h (by omega)
    · exact (new j i (by omega) (by omega)).symm

/-- `n ≤ 6 + 4 M_W(n)` for `n ≥ 7`, that is `M_W(n) ≥ (n-6)/4`. -/
theorem wheelLinear {n : ℕ} (size : 7 ≤ n) : n ≤ 6 + 4 * M W n := by
  have t := le_M W (ladder n)
  have fix := (tau_le W (ladder n)).mp le_rfl
  have start : ladder n ≤ run W (ladder n) (tau W (ladder n)) := increasing W _ (Nat.zero_le _)
  have e := clique_of_fixed start fix n (by omega) ⟨0, by omega⟩ ⟨n-1, by omega⟩
    (by simp [Fin.ext_iff]; omega) (by simp; omega) (by simp; omega)
  have := far_run n _ e
  simp only at this
  omega

/-- `M_W(n) = Ω(n)`. -/
theorem wheelLower : WheelLower :=
  ⟨10, 7, fun n hn => by have := wheelLinear hn; simp only [id]; omega⟩

end PendantWheel
