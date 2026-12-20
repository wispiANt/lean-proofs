module

public import Score335

@[expose] public section
noncomputable section
open Classical SimpleGraph Matrix Filter
namespace Trees335.Odd

/-- The finite data controlling the odd Schur limit, with q and a removed. -/
structure Pattern (s : ℕ) where
  l : ℤ
  t : ℝ
  z : ℤ
  u : Fin s → ℤ
  f : Fin s → ℤ
  H : Fin s → Fin s → ℤ
  g : Fin s → ℝ

namespace Pattern
variable {s : ℕ}

def A (P : Pattern s) := baseMatrix P.t P.u P.H

def d (P : Pattern s) := (P.z : ℝ) - ((P.l : ℝ) + P.t) / 4

def value (P : Pattern s) : ℤ := score P.l P.z P.u P.f P.H

abbrev Code (s : ℕ) (M : ℤ) :=
  Fin 4 × Fin (4*s+1) × Set.Icc (-M) M × (Fin s → Set.Icc (-M) M) ×
    (Fin s → Bool) × (Fin s → Fin s → Bool) × (Fin s → Bool)

def decode (s : ℕ) (M : ℤ) : Code s M → Pattern s
  | (l,r,z,u,f,H,g) => ⟨l.val, (r.val:ℝ) / (4*s+1), z.val, fun i => (u i).val,
    fun i => if f i then 1 else 0, fun i j => if H i j then 1 else 0,
    fun i => if g i then 1 else 0⟩

def pool (s : ℕ) (M : ℤ) := Set.range (decode s M)

theorem finite_pool (s : ℕ) (M : ℤ) : (pool s M).Finite :=
  Set.finite_range (decode s M)

end Pattern

variable {s : ℕ}

/-- A counterexample on the labeled vertex set of order n. The mathematical
hypotheses on it are supplied by the predicate in fixed_patterns. -/
structure Candidate (s n : ℕ) where
  G : SimpleGraph (Fin n)
  C : Set (Fin n)
  x : Option (Fin s) ≃ C

section
variable {V : Type} [Fintype V] {C : Set V} (x : Option (Fin s) ≃ C)
  (G : SimpleGraph V) (m : ℕ)

def pattern : Pattern s where
  l := ell s m
  t := frac s m
  z := centerOffset x G m
  u := highOffset x G m
  f := direct x G
  H := links x G
  g := fun i => (shared C G (x (some i)) (x none) : ℝ)

theorem pattern_A : (pattern x G m).A = highMatrix x G m := rfl

theorem pattern_d : (pattern x G m).d = lowOffset x G m := by
  simp [pattern, Pattern.d, lowOffset]

theorem pattern_value : (pattern x G m).value = objective x G m := rfl

theorem pattern_mem {M : ℤ} (tree : G.IsTree)
    (low : |centerOffset x G m| ≤ M)
    (high : ∀ i, |highOffset x G m i| ≤ M) :
    pattern x G m ∈ Pattern.pool s M := by
  let l : Fin 4 := ⟨ell s m,Nat.mod_lt _ (by decide)⟩
  let r : Fin (4*s+1) := ⟨4*m % (4*s+1),Nat.mod_lt _ (by omega)⟩
  let z : Set.Icc (-M) M := ⟨_,abs_le.mp low⟩
  let u (i : Fin s) : Set.Icc (-M) M := ⟨_,abs_le.mp (high i)⟩
  let f (i : Fin s) := decide (direct x G i = 1)
  let H (i j : Fin s) := decide (links x G i j = 1)
  let g (i : Fin s) := decide (shared C G (x (some i)) (x none) = 1)
  refine ⟨(l,r,z,u,f,H,g),?_⟩
  simp only [Pattern.decode, pattern, Pattern.mk.injEq, l,r,z,u, frac_eq, true_and]
  refine ⟨?_,?_,?_⟩
  · funext i
    rcases direct_binary x G i with h|h <;> simp [f,h]
  · funext i j
    rcases links_binary x G i j with h|h <;> simp [H,h]
  · funext i
    have le := shared_le_one C tree.isAcyclic (x.injective.ne (show some i ≠ none by simp))
    rcases (show shared C G (x (some i)) (x none) = 0 ∨
      shared C G (x (some i)) (x none) = 1 by omega) with h|h <;> simp [g,h]
end

def reference (s m : ℕ) := pattern (labels s m) (graph s m) m

theorem reference_mem {m : ℕ} (ok : feasible s m) : reference s m ∈ Pattern.pool s 1 := by
  apply pattern_mem _ _ _ (tree s m)
  · rw [centerOffset, model_degree _ _ ok]
    simp only [target, b, abs_le]
    split <;> omega
  · intro i
    rw [highOffset, model_degree _ _ ok]
    simp only [target, abs_le]
    split_ifs <;> omega

/-- Extract the candidate and comparison patterns on one common unbounded subsequence. -/
theorem fixed_patterns {M : ℤ} (hs : 1 ≤ s)
    (bad : ∀ n, Candidate s n → Prop)
    (bounded : ∀ᶠ n in atTop, ∀ w, bad n w → w.G.IsTree ∧
      |centerOffset w.x w.G (n-1)| ≤ M ∧ ∀ i, |highOffset w.x w.G (n-1) i| ≤ M)
    (often : ∃ᶠ n in atTop, ∃ w, bad n w) :
    ∃ P Q : Pattern s, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ w : ∀ i, Candidate s (φ i), ∀ i, bad (φ i) (w i) ∧
        pattern (w i).x (w i).G (φ i - 1) = P ∧ reference s (φ i - 1) = Q := by
  let tag (n : ℕ) (w : Candidate s n) :=
    (pattern w.x w.G (n-1), reference s (n-1))
  have finite := (Pattern.finite_pool s M).prod (Pattern.finite_pool s 1)
  have valid : ∀ᶠ n in atTop, ∀ w, bad n w →
      tag n w ∈ Pattern.pool s M ×ˢ Pattern.pool s 1 := by
    filter_upwards [bounded,eventually_ge_atTop ((s+1)*(4*s+1)+1)] with n h lower
    intro w hw
    obtain ⟨tree,lo,hi⟩ := h w hw
    exact ⟨pattern_mem _ _ _ tree lo hi,reference_mem (feasible_of_large s _ hs (by omega))⟩
  obtain ⟨⟨P,Q⟩,_,φ,mono,w,h⟩ := fixed_pattern finite bad tag valid often
  exact ⟨P,Q,φ,mono,w,fun i => ⟨(h i).1,Prod.mk.inj (h i).2⟩⟩
end Trees335.Odd
