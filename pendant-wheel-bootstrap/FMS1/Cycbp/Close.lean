module

public import FMS1.Cycbp.Extract
import all FMS1.Cycbp.Extract
public import FMS1.Cycbp.Far
import all FMS1.Cycbp.Far

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/Close.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# Close pairs (stage 5, part 4): Theorem "close pairs"

Paper: `sec_close.tex`, Theorem "close pairs". From the extraction lemma we get the `k`-path `W` and
the vertex set `M`. Round 1 adds `w_0 w_{k-1}`, so `G_1` contains the `k`-cycle `C = W + w_0 w_{k-1}`.
Every vertex of `M` off `C` lands on `C` within `|M| - k ≤ k - 3` steps inside `M`, some vertex of `M`
is attached to `C`, and for `k = 5` the vertices `x`, `y` (if both off `C`) are adjacent to `C`.
Theorem "a cycle with a vertex attached" applied to `H = G_1` gives `xy ∈ H_h = G_{h+1}`.
(The paper applies it to the tree `M` plus `w_0 w_{k-1}`, a subgraph of `G_1`; by (Mono) this is the
same argument — we apply it to `G_1` directly, with `M` only certifying the distances.)

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem cv_succ_val (hk : 0 < k) (x : ℤ) :
    (cv hk (x + 1)).val = (cv hk x).val + 1 ∨ ((cv hk x).val + 1 = k ∧ (cv hk (x + 1)).val = 0) := by
  have e1 := cv_val hk x
  have e2 := cv_val hk (x + 1)
  have h0 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
  have h2 : (x + 1) % k = (x % k + 1) % k := by
    rw [Int.add_emod (b := 1)]
    rcases (by omega : k = 1 ∨ 2 ≤ k) with hk1 | hk2
    · subst hk1; simp
    · rw [Int.emod_eq_of_lt (a := 1) (by omega) (by omega)]
  rcases (by omega : x % k + 1 < k ∨ x % k + 1 = k) with h | h
  · rw [Int.emod_eq_of_lt (by omega) h] at h2; omega
  · rw [h, Int.emod_self] at h2; omega

theorem cv_of_nat (hk : 0 < k) {j : ℕ} (hj : j < k) : (cv hk (j : ℤ)).val = j := by
  have := cv_of_lt hk (x := (j : ℤ)) (by omega) (by omega)
  omega

/-- If `s` has at most two elements, two of which are `x ≠ y`, then every element is `x` or `y`. -/
theorem mem_pair_of_card_le_two [DecidableEq V] {s : Finset V} (hs : s.card ≤ 2) {x y z : V}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hz : z ∈ s) : z = x ∨ z = y := by
  by_contra h
  push Not at h
  have hsub : ({x, y, z} : Finset V) ⊆ s := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hxy, h.1.symm]),
    Finset.card_insert_of_notMem (by simp [h.2.symm]), Finset.card_singleton] at this
  omega

open Classical in
/-- **Theorem "close pairs".** `k ≥ 5` odd; `x ≠ y` non-adjacent, joined by a path of `G` on `d + 1 ≤
k - 1` vertices; `G` has a `k`-path reachable from `x`, and the component of `x` has at least `k + 1`
vertices. Then `xy ∈ G_{h+1}`. -/
theorem close_pairs [Fintype V] (hk5 : 5 ≤ k) (hko : k % 2 = 1) {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y) {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
    (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b) (hreach : G.Reachable x a)
    (hbig : k + 1 ≤ (Finset.univ.filter (G.Reachable x)).card) :
    (proc k G ((k + 1) / 2)).Adj x y := by
  have hk : 0 < k := by omega
  obtain ⟨M, W, ⟨⟨w0, w1, hW⟩, hWM, hxM, hyM, hcard, hlink⟩, hbigM⟩ :=
    extract hk5 hP hd hQ hko hreach hbig
  set H := proc k G 1 with hH
  have hGH : G ≤ H := le_proc k G 1
  let c : Fin k → V := fun i => W i.val
  have hc : Function.Injective c := fun i j e => Fin.ext (hW.inj _ _ i.2 j.2 e)
  have cycv : ∀ j : ℕ, j < k → cyc hk c (j : ℤ) = W j := fun j hj => by
    simp only [cyc, c, cv_of_nat hk hj]
  -- the cycle W + w_0 w_{k-1} in G_1
  have hwrap : H.Adj (W (k - 1)) (W 0) := by
    rw [hH, proc_succ, proc_zero]
    refine Or.inr ⟨fun e => by have := hW.inj _ _ (by omega) (by omega) e; omega, ?_⟩
    have := hW.reverse.hasKPath
    rwa [← hW.stop, ← hW.start] at this
  have hcyc : CycOf hk c H := by
    intro z
    simp only [cyc, c]
    rcases cv_succ_val hk z with h | ⟨h1, h2⟩
    · rw [h]; exact hGH (hW.adj _ (by have := (cv hk (z + 1)).isLt; omega))
    · rw [h2, show (cv hk z).val = k - 1 by omega]; exact hwrap
  have hWS : (pset k W).card = k := pset_card hW
  have hWsub : pset k W ⊆ M := fun z hz => by obtain ⟨s, hs, rfl⟩ := mem_pset.mp hz; exact hWM s hs
  have hdiff : (M \ pset k W).card + k = M.card := by
    rw [Finset.card_sdiff_of_subset hWsub, hWS]; omega
  have offW : ∀ z, z ∉ pset k W → Off c z := fun z hz i e => hz (mem_pset.mpr ⟨i.val, i.2, e⟩)
  -- landing data for every vertex of M off W
  have land : ∀ z ∈ M, z ∉ pset k W → ∃ ℓ j, j < k ∧ Land hk (c := c) (H := H) z ℓ (j : ℤ) ∧
      ∃ a : ℕ → V, IsPathFn G (ℓ + 1) a z (W j) ∧ ∀ t, t < ℓ → a t ∈ M ∧ a t ∉ pset k W := by
    intro z hz hzW
    obtain ⟨s, hs, w, hw⟩ := hlink z hz
    obtain ⟨ℓ, a, u', ha, hu', hoff, hℓ⟩ :=
      landing_of_walk M (pset k W) (mem_pset.mpr ⟨s, hs, rfl⟩) w hw
    obtain ⟨j, hj, rfl⟩ := mem_pset.mp hu'
    have hℓ1 : 1 ≤ ℓ := by
      by_contra h0
      have : ℓ = 0 := by omega
      subst this
      have := ha.stop; rw [ha.start.symm] at hzW; simp at this; rw [this] at hzW
      exact hzW (mem_pset.mpr ⟨j, hj, rfl⟩)
    refine ⟨ℓ, j, hj, ⟨hℓ1, by omega, a, ?_, fun t ht => offW _ (hoff t ht).2⟩, a, ha, hoff⟩
    rw [cycv j hj]
    exact ha.mono hGH
  -- a vertex attached to C
  obtain ⟨w, hwoff, j0, -, hwj⟩ : ∃ w, Off c w ∧ ∃ j : ℕ, j < k ∧ H.Adj w (cyc hk c (j : ℤ)) := by
    obtain ⟨z, hz, hzW⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := pset k W) (t := M)
      (by omega)
    obtain ⟨ℓ, j, hj, -, a, ha, hoff⟩ := land z hz hzW
    have hℓ1 : 1 ≤ ℓ := by
      by_contra h0
      have : ℓ = 0 := by omega
      subst this
      have := ha.stop; rw [ha.start.symm] at hzW; simp at this; rw [this] at hzW
      exact hzW (mem_pset.mpr ⟨j, hj, rfl⟩)
    refine ⟨a (ℓ - 1), offW _ (hoff _ (by omega)).2, j, hj, ?_⟩
    have := ha.adj (ℓ - 1) (by omega)
    rw [show ℓ - 1 + 1 = ℓ by omega] at this
    have e := ha.stop
    rw [show ℓ + 1 - 1 = ℓ by omega] at e
    rw [e] at this
    rw [cycv j hj]
    exact hGH this
  have hround : (k - 1) / 2 + 1 = (k + 1) / 2 := by omega
  have finish : (proc k H ((k - 1) / 2)).Adj x y → (proc k G ((k + 1) / 2)).Adj x y := by
    intro h; rw [hH, proc_proc, hround] at h; exact h
  apply finish
  by_cases hxW : x ∈ pset k W <;> by_cases hyW : y ∈ pset k W
  · -- case (A)
    obtain ⟨i, hi, rfl⟩ := mem_pset.mp hxW
    obtain ⟨i', hi', rfl⟩ := mem_pset.mp hyW
    have := caseA hk hc hcyc hk5 hko hwoff hwj (a := (i : ℤ)) (a' := (i' : ℤ))
      (by rw [cycv i hi, cycv i' hi']; exact hxy)
    rwa [cycv i hi, cycv i' hi'] at this
  · -- case (B), y off C
    obtain ⟨i, hi, rfl⟩ := mem_pset.mp hxW
    obtain ⟨ℓ, j, hj, hl, -⟩ := land y hyM hyW
    have := caseB hk hc hcyc hk5 hko (offW y hyW) hl (i : ℤ)
    rw [cycv i hi] at this
    exact this.symm
  · -- case (B), x off C
    obtain ⟨i', hi', rfl⟩ := mem_pset.mp hyW
    obtain ⟨ℓ, j, hj, hl, -⟩ := land x hxM hxW
    have := caseB hk hc hcyc hk5 hko (offW x hxW) hl (i' : ℤ)
    rwa [cycv i' hi'] at this
  · -- both off C
    obtain ⟨ℓ, j, hj, hl, ax, hax, hoffx⟩ := land x hxM hxW
    obtain ⟨ℓ', j', hj', hl', ay, hay, hoffy⟩ := land y hyM hyW
    rcases (by omega : 7 ≤ k ∨ k = 5) with hk7 | hk5'
    · exact caseC hk hc hcyc hk7 hko (offW x hxW) (offW y hyW) hxy hl hl'
    · -- k = 5: M \ W = {x, y}, so x and y are adjacent to C
      subst hk5'
      have hsmall : (M \ pset 5 W).card ≤ 2 := by omega
      have hxd : x ∈ M \ pset 5 W := Finset.mem_sdiff.mpr ⟨hxM, hxW⟩
      have hyd : y ∈ M \ pset 5 W := Finset.mem_sdiff.mpr ⟨hyM, hyW⟩
      have adjC : ∀ {u v : V} {ℓ j : ℕ} {a : ℕ → V}, ¬ G.Adj u v → u ∈ M \ pset 5 W →
          v ∈ M \ pset 5 W → u ≠ v → j < 5 → IsPathFn G (ℓ + 1) a u (W j) →
          (∀ t, t < ℓ → a t ∈ M ∧ a t ∉ pset 5 W) → G.Adj u (W j) := by
        intro u v ℓ j a huv hu hv hne hj ha hoff
        rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ) with h | h | h
        · subst h
          have := ha.stop; simp at this
          rw [← ha.start, this] at hu
          exact absurd (mem_pset.mpr ⟨j, hj, rfl⟩) (Finset.mem_sdiff.mp hu).2
        · subst h
          have := ha.adj 0 (by omega)
          rw [ha.start] at this
          have e := ha.stop; simp at e
          rwa [e] at this
        · have h1 := hoff 1 (by omega)
          rcases mem_pair_of_card_le_two hsmall hu hv hne
            (Finset.mem_sdiff.mpr ⟨h1.1, h1.2⟩) with e | e
          · have := ha.inj 1 0 (by omega) (by omega) (by rw [e, ha.start])
            omega
          · have := ha.adj 0 (by omega)
            rw [ha.start, e] at this
            exact absurd this huv
      have ax' := adjC hna hxd hyd hxy hj hax hoffx
      have ay' := adjC (fun h => hna h.symm) hyd hxd hxy.symm hj' hay hoffy
      exact caseC5 hk hc hcyc (offW x hxW) (offW y hyW) hxy (s := (j : ℤ)) (s' := (j' : ℤ))
        (by rw [cycv j hj]; exact hGH ax') (by rw [cycv j' hj']; exact hGH ay')

end Cycbp
