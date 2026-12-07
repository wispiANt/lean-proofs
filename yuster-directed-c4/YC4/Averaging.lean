module

public import YC4.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # sum over clusters

Applies `InternalClusterBound` (Internal) to each cluster `{x} × Fin s` with `R j k` = the L arc
`(x,j) → (x,k)` is retained; a retained 4-cycle there would be a 4-cycle of `G σ` missed by `S`.
Then `∑ d_x² ≥ n s² β²` (`sq_sum_le_card_mul_sum_sq`). -/

namespace YusterC4

open Finset
open scoped Classical

private def retainedL (S : Finset (V × V)) (x : X) (j k : Fin s) : Prop :=
  j ≠ k ∧ ((x, j), (x, k)) ∉ S

private noncomputable def clusterArcs (S : Finset (V × V)) (x : X) : Finset (Fin s × Fin s) :=
  univ.filter fun e => retainedL S x e.1 e.2

private noncomputable def clusterDead (S : Finset (V × V)) (x : X) : Finset (Fin s) :=
  univ.filter fun j => ¬ Live S (x, j)

private lemma live_cluster (S : Finset (V × V)) (x : X) (j : Fin s) :
    Live S (x, j) ↔ ∃ k, retainedL S x j k := by
  constructor
  · rintro ⟨⟨y, k⟩, ⟨hxy, hjk⟩, h⟩
    change x = y at hxy
    subst y
    exact ⟨k, hjk, h⟩
  · rintro ⟨k, hjk, h⟩
    exact ⟨(x, k), ⟨rfl, hjk⟩, h⟩

private lemma cluster_bound (σ : Setup) (hIC : InternalClusterBound) (S : Finset (V × V))
    (hS : IsCover (G σ) S) (x : X) :
    #(clusterArcs S x) + (#(clusterDead S x)).choose 2 ≤ s.choose 2 + 2 * s := by
  classical
  let v : Fin s → V := fun j => (x, j)
  have inj : Function.Injective v := fun _ _ h => congrArg Prod.snd h
  have adj {j k : Fin s} (h : retainedL S x j k) : (G σ).Adj (v j) (v k) :=
    ⟨fun e => h.1 (inj e), Or.inl ⟨rfl, h.1⟩⟩
  have hdead (D : DecidablePred (fun j : Fin s => ∀ k, ¬ retainedL S x j k)) :
      @Finset.filter _ _ D univ = clusterDead S x := by
    ext j
    simp [clusterDead, live_cluster, not_exists]
  have harcs (D : DecidablePred (fun e : Fin s × Fin s => retainedL S x e.1 e.2)) :
      @Finset.filter _ _ D univ = clusterArcs S x := by
    ext p
    simp only [clusterArcs, mem_filter]
  have h := hIC (Fin s) (retainedL S x) (fun _ h => h.1 rfl) (by
    rintro a b c d hab hac had hbc hbd hcd ⟨h1, h2, h3, h4⟩
    rcases hS (v a) (v b) (v c) (v d) ⟨inj.ne hab, inj.ne hac, inj.ne had, inj.ne hbc,
      inj.ne hbd, inj.ne hcd, adj h1, adj h2, adj h3, adj h4⟩ with he | he | he | he
    exacts [h1.2 he, h2.2 he, h3.2 he, h4.2 he])
  rw [hdead, harcs, Fintype.card_fin] at h
  exact h

private lemma dead_sum_clusters (S : Finset (V × V)) :
    dead S = ∑ x : X, #(clusterDead S x) := by
  unfold dead
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset X))
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  let emb : Fin s ↪ V := ⟨fun j => (x, j), fun _ _ h => congrArg Prod.snd h⟩
  have he : (univ.filter (fun u : V => ¬ Live S u)).filter (fun u => u.1 = x) =
      (clusterDead S x).map emb := by
    ext ⟨y, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, clusterDead]
    change (¬ Live S (y, j) ∧ y = x) ↔ ∃ k : Fin s, ¬ Live S (x, k) ∧ (x, k) = (y, j)
    constructor
    · rintro ⟨hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨k, hk, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨hk, rfl⟩
  rw [he, card_map]

private lemma rl_sum_clusters (S : Finset (V × V)) :
    RL S = ∑ x : X, #(clusterArcs S x) := by
  unfold RL
  rw [card_eq_sum_card_fiberwise (f := fun e : V × V => e.1.1) (t := (univ : Finset X))
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  let emb : Fin s × Fin s ↪ V × V :=
    ⟨fun p => ((x, p.1), (x, p.2)), fun _ _ h =>
      congrArg (fun e : V × V => (e.1.2, e.2.2)) h⟩
  have he : (univ.filter (fun e : V × V => IsLArc e.1 e.2 ∧ e ∉ S)).filter
      (fun e => e.1.1 = x) = (clusterArcs S x).map emb := by
    ext ⟨⟨y, j⟩, ⟨z, k⟩⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, clusterArcs]
    change (((y = z ∧ j ≠ k) ∧ ((y, j), (z, k)) ∉ S) ∧ y = x) ↔
      ∃ p : Fin s × Fin s, retainedL S x p.1 p.2 ∧ ((x, p.1), (x, p.2)) = ((y, j), (z, k))
    constructor
    · rintro ⟨⟨⟨rfl, hjk⟩, hn⟩, rfl⟩
      exact ⟨(j, k), ⟨hjk, hn⟩, rfl⟩
    · rintro ⟨⟨i, l⟩, h, heq⟩
      rcases Prod.mk.inj heq with ⟨h₁, h₂⟩
      rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h₂ with ⟨rfl, rfl⟩
      exact ⟨⟨⟨rfl, h.1⟩, h.2⟩, rfl⟩
  rw [he, card_map]

private lemma two_choose_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    calc
      _ = (2 * k.choose 2 + k) + (2 * k + 1) := by ring
      _ = _ := by rw [ih]; ring

/-- Lemma 4.3: `R_L/N ≤ a₀/2 - a₀β²/2 + 5/2`, scaled by `2N²`/`N` (`β = dead/N`). -/
theorem RL_bound (σ : Setup) (hF : FieldCard) (hIC : InternalClusterBound)
    (S : Finset (V × V)) (hS : IsCover (G σ) S) :
    2 * N * RL S + a0 * dead S ^ 2 ≤ N ^ 2 * (a0 + 5) := by
  classical
  have hX : Fintype.card X = nV := by
    unfold FieldCard at hF
    simp [X, nV, hF, Fintype.card_pi]
  have hs : a0 + 1 = s := by norm_num [a0, s]
  have hchoose : 2 * s.choose 2 = s * a0 := by
    apply Nat.add_right_cancel (m := s)
    calc
      2 * s.choose 2 + s = s ^ 2 := two_choose_add _
      _ = s * (a0 + 1) := by rw [hs, pow_two]
      _ = s * a0 + s := by ring
  let d : X → ℕ := fun x => #(clusterDead S x)
  let r : X → ℕ := fun x => #(clusterArcs S x)
  have hd : dead S = ∑ x, d x := dead_sum_clusters S
  have hr : RL S = ∑ x, r x := rl_sum_clusters S
  have hlocal (x : X) : 2 * r x + d x ^ 2 ≤ s * (a0 + 4) + d x := by
    have hx : r x + (d x).choose 2 ≤ s.choose 2 + 2 * s := cluster_bound σ hIC S hS x
    calc
      _ = 2 * (r x + (d x).choose 2) + d x := by rw [← two_choose_add (d x)]; ring
      _ ≤ 2 * (s.choose 2 + 2 * s) + d x := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hx) _
      _ = s * (a0 + 4) + d x := by rw [mul_add, hchoose]; ring
  have hsum := sum_le_sum (s := (univ : Finset X)) (fun x _ => hlocal x)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← hr, ← hd, sum_const, card_univ, hX] at hsum
  have hV : Fintype.card V = N := by
    simp only [V, Fintype.card_prod, Fintype.card_fin, hX, N]
  have hdead : dead S ≤ N := by
    rw [← hV]
    exact card_le_univ _
  have hsq : dead S ^ 2 ≤ nV * ∑ x, d x ^ 2 := by
    rw [hd, ← hX, ← card_univ]
    exact sq_sum_le_card_mul_sum_sq
  have htotal : 2 * RL S + (∑ x, d x ^ 2) ≤ N * (a0 + 5) := calc
    _ ≤ N * (a0 + 4) + dead S := by simpa only [nsmul_eq_mul, Nat.cast_id, N, ← mul_assoc] using hsum
    _ ≤ N * (a0 + 4) + N := Nat.add_le_add_left hdead _
    _ = _ := by ring
  have hscaled : a0 * dead S ^ 2 ≤ N * ∑ x, d x ^ 2 := calc
    _ ≤ s * (nV * ∑ x, d x ^ 2) := Nat.mul_le_mul (Nat.sub_le _ _) hsq
    _ = _ := by unfold N; ring
  calc
    2 * N * RL S + a0 * dead S ^ 2 ≤ 2 * N * RL S + N * ∑ x, d x ^ 2 :=
      Nat.add_le_add_left hscaled _
    _ = N * (2 * RL S + ∑ x, d x ^ 2) := by ring
    _ ≤ N * (N * (a0 + 5)) := Nat.mul_le_mul_left N htotal
    _ = _ := by ring

#print axioms RL_bound

end YusterC4
