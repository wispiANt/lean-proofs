module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import FixedProof.Scores.ExE
public import FixedProof.Scores.LatA

@[expose] public section

/-! # Independent random swaps of positions -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the product of the swaps `(i s, j s)`, `s ∈ S`: every `i s` is exchanged with `j s` -/
noncomputable def swp {N : ℕ} (i j : ι → Fin N) (S : Finset ι) : Equiv.Perm (Fin N) := (S.toList.map fun s => Equiv.swap (i s) (j s)).prod

structure Dis {N : ℕ} (i j : ι → Fin N) : Prop where
  ii : Function.Injective i
  jj : Function.Injective j
  ij : ∀ s s', i s ≠ j s'

variable {N : ℕ} {i j : ι → Fin N}

theorem Dis.comm (h : Dis i j) {s s' : ι} (hs : s ≠ s') : Commute (Equiv.swap (i s) (j s)) (Equiv.swap (i s') (j s')) := by
  apply Equiv.Perm.Disjoint.commute
  rw [Equiv.Perm.disjoint_iff_disjoint_support, Equiv.Perm.support_swap (h.ij _ _), Equiv.Perm.support_swap (h.ij _ _), disjoint_left]
  intro x hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy
  · exact hs (h.ii hy)
  · exact h.ij _ _ hy
  · exact h.ij _ _ hy.symm
  · exact hs (h.jj hy)

theorem swp_empty : swp i j (∅ : Finset ι) = 1 := by simp [swp]

theorem swp_insert (h : Dis i j) {S : Finset ι} {s : ι} (hs : s ∉ S) : swp i j (insert s S) = Equiv.swap (i s) (j s) * swp i j S := by
  unfold swp
  have p := ((toList_insert hs).map fun s => Equiv.swap (i s) (j s))
  have c : ((insert s S).toList.map fun s => Equiv.swap (i s) (j s)).Pairwise Commute := by
    rw [List.pairwise_map]
    exact (nodup_toList _).imp fun hab => h.comm hab
  rw [p.prod_eq' c, List.map_cons, List.prod_cons]

theorem swp_comm (h : Dis i j) {S : Finset ι} {s : ι} (hs : s ∉ S) : Commute (Equiv.swap (i s) (j s)) (swp i j S) := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; exact Commute.one_right _
  | insert a S ha ih =>
    rw [swp_insert h ha]
    exact (h.comm fun e => hs (by rw [e]; exact mem_insert_self _ _)).mul_right (ih fun e => hs (mem_insert_of_mem e))

theorem swp_sq (h : Dis i j) (S : Finset ι) : swp i j S * swp i j S = 1 := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty, one_mul]
  | insert a S ha ih =>
    rw [swp_insert h ha, mul_assoc, ← mul_assoc (swp i j S), ← (swp_comm h ha).eq, mul_assoc, ih, mul_one, Equiv.swap_mul_self]

theorem swp_fix (h : Dis i j) {S : Finset ι} {x : Fin N} (h1 : ∀ s, x ≠ i s) (h2 : ∀ s, x ≠ j s) : swp i j S x = x := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; rfl
  | insert a S ha ih => rw [swp_insert h ha, Equiv.Perm.mul_apply, ih, Equiv.swap_apply_of_ne_of_ne (h1 a) (h2 a)]

theorem swp_i (h : Dis i j) {S : Finset ι} {s : ι} : swp i j S (i s) = if s ∈ S then j s else i s := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; simp
  | insert a S ha ih =>
    rw [swp_insert h ha, Equiv.Perm.mul_apply, ih]
    by_cases e : s = a
    · subst e; rw [if_neg ha, if_pos (mem_insert_self _ _), Equiv.swap_apply_left]
    · have : (s ∈ insert a S) ↔ s ∈ S := by rw [mem_insert]; tauto
      simp only [this]
      split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne (h.ij _ _).symm fun q => e (h.jj q)
      · exact Equiv.swap_apply_of_ne_of_ne (fun q => e (h.ii q)) (h.ij _ _)

theorem swp_j (h : Dis i j) {S : Finset ι} {s : ι} : swp i j S (j s) = if s ∈ S then i s else j s := by
  induction S using Finset.induction_on with
  | empty => rw [swp_empty]; simp
  | insert a S ha ih =>
    rw [swp_insert h ha, Equiv.Perm.mul_apply, ih]
    by_cases e : s = a
    · subst e; rw [if_neg ha, if_pos (mem_insert_self _ _), Equiv.swap_apply_right]
    · have : (s ∈ insert a S) ↔ s ∈ S := by rw [mem_insert]; tauto
      simp only [this]
      split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne (fun q => e (h.ii q)) (h.ij _ _)
      · exact Equiv.swap_apply_of_ne_of_ne (h.ij _ _).symm fun q => e (h.jj q)

/-- weights of the subsets of `S` -/
noncomputable def wts (p : ℝ) (S A : Finset ι) : ℝ := p ^ A.card * (1 - p) ^ (S \ A).card

/-- **Independent swaps with probability `p`**: the mean square change is at most `p` times the sum of the changes for the single swaps. -/
theorem swaps_sq {i j : ι → Fin U.card} (h : Dis i j) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (φ : Od U → Od V → ℝ) :
    ∑ A : Finset ι, Sc.wt p A * E2 U V (fun w w' => (φ ((swp i j A).trans w) w' - φ w w') ^ 2) ≤
      p * ∑ s, E2 U V fun w w' => (φ ((Equiv.swap (i s) (j s)).trans w) w' - φ w w') ^ 2 := by
  have inv : ∀ (g : Equiv.Perm (Fin U.card)) (F : Od U → Od V → ℝ), E2 U V (fun w w' => F (g.trans w) w') = E2 U V F := fun g F => by
    have := E2_act g (Equiv.refl (Fin V.card)) F
    simpa only [Equiv.refl_trans] using this
  -- correlations
  have C : ∀ (ψ : Od U → Od V → ℝ) (g : Equiv.Perm (Fin U.card)), E2 U V (fun w w' => (ψ (g.trans w) w' - ψ w w') ^ 2) =
      2 * E2 U V (fun w w' => ψ w w' ^ 2) - 2 * E2 U V fun w w' => ψ (g.trans w) w' * ψ w w' := by
    intro ψ g
    have e : (fun w w' => (ψ (g.trans w) w' - ψ w w') ^ 2) = fun w w' => (ψ (g.trans w) w' ^ 2 + ψ w w' ^ 2) - 2 * (ψ (g.trans w) w' * ψ w w') := by
      funext w w'; ring
    rw [e, E2_sub, E2_add, E2_mul, inv g fun w w' => ψ w w' ^ 2]; ring
  have key : ∀ (S : Finset ι) (ψ : Od U → Od V → ℝ), E2 U V (fun w w' => ψ w w' ^ 2) - ∑ A ∈ S.powerset, wts p S A * E2 U V (fun w w' => ψ ((swp i j A).trans w) w' * ψ w w') ≤
      p * ∑ s ∈ S, (E2 U V (fun w w' => ψ w w' ^ 2) - E2 U V fun w w' => ψ ((Equiv.swap (i s) (j s)).trans w) w' * ψ w w') := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro ψ
      have : ∀ (w : Od U), (1 : Equiv.Perm (Fin U.card)).trans w = w := fun w => Equiv.refl_trans _
      simp [wts, swp_empty, this, sq]
    | insert a S ha ih =>
      intro ψ
      set σ := Equiv.swap (i a) (j a)
      set χ : Od U → Od V → ℝ := fun w w' => ψ w w' - ψ (σ.trans w) w' with hχ
      have one : ∀ A ∈ S.powerset, E2 U V (fun w w' => ψ ((swp i j (insert a A)).trans w) w' * ψ w w') =
          E2 U V (fun w w' => ψ ((swp i j A).trans w) w' * ψ w w') - 1 / 2 * E2 U V fun w w' => χ ((swp i j A).trans w) w' * χ w w' := by
        intro A hA
        have hA' : a ∉ A := fun h => ha (mem_powerset.1 hA h)
        set τ := swp i j A
        have cm : σ * τ = τ * σ := (swp_comm h hA').eq
        have t1 : ∀ w : Od U, (swp i j (insert a A)).trans w = σ.trans (τ.trans w) := fun w => by
          rw [swp_insert h hA', cm]; rfl
        have t2 : ∀ w : Od U, σ.trans (τ.trans w) = τ.trans (σ.trans w) := fun w => by
          have : (τ * σ).trans w = (σ * τ).trans w := by rw [cm]
          exact this
        have t3 : ∀ w : Od U, σ.trans (σ.trans w) = w := fun w => by
          rw [← Equiv.trans_assoc]; ext x; simp [σ]
        -- `E ψ(τσ w) ψ(σ w) = E ψ(τ w) ψ(w)` and `E ψ(τ w) ψ(σ w) = E ψ(τσ w) ψ(w)`
        have e1 := inv σ fun w w' => ψ (τ.trans w) w' * ψ w w'
        have e2 := inv σ fun w w' => ψ (τ.trans w) w' * ψ (σ.trans w) w'
        simp only [t3] at e2
        simp only [t1, hχ, sub_mul, mul_sub]
        rw [E2_sub, E2_sub, E2_sub]
        simp only [t2] at e1 e2 ⊢
        linarith
      have le1 : ∀ A ∈ S.powerset, E2 U V (fun w w' => χ ((swp i j A).trans w) w' * χ w w') ≤ E2 U V fun w w' => χ w w' ^ 2 := by
        intro A _
        have := C χ (swp i j A)
        have p := E2_nonneg (U := U) (V := V) (F := fun w w' => (χ ((swp i j A).trans w) w' - χ w w') ^ 2) fun _ _ => sq_nonneg _
        linarith
      have χ2 : E2 U V (fun w w' => χ w w' ^ 2) = 2 * (E2 U V (fun w w' => ψ w w' ^ 2) - E2 U V fun w w' => ψ (σ.trans w) w' * ψ w w') := by
        have := C ψ σ
        have e : (fun w w' => χ w w' ^ 2) = fun w w' => (ψ (σ.trans w) w' - ψ w w') ^ 2 := by funext w w'; simp only [hχ]; ring
        rw [e, this]; ring
      have wsum : ∀ T : Finset ι, ∑ A ∈ T.powerset, wts p T A = 1 := by
        intro T
        have := prod_add (fun _ : ι => p) (fun _ => 1 - p) T
        simp only [prod_const] at this
        unfold wts; rw [← this]; simp
      have w0 : ∀ A, 0 ≤ wts p S A := fun A => mul_nonneg (pow_nonneg p0 _) (pow_nonneg (by linarith) _)
      have split : ∑ A ∈ (insert a S).powerset, wts p (insert a S) A * E2 U V (fun w w' => ψ ((swp i j A).trans w) w' * ψ w w') =
          (1 - p) * ∑ A ∈ S.powerset, wts p S A * E2 U V (fun w w' => ψ ((swp i j A).trans w) w' * ψ w w') +
          p * ∑ A ∈ S.powerset, wts p S A * E2 U V (fun w w' => ψ ((swp i j (insert a A)).trans w) w' * ψ w w') := by
        rw [sum_powerset_insert ha, mul_sum, mul_sum]
        congr 1 <;> refine sum_congr rfl fun A hA => ?_
        · have hA' : a ∉ A := fun h => ha (mem_powerset.1 hA h)
          have : (insert a S \ A).card = (S \ A).card + 1 := by
            rw [insert_sdiff_of_notMem _ hA', card_insert_of_notMem fun h => ha (mem_sdiff.1 h).1]
          unfold wts; rw [this, pow_succ]; ring
        · have hA' : a ∉ A := fun h => ha (mem_powerset.1 hA h)
          have : insert a S \ insert a A = S \ A := by
            ext x; simp only [mem_sdiff, mem_insert]
            constructor
            · rintro ⟨h1 | h1, h2⟩
              · exact absurd (.inl h1) h2
              · exact ⟨h1, fun h => h2 (.inr h)⟩
            · rintro ⟨h1, h2⟩; exact ⟨.inr h1, by rintro (h | h); exacts [ha (h ▸ h1), h2 h]⟩
          unfold wts; rw [this, card_insert_of_notMem hA', pow_succ]; ring
      have low : ∑ A ∈ S.powerset, wts p S A * E2 U V (fun w w' => ψ ((swp i j (insert a A)).trans w) w' * ψ w w') ≥
          ∑ A ∈ S.powerset, wts p S A * E2 U V (fun w w' => ψ ((swp i j A).trans w) w' * ψ w w') -
            (E2 U V (fun w w' => ψ w w' ^ 2) - E2 U V fun w w' => ψ (σ.trans w) w' * ψ w w') := by
        have l : ∑ A ∈ S.powerset, wts p S A * (E2 U V (fun w w' => ψ ((swp i j A).trans w) w' * ψ w w') -
            (E2 U V (fun w w' => ψ w w' ^ 2) - E2 U V fun w w' => ψ (σ.trans w) w' * ψ w w')) ≤
            ∑ A ∈ S.powerset, wts p S A * E2 U V (fun w w' => ψ ((swp i j (insert a A)).trans w) w' * ψ w w') := by
          refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (w0 A)
          rw [one A hA]; have := le1 A hA; rw [χ2] at this; linarith
        simp only [mul_sub] at l
        rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, wsum] at l
        linarith
      have := ih ψ
      rw [split, sum_insert ha]
      have := mul_le_mul_of_nonneg_left low p0
      linarith
  have k := key univ φ
  rw [powerset_univ] at k
  have wtot : ∑ A : Finset ι, Sc.wt p A = 1 := Sc.wt_sum p
  have e : ∀ A : Finset ι, wts p univ A = Sc.wt p A := fun A => rfl
  simp only [e] at k
  set Q := E2 U V fun w w' => φ w w' ^ 2
  have l : ∑ A : Finset ι, Sc.wt p A * E2 U V (fun w w' => (φ ((swp i j A).trans w) w' - φ w w') ^ 2) =
      2 * Q - 2 * ∑ A : Finset ι, Sc.wt p A * E2 U V fun w w' => φ ((swp i j A).trans w) w' * φ w w' := by
    rw [mul_sum, ← one_mul (2 * Q), ← wtot, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun A _ => by rw [C]; ring
  have r : ∑ s, E2 U V (fun w w' => (φ ((Equiv.swap (i s) (j s)).trans w) w' - φ w w') ^ 2) =
      2 * ∑ s, (Q - E2 U V fun w w' => φ ((Equiv.swap (i s) (j s)).trans w) w' * φ w w') := by
    rw [mul_sum]; exact sum_congr rfl fun s _ => by rw [C]; ring
  rw [l, r]; linarith

end Last
