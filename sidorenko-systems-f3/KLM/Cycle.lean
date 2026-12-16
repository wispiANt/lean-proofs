module

public import KLM.Basic

@[expose] public section

noncomputable section
namespace KLM.Cycle
open Finset
open scoped Classical

theorem equations (x : I → F) : P x ↔
    x 0 + x 1 = x 2 + x 3 ∧ x 2 - x 3 = x 4 - x 5 ∧
    x 4 + x 5 = x 6 + x 7 ∧ x 6 - x 7 = x 0 - x 1 := by
  change matrix x = 0 ↔ _
  simp [funext_iff, Fin.forall_fin_succ, matrix, sub_eq_zero]

variable {G : Type} [AddCommGroup G]

def labels (a b c d : G) : I → G :=
  ![-a-d, d-a, -a-b, b-a, -c-b, b-c, -c-d, d-c]

private theorem plus (a b : F) : -a-b + (b-a) = a := by revert a b; decide
private theorem minus (a b : F) : -a-b - (b-a) = b := by revert a b; decide
private theorem inv₁ (a b : F) : -(a+b)-(a-b) = a := by revert a b; decide
private theorem inv₂ (a b : F) : (a-b)-(a+b) = b := by revert a b; decide

theorem full_rank : Function.Surjective system := by
  intro r
  refine ⟨![-r 0, -r 0, -r 1, r 1, -r 2, -r 2, -r 3, r 3], ?_⟩
  change matrix _ = r
  funext i
  fin_cases i <;> simp [matrix] <;>
    first | exact (show ∀ x : F, -x + -x = x by decide) _
          | exact (show ∀ x : F, -x - x = x by decide) _

theorem valid (a b c d : F) : P (labels a b c d) := by
  rw [equations]
  simp [labels,minus]

theorem recover (x : I → F) (h : P x) :
    labels (x 0+x 1) (x 2-x 3) (x 4+x 5) (x 6-x 7) = x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (equations x).mp h
  funext i
  fin_cases i <;> simp [labels,-neg_add_rev]
  all_goals first | rw [h₄, inv₁] | rw [h₄, inv₂] | rw [h₁, inv₁] | rw [h₁, inv₂]
                  | rw [h₂, inv₁] | rw [h₂, inv₂] | rw [h₃, inv₁] | rw [h₃, inv₂]

theorem irredundant : Irredundant P := by
  let test (k : V) := labels (if k = 0 then (1:F) else 0) (if k = 1 then 1 else 0)
    (if k = 2 then 1 else 0) (if k = 3 then 1 else 0)
  have sep : ∀ i j : I, i ≠ j → ∃ k, test k i ≠ test k j := by
    unfold test
    decide +kernel
  intro i j hij
  obtain ⟨k,hk⟩ := sep i j hij
  exact ⟨_, valid _ _ _ _, hk⟩

def wt (z : F) : ℕ := if z = 0 then 0 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem distance (x : I → F) (h : P x) (hx : x ≠ 0) :
    4 ≤ #{i | x i ≠ 0} := by
  have bound : ∀ a b c d : F, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      4 ≤ wt (-a-d) + (wt (d-a) + (wt (-a-b) + (wt (b-a) +
        (wt (-c-b) + (wt (b-c) + (wt (-c-d) + wt (d-c))))))) := by decide +kernel
  have aux (a b c d : F) (hn : labels a b c d ≠ 0) :
      4 ≤ #{i | labels a b c d i ≠ 0} := by
    have nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
      by_contra! bad
      obtain ⟨rfl,rfl,rfl,rfl⟩ := bad
      exact hn (by funext i; fin_cases i <;> simp [labels])
    rw [card_filter]
    have hw (i : I) : (if labels a b c d i ≠ 0 then 1 else 0) = wt (labels a b c d i) := by
      by_cases h : labels a b c d i = 0 <;> simp [wt,h]
    simp_rw [hw]
    simpa [Fin.sum_univ_succ,labels] using bound a b c d nz
  rw [← recover x h] at hx ⊢
  exact aux _ _ _ _ hx

section Count
variable [Fintype G] [Nonempty G]

omit [AddCommGroup G] in
theorem box (W : G → G → ℚ) :
    avg (fun a => avg (W a)) ^ 4 ≤ avg (fun a => avg (fun c =>
      avg (fun b => avg (fun d => W a d * W a b * W c b * W c d)))) := by
  let B a c := avg (fun b => W a b * W c b)
  have h : avg (fun a => avg (W a)) ^ 2 ≤ avg (fun a => avg (B a)) := by
    rw [avg_comm W]
    refine (avg_sq _).trans_eq ?_
    unfold B
    conv => rhs; arg 1; ext a; rw [avg_comm]
    rw [avg_comm (fun a b => avg fun c => W a b * W c b)]
    simp_rw [avg_left, avg_right, sq]
  have h₂ := avg_mono (fun a => avg_sq (B a))
  have h₃ := (avg_sq (fun a => avg (B a))).trans h₂
  calc
    _ = (avg (fun a => avg (W a)) ^ 2)^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) h 2).trans h₃
    _ = _ := by
      apply avg_congr; intro a
      apply avg_congr; intro c
      unfold B
      simp_rw [show ∀ b d, W a d * W a b * W c b * W c d =
        W a b * W c b * (W a d * W c d) from fun b d => by ring, avg_left, avg_right, sq]
end Count

def param {n : ℕ} (u : Space n × Space n × Space n × Space n) :=
  labels u.1 u.2.2.1 u.2.1 u.2.2.2

theorem sidorenko : Sidorenko P 4 := by
  intro n A
  let W (a b : Space n) := ind A (-a-b) * ind A (b-a)
  have mass : avg (fun a => avg (W a)) = avg (ind A) ^ 2 := by
    let e : Space n × Space n ≃ Space n × Space n :=
      ⟨fun p => (-p.1-p.2,p.2-p.1), fun p => (p.1+p.2,p.1-p.2),
        by intro p; ext j; exact plus _ _; exact minus _ _,
        by intro p; ext j; exact inv₁ _ _; exact inv₂ _ _⟩
    have h := avg_equiv e (fun p => ind A p.1 * ind A p.2)
    rw [avg_prod, avg_prod (fun p => ind A p.1 * ind A p.2)] at h
    simp only [avg_left, avg_right, sq, e, W, Equiv.coe_fn_mk] at h ⊢
    exact h
  apply sufficient P A 4 (@param n)
  · let read (x : I → Space n) := (x 0+x 1, x 4+x 5, x 2-x 3, x 6-x 7)
    suffices Function.LeftInverse read param from this.injective
    intro u
    ext j <;> first | exact plus _ _ | exact minus _ _
  · intro u j
    exact valid (u.1 j) (u.2.2.1 j) (u.2.1 j) (u.2.2.2 j)
  · simp only [Fintype.card_prod, Fintype.card_fin]; ring
  · rw [Fintype.card_fin, pow_mul (avg (ind A)) 2 4, ← mass]
    refine (box W).trans_eq ?_
    simp only [avg_prod, param, labels, W, Fin.prod_univ_succ, Finset.prod_empty,
      Finset.univ_eq_empty, Matrix.cons_val_zero, Matrix.cons_val_succ]
    iterate 4 (apply avg_congr; intro)
    simp [mul_assoc]

end KLM.Cycle
