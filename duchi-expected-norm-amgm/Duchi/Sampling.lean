module

public import Duchi.Results

@[expose] public section

/-! Identification of both means with uniform sums over functions and embeddings. -/
noncomputable section
namespace Duchi
open Finset Equiv
variable {n m : ℕ}

lemma allWords (m : ℕ) (f : List (Fin n) → ℝ) :
    iid m f = ∑ w : Fin m → Fin n, f (List.ofFn w) := by
  induction m generalizing f with
  | zero => simp [iid]
  | succ m ih =>
    rw [iid,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin n))
      (fun w => f (List.ofFn w)),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ih]
    apply sum_congr rfl
    intro w _
    change f (i::List.ofFn w) = f (List.ofFn (Fin.cons i w))
    rw [List.ofFn_succ]
    simp

lemma transitive {l r : List (Fin n)} (hl : l.Nodup) (hr : r.Nodup)
    (h : l.length = r.length) : ∃ σ : Perm (Fin n), l.map σ = r := by
  induction l generalizing r with
  | nil =>
    have e : r = [] := List.length_eq_zero_iff.mp h.symm
    exact ⟨1, e.symm⟩
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
      obtain ⟨hb,hr⟩ := List.nodup_cons.mp hr
      obtain ⟨σ,rfl⟩ := ih hl hr (Nat.succ.inj h)
      refine ⟨swap (σ a) b * σ,?_⟩
      rw [List.map_cons,Perm.mul_apply,swap_apply_left]
      congr 1
      apply List.map_congr_left
      intro x hx
      exact swap_apply_of_ne_of_ne (σ.injective.ne (ne_of_mem_of_not_mem hx ha))
        (fun e => hb (List.mem_map.mpr ⟨x,hx,e⟩))

lemma distinctWords (l : List (Fin n)) (hl : l.Nodup) (h : l.length = m)
    (f : List (Fin n) → ℝ) :
    D l f = (∑ w : Fin m ↪ Fin n, f (List.ofFn w)) / (n.descFactorial m : ℝ) := by
  have u (w : Fin m ↪ Fin n) : shuffle (List.ofFn w) f = shuffle l f := by
    obtain ⟨σ,e⟩ := transitive hl (List.nodup_ofFn.mpr w.injective) (by simpa using h)
    rw [← e,reshuffle]
  have v (σ : Perm (Fin n)) :
      (∑ w : Fin m ↪ Fin n, f ((List.ofFn w).map σ)) =
        ∑ w : Fin m ↪ Fin n, f (List.ofFn w) := by
    apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) σ)
    intro w
    rw [List.map_ofFn]
    rfl
  have e : (∑ w : Fin m ↪ Fin n, shuffle (List.ofFn w) f) =
      ∑ _ : Perm (Fin n), ∑ w : Fin m ↪ Fin n, f (List.ofFn w) := by
    unfold shuffle
    rw [sum_comm]
    exact sum_congr rfl (fun σ _ => v σ)
  simp only [u,sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,Fintype.card_fin] at e
  have cp : (0:ℝ) < Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have mn : m ≤ n := by simpa [h] using hl.length_le_card
  have dp : (0:ℝ) < n.descFactorial m := by exact_mod_cast Nat.descFactorial_pos.mpr mn
  unfold D
  rw [div_eq_div_iff cp.ne' dp.ne']
  linarith only [e]

end Duchi
