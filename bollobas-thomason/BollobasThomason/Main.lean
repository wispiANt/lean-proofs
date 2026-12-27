module

public import BollobasThomason.Greedy

@[expose] public section
noncomputable section
open Finset
namespace BollobasThomason
variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
variable {E : I → Finset V} {w : I → ℝ} {k : ℕ}

omit [Fintype V] in
lemma degree_mono (E : I → Finset V) (hw : ∀ i, 0 ≤ w i) : Monotone (degree E w) := by
  intro A B h
  apply sum_le_sum
  intro i _
  by_cases d : Disjoint (E i) B
  · simp [d,d.mono_right h]
  · simp only [d, ite_false]
    split <;> simp [hw]

omit [DecidableEq V] [Fintype V] in
lemma target_pos (hk : 0 < k) (he : ∀ i, k ≤ (E i).card) (hw : ∀ i, 0 ≤ w i)
    (pw : 0 < ∑ i, w i) : 0 < target k E w := by
  have ps (i : I) : 0 < share k (E i).card := by
    have a : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have b : (k : ℝ) ≤ (E i).card := by exact_mod_cast he i
    exact div_pos (by linarith) (by linarith)
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    exact pw.not_ge (sum_nonpos fun i _ => h i)
  exact sum_pos' (fun j _ => mul_nonneg (hw j) (ps j).le)
    ⟨i,mem_univ _,mul_pos hi (ps i)⟩

theorem weighted_aux (hk : 0 < k) (he : ∀ i, k ≤ (E i).card) (hw : ∀ i, 0 ≤ w i)
    (pw : 0 < ∑ i, w i) :
    ∃ c : V → Fin k, Function.Surjective c ∧ ∀ j, target k E w ≤ degree E w (part c j) := by
  let G (B : Finset V) := target k E w ≤ degree E w B
  have hg : Monotone G := fun _ _ sub h => le_trans h (degree_mono E hw sub)
  have empty : ¬G ∅ := by simpa [G,degree] using target_pos hk he hw pw
  have pack : Pack G k := by
    by_contra np
    obtain ⟨A,ha,le⟩ := greedy hg (fun i => hk.trans_le (he i)) hw ∅ empty
    exact ha ((initial hg hk he hw np).trans le)
  obtain ⟨c,hc⟩ := pack
  refine ⟨c, ?_, hc⟩
  intro j
  by_contra h
  have eq : part c j = ∅ := by
    ext v
    simp [part, show c v ≠ j from fun a => h ⟨v,a⟩]
  exact empty (eq ▸ hc j)

theorem weighted : WeightedTheorem := by
  intro V I _ _ _ k E w hk he hw pw
  exact weighted_aux (by omega) he hw pw

omit [Fintype V] in
lemma degree_count (E : I → Finset V) (B : Finset V) :
    degree E (fun _ => 1) B = (count E B : ℝ) := by
  simp [degree, count, card_filter, ite_not]

theorem conjecture : Conjecture := by
  intro V I _ _ _ r E hr hm he
  have pw : 0 < ∑ _ : I, (1 : ℝ) := by simpa using (show 0 < Fintype.card I from hm)
  obtain ⟨c,hc,h⟩ := weighted_aux hr (fun i => (he i).ge) (fun _ => zero_le_one) pw
  refine ⟨c,hc,fun j => ?_⟩
  have a := h j
  simp only [target,he,one_mul,sum_const,card_univ,nsmul_eq_mul,degree_count,share] at a
  have p : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at a
  have b : (r : ℝ) * Fintype.card I ≤ ((2 * r - 1 : ℕ) : ℝ) * count E (part c j) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact_mod_cast b
end BollobasThomason
