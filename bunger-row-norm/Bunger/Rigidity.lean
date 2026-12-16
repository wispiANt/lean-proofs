module

public import Bunger.Tournament

@[expose] public section

open Matrix Finset
noncomputable section
namespace Bunger
variable {n : ℕ}

/-- Independent row and column signs and a common permutation put A in staircase form. -/
def StaircaseForm (A : Matrix (Fin n) (Fin n) ℝ) :=
  ∃ (r c : Fin n → ℝ) (e : Equiv.Perm (Fin n)), Signed r ∧ Signed c ∧
    ∀ i j, r i * A i j * c j = staircase (e i) (e j)

lemma staircase_obstruction (hn : 0 < n) (x : Fin n → ℝ) :
    ¬ ∀ i, |x i| < |∑ j, staircase i j * x j| := by
  intro h
  let T := ∑ j, x j
  let y := fun s : Finset (Fin n) ↦ T - 2*(∑ j ∈ s, x j)
  have step (i : Fin n) (s : Finset (Fin n)) (hs : ∀ j, j ∈ s ↔ j < i) :
      0 < y s * y (insert i s) := by
    have hi : i ∉ s := fun hi ↦ lt_irrefl _ ((hs i).mp hi)
    have e : (∑ j, staircase i j * x j) = y s - x i := by
      unfold y T
      rw [← show univ.filter (fun j ↦ j < i) = s by ext j; simp [hs], sum_filter]
      conv_rhs => rhs; rw [show x i = ∑ j, if j = i then x j else 0 by simp]
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with a|a|a
      · simp [staircase,a,a.not_gt,a.ne']
      · simp [staircase,a]
      simp [staircase,a,a.not_gt,a.ne,a.ne']
      ring
    have he := h i
    rw [e] at he
    have hp := pow_lt_pow_left₀ he (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs,sq_abs] at hp
    unfold y at *
    rw [sum_insert hi]
    nlinarith
  have inv (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
      s.Nonempty → 0 < T * y s := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert i s hi ih =>
      intro _
      have eq (j) : j ∈ s ↔ j < i := by
        refine ⟨hi j,fun hj ↦ ?_⟩
        exact (mem_insert.mp (hs i (mem_insert_self ..) j hj)).resolve_left hj.ne
      have hp := step i s eq
      rcases s.eq_empty_or_nonempty with e|e
      · subst s
        simpa [y] using hp
      have hh := ih (fun k hk j hj ↦ (eq j).mpr (hj.trans (hi k hk))) e
      rcases mul_pos_iff.mp hp with a|a <;> rcases mul_pos_iff.mp hh with b|b
      · exact mul_pos b.1 a.2
      · linarith
      · linarith
      exact mul_pos_of_neg_of_neg b.1 a.2
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he := inv univ (by simp) univ_nonempty
  change 0 < T * (T - 2*T) at he
  nlinarith [sq_nonneg T]

theorem StaircaseForm.not_strict {A : Matrix (Fin n) (Fin n) ℝ} (h : StaircaseForm A)
    (hn : 0 < n) : ¬ Strict A := by
  obtain ⟨r,c,e,hr,hc,hb⟩ := h
  rintro ⟨x,hx⟩
  let z := c*x
  have ez : c*z = x := by
    ext i
    have hi : c i ^ 2 = 1 := by rw [← sq_abs,hc]; norm_num
    change c i * (c i * x i) = x i
    rw [← mul_assoc,← sq,hi,one_mul]
  apply staircase_obstruction hn (z ∘ e.symm)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [← Equiv.sum_comp e]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,← hb]
  change |c j * x j| < |(switch A r c *ᵥ z) j|
  rw [switch_apply A hr,ez,abs_mul,hc,one_mul]
  exact hx j

/-- Classification for the ordinary Euclidean row bound. -/
theorem rigidity (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n)
    (h : ∀ i, (n : ℝ)-1 ≤ ∑ j, A i j ^ 2) :
    (¬ ∃ x : Fin n → ℝ, ∀ i, |x i| < |(A *ᵥ x) i|) ↔ StaircaseForm A := by
  refine ⟨fun hs ↦ ?_,fun hf ↦ hf.not_strict (by omega)⟩
  have hn' : 3 ≤ Fintype.card (Fin n) := by simpa
  have h' : ∀ i, (Fintype.card (Fin n) : ℝ)-1 ≤ ∑ j, A i j ^ 2 := by
    simpa only [Fintype.card_fin] using h
  have hg : ¬ Gain A := fun g ↦ hs (extend_gain A hn' h' g)
  obtain ⟨hd,ha⟩ := entries A hn' h' hg
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨r,c,hr,hc,hd',ha',ho⟩ := normalize A o hd ha
  let B := switch A r c
  have hb : ¬ Gain B := fun g ↦ hg (unswitch A hr hc g)
  have sk := skew B o hd' ha' ho hb
  obtain ⟨e,he⟩ := order_signs B hd' ha' sk (transitive B o hd' ha' ho hb sk)
  exact ⟨r,c,e,hr,hc,he⟩

end Bunger
