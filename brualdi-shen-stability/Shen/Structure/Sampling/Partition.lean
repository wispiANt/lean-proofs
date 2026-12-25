module

public import Shen.Structure.Sampling.Zip
public import Shen.Structure.Interface
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv
open scoped Classical

theorem Law.Sub.two_sided {Ω : Type*} [Fintype Ω] {μ : Law Ω} {f : Ω → ℝ} {v a : ℝ}
    (h : μ.Sub f v) (hv : 0 < v) (ha : 0 ≤ a) :
    μ.pr (fun ω => a ≤ |f ω - μ.E f|) ≤ 2 * Real.exp (-(a^2 / (2*v))) := by
  have h1 := h.upper hv ha
  have h2 := h.lower hv ha
  have : μ.pr (fun ω => a ≤ |f ω - μ.E f|) ≤
      μ.pr (fun ω => μ.E f + a ≤ f ω) + μ.pr (fun ω => f ω ≤ μ.E f - a) := by
    simp only [Law.pr_ind]
    rw [← Law.E_add]
    refine μ.E_mono fun ω => ?_
    by_cases k : a ≤ |f ω - μ.E f|
    · rw [ind_true k]
      rcases le_abs.mp k with k | k
      · rw [ind_true (by linarith : μ.E f + a ≤ f ω)]
        exact le_add_of_nonneg_right (ind_nonneg _)
      · rw [ind_true (by linarith : f ω ≤ μ.E f - a)]
        exact le_add_of_nonneg_left (ind_nonneg _)
    · rw [ind_false k]
      exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  linarith

theorem Law.sub_sample_dec {α : Type*} [Fintype α] [i : DecidableEq α] {n : ℕ} (s : Fin n ↪ α)
    (ψ : Fin n → α → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a x, 0 ≤ ψ a x ∧ ψ a x ≤ B) :
    (Law.unif (Perm α)).Sub (fun σ => ∑ a, ψ a (σ (s a))) (n * (4*B)^2) := by
  obtain rfl : i = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact Law.sub_sample s ψ hB h

theorem Law.perm_avg_dec {α : Type*} [Fintype α] [i : DecidableEq α] (b : α) (φ : α → ℝ) :
    (Law.unif (Perm α)).E (fun σ => φ (σ b)) = (∑ i, φ i) / Fintype.card α := by
  obtain rfl : i = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact Law.perm_avg b φ

/-- An equitable labelling of the rows. -/
theorem equitable {H : Type*} [Fintype H] [Nonempty H] (r : ℕ) :
    ∃ g : Fin r → H, ∀ U, r / Fintype.card H ≤ (univ.filter fun i => g i = U).card ∧
      (univ.filter fun i => g i = U).card ≤ r / Fintype.card H + 1 := by
  let q := Fintype.card H
  have hq : 0 < q := Fintype.card_pos
  let e := Fintype.equivFin H
  refine ⟨fun i => e.symm ⟨i.val % q,Nat.mod_lt _ hq⟩,fun U => ?_⟩
  have hc : (univ.filter fun i : Fin r => e.symm ⟨i.val % q,Nat.mod_lt _ hq⟩ = U).card =
      Nat.count (· ≡ (e U).val [MOD q]) r := by
    rw [Nat.count_eq_card_filter_range,← card_map Fin.valEmbedding]
    congr 1
    ext a
    simp only [mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨i.isLt,?_⟩
      rw [Equiv.symm_apply_eq] at hi
      have := congrArg Fin.val hi
      rw [Nat.ModEq,Nat.mod_eq_of_lt (e U).isLt]
      exact this
    · rintro ⟨ha,h⟩
      refine ⟨⟨a,ha⟩,?_,rfl⟩
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      rw [Nat.ModEq,Nat.mod_eq_of_lt (e U).isLt] at h
      exact h
  rw [hc,Nat.count_modEq_card r hq]
  change r / q ≤ _ ∧ _ ≤ r / q + 1
  constructor
  · exact Nat.le_add_right _ _
  · split <;> omega

/-- Random equitable partition passing every listed cell test. -/
theorem partition {H ι : Type*} [Fintype H] [Nonempty H] [Fintype ι] {r : ℕ} (hr : 0 < r)
    (T : ι → Finset (Fin r)) {k : ℕ} (hk : k = r / Fintype.card H) {a : ℝ} (ha : 0 ≤ a)
    (hb : (Fintype.card ι : ℝ) * Fintype.card H *
      (2 * Real.exp (-(a^2 / (2 * (16 * (k+1)))))) < 1) :
    ∃ cell : Fin r → H, (∀ U, k ≤ (univ.filter fun i => cell i = U).card ∧
        (univ.filter fun i => cell i = U).card ≤ k+1) ∧
      ∀ t U, |(((T t).filter fun i => cell i = U).card : ℝ) - (k:ℝ)/r * (T t).card| ≤ a + 1 := by
  obtain ⟨g,hg⟩ := equitable (H := H) r
  rw [← hk] at hg
  let S : H → Finset (Fin r) := fun U => univ.filter fun i => g i = U
  let s : ∀ U, Fin (S U).card ↪ Fin r := fun U =>
    ((S U).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  let f : ι × H → Perm (Fin r) → ℝ := fun q σ => ∑ x, ind (σ (s q.2 x) ∈ T q.1)
  have cnt (q : ι × H) (σ : Perm (Fin r)) :
      f q σ = (((T q.1).filter fun i => g (σ.symm i) = q.2).card : ℝ) := by
    have e1 : f q σ = ∑ b ∈ S q.2, ind (σ b ∈ T q.1) := by
      simp only [f,s]
      rw [← sum_coe_sort (S q.2) (fun b => ind (σ b ∈ T q.1)),
        ← (S q.2).equivFin.symm.sum_comp]
      rfl
    rw [e1]
    rw [ind_card]
    congr 1
    apply card_bij (fun b _ => σ b)
    · intro b hb
      simp only [S,mem_filter,mem_univ,true_and] at hb ⊢
      exact ⟨hb.2,by simpa using hb.1⟩
    · intro b _ b' _ e; exact σ.injective e
    · intro i hi
      simp only [mem_filter] at hi
      exact ⟨σ.symm i,by simp [S,hi.1,hi.2],by simp⟩
  have sub (q) : (Law.unif (Perm (Fin r))).Sub (f q) (16 * (k+1)) := by
    refine (Law.sub_sample_dec (s q.2) (fun _ i => ind (i ∈ T q.1)) zero_le_one
      fun _ _ => ⟨ind_nonneg _,ind_le_one _⟩).mono ?_
    have : ((S q.2).card : ℝ) ≤ k+1 := by exact_mod_cast (hg q.2).2
    linarith
  have mean (q) : (Law.unif (Perm (Fin r))).E (f q) = (S q.2).card * (T q.1).card / r := by
    simp only [f,Law.E_sum,fun x => Law.perm_avg_dec (s q.2 x) (fun i => ind (i ∈ T q.1)),sum_ind,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  obtain ⟨σ,hσ⟩ := (Law.unif (Perm (Fin r))).avoid
    (fun q σ => a ≤ |f q σ - (Law.unif (Perm (Fin r))).E (f q)|)
    (fun _ => 2 * Real.exp (-(a^2 / (2 * (16 * (k+1))))))
    (fun q => (sub q).two_sided (by positivity) ha)
    (by rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]; exact hb)
  refine ⟨fun i => g (σ.symm i),fun U => ?_,fun t U => ?_⟩
  · have : (univ.filter fun i => g (σ.symm i) = U).card = (S U).card := by
      apply card_bij (fun i _ => σ.symm i)
      · intro i hi; simpa [S] using hi
      · intro b _ b' _ e; exact σ.symm.injective e
      · intro b hb; exact ⟨σ b,by simpa [S] using hb,by simp⟩
    rw [this]
    exact hg U
  · have h := not_le.mp (hσ (t,U))
    rw [cnt,mean] at h
    dsimp only at h
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hT : ((T t).card : ℝ) / r ≤ 1 := by
      rw [div_le_one hr']
      have := card_le_univ (T t)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT0 : 0 ≤ ((T t).card : ℝ) / r := by positivity
    have l : (k:ℝ) ≤ (S U).card := by exact_mod_cast (hg U).1
    have u : ((S U).card:ℝ) ≤ k+1 := by exact_mod_cast (hg U).2
    have e : ((S U).card:ℝ) * (T t).card / r - (k:ℝ)/r * (T t).card =
        ((S U).card - k) * ((T t).card / r) := by ring
    have h1 : 0 ≤ ((S U).card - (k:ℝ)) * ((T t).card / r) := mul_nonneg (by linarith) hT0
    have h2 : ((S U).card - (k:ℝ)) * ((T t).card / r) ≤ 1 :=
      (mul_le_mul (by linarith : (S U).card - (k:ℝ) ≤ 1) hT hT0 zero_le_one).trans (by norm_num)
    rw [abs_lt] at h
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]

end BrualdiShen.Sampling
