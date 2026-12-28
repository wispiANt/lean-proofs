module

public import FixedProof.Packets.Defs
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Moments over a uniform placement of the labels
-/

open Finset

namespace Packets

section
variable {Q Λ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Λ] [DecidableEq Λ]

section mean
variable {α : Type*} [Fintype α]
lemma mm_add (f g : α → ℝ) : Mod16.mean (fun x => f x + g x) = Mod16.mean f + Mod16.mean g := by unfold Mod16.mean; rw [sum_add_distrib, add_div]
lemma mm_mul (c : ℝ) (f : α → ℝ) : Mod16.mean (fun x => c * f x) = c * Mod16.mean f := by unfold Mod16.mean; rw [← mul_sum, mul_div_assoc]
lemma mm_sum {β : Type*} (s : Finset β) (f : β → α → ℝ) : Mod16.mean (fun x => ∑ b ∈ s, f b x) = ∑ b ∈ s, Mod16.mean (f b) := by
  unfold Mod16.mean; rw [sum_comm, sum_div]
lemma mm_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : Mod16.mean f ≤ Mod16.mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
lemma mm_const [Nonempty α] (c : ℝ) : Mod16.mean (fun _ : α => c) = c := by
  unfold Mod16.mean; rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]; exact_mod_cast Fintype.card_ne_zero
end mean

lemma mean_rel (π : Equiv.Perm Q) (G : (Q ≃ Λ) → ℝ) : Mod16.mean (fun σ => G (π.trans σ)) = Mod16.mean G := by
  unfold Mod16.mean; congr 1
  exact Equiv.sum_comp (Equiv.equivCongr π.symm (Equiv.refl Λ)) G

lemma exists_move {k : ℕ} {e e' : Fin k → Q} (h : Function.Injective e) (h' : Function.Injective e') : ∃ π : Equiv.Perm Q, ∀ i, π (e i) = e' i := by
  classical
  refine ⟨((Equiv.ofInjective e h).symm.trans (Equiv.ofInjective e' h')).extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
  have : (⟨e i, ⟨i, rfl⟩⟩ : Set.range e) = Equiv.ofInjective e h i := rfl
  simp only [Equiv.trans_apply]; erw [this, Equiv.symm_apply_apply]; rfl

/-- means depend on the number of positions only -/
lemma mean_move {k : ℕ} {e e' : Fin k → Q} (h : Function.Injective e) (h' : Function.Injective e') (G : (Fin k → Λ) → ℝ) :
    Mod16.mean (fun σ : Q ≃ Λ => G fun i => σ (e i)) = Mod16.mean fun σ : Q ≃ Λ => G fun i => σ (e' i) := by
  obtain ⟨π, hπ⟩ := exists_move h h'
  have := mean_rel π fun σ : Q ≃ Λ => G fun i => σ (e i)
  simp only [Equiv.trans_apply, hπ] at this
  exact this.symm

variable [Nonempty (Q ≃ Λ)] {c : Λ → ℝ} (h0 : ∑ x, c x = 0) (h1 : ∑ x, c x ^ 2 = 1)
include h0 h1

omit h0 in
lemma mean_one (q : Q) : Mod16.mean (fun σ : Q ≃ Λ => c (σ q) ^ 2) = 1 / Fintype.card Q := by
  have a : ∀ q', Mod16.mean (fun σ : Q ≃ Λ => c (σ q') ^ 2) = Mod16.mean (fun σ : Q ≃ Λ => c (σ q) ^ 2) := fun q' =>
    mean_move (e := fun _ : Fin 1 => q') (e' := fun _ : Fin 1 => q) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) fun x => c (x 0) ^ 2
  have b := mm_sum univ fun (q' : Q) (σ : Q ≃ Λ) => c (σ q') ^ 2
  have d : ∀ σ : Q ≃ Λ, ∑ q', c (σ q') ^ 2 = 1 := fun σ => by rw [← h1]; exact Equiv.sum_comp σ fun x => c x ^ 2
  simp only [d, a] at b
  rw [mm_const, sum_const, card_univ, nsmul_eq_mul] at b
  have : (Fintype.card Q : ℝ) ≠ 0 := by intro h; rw [h, zero_mul] at b; norm_num at b
  field_simp; linarith

lemma mean_two {q p : Q} (hqp : q ≠ p) : (Fintype.card Q - 1 : ℝ) * Mod16.mean (fun σ : Q ≃ Λ => c (σ q) * c (σ p)) = -(1 / Fintype.card Q) := by
  have a : ∀ q' ∈ univ.erase q, Mod16.mean (fun σ : Q ≃ Λ => c (σ q) * c (σ q')) = Mod16.mean (fun σ : Q ≃ Λ => c (σ q) * c (σ p)) := fun q' hq' => by
    have i1 : ∀ p : Q, q ≠ p → Function.Injective ![q, p] := fun p hp i j => by fin_cases i <;> fin_cases j <;> simp [hp, hp.symm]
    exact mean_move (i1 q' (ne_of_mem_erase hq').symm) (i1 p hqp) fun x => c (x 0) * c (x 1)
  have b := mm_sum univ fun (q' : Q) (σ : Q ≃ Λ) => c (σ q) * c (σ q')
  have d : ∀ σ : Q ≃ Λ, ∑ q', c (σ q) * c (σ q') = 0 := fun σ => by rw [← mul_sum, Equiv.sum_comp σ c, h0, mul_zero]
  simp only [d] at b
  rw [mm_const, ← add_sum_erase _ _ (mem_univ q), sum_congr rfl a, sum_const, card_erase_of_mem (mem_univ q), card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨q⟩), Nat.cast_one] at b
  have e := mean_one (Λ := Λ) h1 q
  simp only [← pow_two] at b
  rw [e] at b; linarith

/-- second moment of a combination of few labels -/
theorem mean_few (hn : 2 ≤ Fintype.card Q) {H : Type*} [Fintype H] [DecidableEq H] {i : H → Q} (hi : Function.Injective i) {b : H → ℝ} (hb : ∀ h, |b h| ≤ 1) :
    Mod16.mean (fun σ : Q ≃ Λ => (∑ h, b h * c (σ (i h))) ^ 2) ≤ Fintype.card H / (Fintype.card Q - 1) := by
  have hn' : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hn
  set n : ℝ := (Fintype.card Q : ℝ)
  set B : ℝ := -(1 / n) / (n - 1) with hB
  have B0 : B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp; positivity) (by linarith)
  have e : ∀ h h', Mod16.mean (fun σ : Q ≃ Λ => c (σ (i h)) * c (σ (i h'))) = B + if h = h' then 1 / n - B else 0 := fun h h' => by
    split_ifs with hh
    · subst hh; simp only [← pow_two]; rw [mean_one h1]; ring
    · rw [add_zero, hB, eq_div_iff (by linarith), mul_comm]; exact mean_two h0 h1 fun e => hh (hi e)
  have s : ∀ σ : Q ≃ Λ, (∑ h, b h * c (σ (i h))) ^ 2 = ∑ h, ∑ h', (b h * b h') * (c (σ (i h)) * c (σ (i h'))) := fun σ => by
    rw [pow_two, sum_mul_sum]; exact sum_congr rfl fun h _ => sum_congr rfl fun h' _ => by ring
  simp only [s]; rw [mm_sum]
  have t : ∀ h, Mod16.mean (fun σ : Q ≃ Λ => ∑ h', (b h * b h') * (c (σ (i h)) * c (σ (i h')))) = B * (b h * ∑ h', b h') + (1 / n - B) * b h ^ 2 := fun h => by
    rw [mm_sum]; simp only [mm_mul, e, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [← sum_mul, ← mul_sum]; ring
  simp only [t]; rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
  have k1 : ∑ h, b h ^ 2 ≤ Fintype.card H := by
    refine (sum_le_sum fun h _ => (sq_le_one_iff_abs_le_one _).2 (hb h)).trans (by simp)
  have k2 : 1 / n - B = 1 / (n - 1) := by rw [hB]; have : n - 1 ≠ 0 := by linarith
                                          have : n ≠ 0 := by linarith
                                          field_simp; ring
  have k3 : B * ((∑ h, b h) * ∑ h, b h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg B0 (mul_self_nonneg _)
  have k4 : 0 ≤ 1 / (n - 1) := by apply div_nonneg <;> linarith
  rw [k2]
  calc _ ≤ 0 + 1 / (n - 1) * Fintype.card H := by gcongr
    _ = _ := by ring

lemma mean_diff {q p : Q} (hqp : q ≠ p) (hn : 2 ≤ Fintype.card Q) :
    Mod16.mean (fun σ : Q ≃ Λ => (c (σ q) - c (σ p)) ^ 2) = 2 / (Fintype.card Q - 1) := by
  have hn' : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hn
  have e : ∀ σ : Q ≃ Λ, (c (σ q) - c (σ p)) ^ 2 = c (σ q) ^ 2 + (c (σ p) ^ 2 + (-2) * (c (σ q) * c (σ p))) := fun σ => by ring
  simp only [e]; rw [mm_add, mm_add, mm_mul, mean_one h1, mean_one h1]
  have := mean_two (Λ := Λ) h0 h1 hqp
  have a1 : (Fintype.card Q - 1 : ℝ) ≠ 0 := by linarith
  have a2 : (Fintype.card Q : ℝ) ≠ 0 := by linarith
  rw [eq_div_iff a1]
  have h3 : ((Fintype.card Q : ℝ) - 1) * (1 / Fintype.card Q) + 1 / Fintype.card Q = 1 := by field_simp; ring
  linarith

/-- four different positions -/
lemma mean_four {e : Fin 4 → Q} (he : Function.Injective e) :
    ((Fintype.card Q).descFactorial 4 : ℝ) * Mod16.mean (fun σ : Q ≃ Λ => (c (σ (e 0)) - c (σ (e 1))) ^ 2 * (c (σ (e 2)) - c (σ (e 3))) ^ 2) ≤
      (2 * Fintype.card Q) ^ 2 := by
  have a : ∀ e' : Fin 4 ↪ Q, Mod16.mean (fun σ : Q ≃ Λ => (c (σ (e' 0)) - c (σ (e' 1))) ^ 2 * (c (σ (e' 2)) - c (σ (e' 3))) ^ 2) =
      Mod16.mean (fun σ : Q ≃ Λ => (c (σ (e 0)) - c (σ (e 1))) ^ 2 * (c (σ (e 2)) - c (σ (e 3))) ^ 2) := fun e' =>
    mean_move e'.injective he fun x => (c (x 0) - c (x 1)) ^ 2 * (c (x 2) - c (x 3)) ^ 2
  have b := mm_sum univ fun (e' : Fin 4 ↪ Q) (σ : Q ≃ Λ) => (c (σ (e' 0)) - c (σ (e' 1))) ^ 2 * (c (σ (e' 2)) - c (σ (e' 3))) ^ 2
  simp only [a] at b
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin] at b
  rw [← b, ← mm_const (α := Q ≃ Λ) ((2 * (Fintype.card Q : ℝ)) ^ 2)]
  refine mm_mono fun σ => ?_
  have s1 : ∑ t : Q × Q, (c (σ t.1) - c (σ t.2)) ^ 2 = 2 * Fintype.card Q := by
    rw [Fintype.sum_prod_type]
    have z0 : ∑ q, c (σ q) = 0 := by rw [Equiv.sum_comp σ c, h0]
    have z1 : ∑ q, c (σ q) ^ 2 = 1 := by rw [Equiv.sum_comp σ fun x => c x ^ 2, h1]
    have : ∀ q p, (c (σ q) - c (σ p)) ^ 2 = c (σ q) ^ 2 + (c (σ p) ^ 2 - 2 * c (σ q) * c (σ p)) := fun q p => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, z0, z1, mul_zero, sub_zero, sum_const, card_univ, nsmul_eq_mul]
    ring
  let φ : (Fin 4 ↪ Q) → (Q × Q) × (Q × Q) := fun e' => ((e' 0, e' 1), (e' 2, e' 3))
  have hφ : Function.Injective φ := fun u v h => by
    simp only [φ, Prod.mk.injEq] at h
    ext i; fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  have s2 := sum_image (s := univ) (g := φ) (f := fun t : (Q × Q) × (Q × Q) => (c (σ t.1.1) - c (σ t.1.2)) ^ 2 * (c (σ t.2.1) - c (σ t.2.2)) ^ 2) hφ.injOn
  refine (le_of_eq s2.symm).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity).trans (le_of_eq ?_))
  rw [Fintype.sum_prod_type, ← s1, pow_two, sum_mul_sum]
end
end Packets
