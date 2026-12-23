module

public import YS.Potential
public import YS.Cover
public import YS.Field
public import YS.Upper
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Sharpness for large `k` -/

namespace YusterSharp

open Finset
open scoped Classical

/-! ## Natural weights -/

/-- The separation theorem with natural weights. -/
lemma separation_nat {r : ℕ} (hr : 0 < r) {c c' : ℝ} (hc : 0 ≤ c) (hcc : c < c')
    (h : ¬ AdmGrid r c') :
    ∃ (w : Fin (2 * r) → ℕ) (γ : ℝ), 0 < γ ∧ ∀ p : Fin (r + 1) → ℝ,
      (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → ∑ t, (w t : ℝ) * up r p (t.1 + 1) + γ ≤
        ∑ t, (w t : ℝ) * (1 - c * ((t.1 + 1 : ℕ) / r)) := by
  obtain ⟨w, γ, hγ, hw, hsep⟩ := separation hr hcc h
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * r * (1 + 2 * c) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (E / γ)
  rw [div_lt_iff₀ hγ] at hN
  refine ⟨fun t => ⌈N * w t⌉₊, N * γ - E, by linarith, fun p h0 h1 => ?_⟩
  have h2 : ∀ t : Fin (2 * r), (⌈N * w t⌉₊ : ℝ) * (up r p (t.1 + 1) -
      (1 - c * ((t.1 + 1 : ℕ) / r))) ≤ N * (w t * (up r p (t.1 + 1) -
        (1 - c * ((t.1 + 1 : ℕ) / r)))) + 2 * c := by
    intro t
    have a0 : 0 ≤ N * w t := mul_nonneg (Nat.cast_nonneg _) (hw t)
    have a1 := Nat.le_ceil (N * w t)
    have a2 := (Nat.ceil_lt_add_one a0).le
    have a3 := up_le_one h0 h1 (t.1 + 1)
    have a4 : ((t.1 + 1 : ℕ) : ℝ) / r ≤ 2 := by
      rw [div_le_iff₀ hr0]; exact_mod_cast t.2
    have a5 : c * (((t.1 + 1 : ℕ) : ℝ) / r) ≤ 2 * c := by nlinarith
    set z := up r p (t.1 + 1) - (1 - c * (((t.1 + 1 : ℕ) : ℝ) / r))
    have a6 : z ≤ 2 * c := by simp only [z]; linarith
    have a7 : ((⌈N * w t⌉₊ : ℝ) - N * w t) * z ≤ 2 * c := by
      rcases le_total 0 z with hz | hz
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.2 a1) (neg_nonneg.2 hz)]
    nlinarith
  have h3 := sum_le_sum fun t (_ : t ∈ univ) => h2 t
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  simp only [mul_sub, sum_sub_distrib] at h3
  have h4 := mul_le_mul_of_nonneg_left (hsep p h0 h1) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  simp only [mul_sub, sum_sub_distrib] at h4 ⊢
  push_cast at h3 h4 hE ⊢
  have h5 : 2 * (r : ℝ) * (2 * c) ≤ E := by rw [hE]; nlinarith
  linarith

/-! ## A large filler weight -/

lemma penalty {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsCompact D) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf1 : ∀ x ∈ D, f x ≤ 1) {b B : ℝ} (hbB : b < B)
    (h : ∀ x ∈ D, f x = 1 → g x ≤ b) : ∃ W : ℕ, 0 < W ∧ ∀ x ∈ D, W * f x + g x ≤ W + B := by
  have hC : IsCompact (D ∩ {x | B ≤ g x}) := hD.inter_right (isClosed_le continuous_const hg)
  rcases (D ∩ {x | B ≤ g x}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have h1 : g x < B := by
      by_contra hcon
      exact (Set.eq_empty_iff_forall_notMem.1 he x) ⟨hx, not_lt.1 hcon⟩
    have := hf1 x hx
    push_cast; linarith
  obtain ⟨y, hy, hymax⟩ := hC.exists_isMaxOn hne hf.continuousOn
  obtain ⟨z, hz, hzmax⟩ := hC.exists_isMaxOn hne hg.continuousOn
  have hy1 : f y < 1 := by
    refine lt_of_le_of_ne (hf1 y hy.1) fun h1 => ?_
    have := h y hy.1 h1
    have h2 : B ≤ g y := hy.2
    linarith
  obtain ⟨W, hW⟩ := exists_nat_ge ((g z - B) / (1 - f y))
  rw [div_le_iff₀ (by linarith)] at hW
  refine ⟨W + 1, Nat.succ_pos W, fun x hx => ?_⟩
  push_cast
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  by_cases hB : B ≤ g x
  · have h1 : f x ≤ f y := hymax ⟨hx, hB⟩
    have h2 : g x ≤ g z := hzmax ⟨hx, hB⟩
    nlinarith
  · have := hf1 x hx
    nlinarith

lemma isCompact_prob (S : Type) [Fintype S] : IsCompact {p : S → ℝ | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1} := by
  refine (isCompact_univ_pi fun _ : S => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun p hp s _ => ⟨hp.1 s, hp.2 ▸ single_le_sum (fun t _ => hp.1 t) (mem_univ s)⟩
  have h1 : {p : S → ℝ | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1} =
      (⋂ s, {p : S → ℝ | 0 ≤ p s}) ∩ {p | ∑ s, p s = 1} := by
    ext p; simp
  rw [h1]
  exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq (by fun_prop) continuous_const)

section
variable {S : Type} [Fintype S]

lemma continuous_dens (R : S → S → Prop) : Continuous (dens R) := by
  unfold dens; fun_prop

lemma dens_le_one {R : S → S → Prop} {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1) :
    dens R p ≤ 1 := by
  calc _ ≤ ∑ s, ∑ t, p s * p t := sum_le_sum fun s _ => sum_le_sum fun t _ =>
        mul_le_of_le_one_left (mul_nonneg (h0 _) (h0 _)) (ind_le_one _)
    _ = 1 := by rw [← sum_mul_sum, h1, one_mul]

lemma of_dens_eq_one {R : S → S → Prop} {p : S → ℝ} (h0 : ∀ s, 0 ≤ p s) (h1 : ∑ s, p s = 1)
    (h : dens R p = 1) (s s' : S) (hs : 0 < p s) (hs' : 0 < p s') : R s s' := by
  by_contra hcon
  have h2 : dens R p < ∑ s, ∑ t, p s * p t := by
    have h3 : ∀ a b, ind (R a b) * (p a * p b) ≤ p a * p b := fun a b =>
      mul_le_of_le_one_left (mul_nonneg (h0 _) (h0 _)) (ind_le_one _)
    refine sum_lt_sum (fun a _ => sum_le_sum fun b _ => h3 a b) ⟨s, mem_univ _, ?_⟩
    refine sum_lt_sum (fun b _ => h3 s b) ⟨s', mem_univ _, ?_⟩
    rw [ind_not hcon, zero_mul]
    exact mul_pos hs hs'
  rw [h, ← sum_mul_sum, h1, one_mul] at h2
  exact lt_irrefl _ h2

/-- With a large filler weight, every law on a fixed pattern satisfies the density bound. -/
theorem exists_filler {r m M : ℕ} (hm : r * (M + 1) ^ 2 ≤ m) {R : Fin (2 * r + 1) → S → S → Prop}
    (hR : NoClosed m (r * (m + 1)) R) {w : Fin (2 * r) → ℕ} {γ B : ℝ} (hγ : 0 < γ) (hM : 0 < M)
    (hMγ : r * ∑ t, (w t : ℝ) ≤ M * γ)
    (hsep : ∀ q : Fin (r + 1) → ℝ, (∀ s, 0 ≤ q s) → ∑ s, q s = 1 →
      ∑ t, (w t : ℝ) * up r q (t.1 + 1) ≤ B) :
    ∃ W : ℕ, 0 < W ∧ ∀ p : S → ℝ, (∀ s, 0 ≤ p s) → ∑ s, p s = 1 →
      ∑ t, ((Fin.cons W w : Fin (2 * r + 1) → ℕ) t : ℝ) * dens (R t) p ≤ W + (B + 2 * γ) := by
  obtain ⟨W, hW, h⟩ := penalty (isCompact_prob S) (f := dens (R 0))
    (g := fun p => ∑ t : Fin (2 * r), (w t : ℝ) * dens (R t.succ) p) (continuous_dens _)
    (continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_dens _))
    (fun p hp => dens_le_one hp.1 hp.2) (b := B + γ) (B := B + 2 * γ) (by linarith)
    fun p hp h1 => pattern_le hm hR hp.1 hp.2 (of_dens_eq_one hp.1 hp.2 h1)
      (fun t => Nat.cast_nonneg _) hM hMγ hsep
  refine ⟨W, hW, fun p h0 h1 => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact h p ⟨h0, h1⟩

end

end YusterSharp
