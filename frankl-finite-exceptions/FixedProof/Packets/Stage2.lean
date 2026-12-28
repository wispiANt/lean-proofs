module

public import FixedProof.Packets.Swap

@[expose] public section

/-!
# Second stage: projections on a free slice

Positions `H ⊕ M`. The positions in `S₀ ⊆ H` are always selected, and a set of `m` positions of `M`.
-/

open Finset
open scoped RealInnerProductSpace

namespace Packets

section
variable {H M : Type*} [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M] (S₀ : Finset H) {m : ℕ}

/-- fixed selected positions together with a set of free positions -/
def ext (Y : Sl M m) : Sl (H ⊕ M) (S₀.card + m) := ⟨S₀.disjSum Y.1, by rw [card_disjSum, Y.2]⟩

lemma mem_ext_inr (Y : Sl M m) (q : M) : Sum.inr q ∈ (ext S₀ Y).1 ↔ q ∈ Y.1 := by simp [ext]

/-- restriction to the free slice -/
def rst : Fs (H ⊕ M) (S₀.card + m) →ₗ[ℝ] Fs M m where
  toFun f := WithLp.toLp 2 fun Y => f (ext S₀ Y)
  map_add' f g := by ext X; simp
  map_smul' c f := by ext X; simp

@[simp] lemma rst_apply (f : Fs (H ⊕ M) (S₀.card + m)) (Y : Sl M m) : rst S₀ f Y = f (ext S₀ Y) := rfl

/-- its projection to level `a` -/
noncomputable def L2 (a : ℕ) : Fs (H ⊕ M) (S₀.card + m) →ₗ[ℝ] Fs M m := (Lv M m a).starProjection.toLinearMap ∘ₗ rst S₀

lemma L2_le (a : ℕ) (f : Fs (H ⊕ M) (S₀.card + m)) : ‖L2 S₀ a f‖ ^ 2 ≤ ∑ Y, f (ext S₀ Y) ^ 2 := by
  have h : ‖L2 S₀ a f‖ ≤ ‖rst S₀ f‖ := Submodule.norm_starProjection_apply_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_of_eq ?_)
  rw [norm_eq]; rfl

/-- pairs of free positions kill the projection -/
lemma L2_zero {a j : ℕ} {x y : Fin j → H ⊕ M} (h : Function.Injective (Sum.elim x y)) (π : Equiv.Perm (H ⊕ M))
    (hf : ∀ J : Finset M, J.card ≤ a → ∃ l, ∃ p q : M, π (Sum.inr p) = x l ∧ π (Sum.inr q) = y l ∧ p ∉ J ∧ q ∉ J) :
    L2 S₀ a (Rt π (gf x y : Fs (H ⊕ M) (S₀.card + m))) = 0 := by
  have o : ∀ u ∈ Lv M m a, ⟪rst S₀ (Rt π (gf x y : Fs (H ⊕ M) (S₀.card + m))), u⟫ = 0 := by
    refine orth_Lv fun J hJ => ?_
    obtain ⟨l, p, q, e1, e2, h1, h2⟩ := hf J hJ
    set G := rst S₀ (Rt π (gf x y : Fs (H ⊕ M) (S₀.card + m))) with hG
    have k : ∀ Y : Sl M m, G (mv (Equiv.swap p q) Y) = -G Y := fun Y => by
      have e3 : mv π (ext S₀ (mv (Equiv.swap p q) Y)) = mv (Equiv.swap (x l) (y l)) (mv π (ext S₀ Y)) := by
        rw [← e1, ← e2, ← mv_mul]
        have : Equiv.swap (π (Sum.inr p)) (π (Sum.inr q)) * π = π * Equiv.swap (Sum.inr p) (Sum.inr q) := by
          rw [Equiv.mul_swap_eq_swap_mul]
        rw [this, mv_mul]; congr 1
        apply Subtype.ext; ext z
        have m1 := mem_mv (Equiv.swap (Sum.inr p) (Sum.inr q)) (ext S₀ Y) (Equiv.swap (Sum.inr p) (Sum.inr q) z)
        rw [Equiv.swap_apply_self] at m1
        rw [m1]
        rcases z with z | z
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; simp [ext]
        · rw [Function.Injective.swap_apply Sum.inr_injective, mem_ext_inr, mem_ext_inr]
          have m2 := mem_mv (Equiv.swap p q) Y (Equiv.swap p q z)
          rwa [Equiv.swap_apply_self] at m2
      simp only [hG, rst_apply, Rt_apply]; rw [e3, gf_swap h]
    rw [inner_eq]
    have e : ∑ Y : Sl M m, G Y * one J Y = ∑ Y : Sl M m, G (mv (Equiv.swap p q) Y) * one J (mv (Equiv.swap p q) Y) :=
      (Equiv.sum_comp (mvE (Equiv.swap p q)) fun Y => G Y * one J Y).symm
    have e2 : ∀ Y : Sl M m, one J (mv (Equiv.swap p q) Y) = (one J Y : ℝ) := fun Y => by
      rw [one_apply, one_apply]
      have : J ⊆ (mv (Equiv.swap p q) Y).1 ↔ J ⊆ Y.1 := by
        refine forall₂_congr fun z hz => ?_
        have := mem_mv (Equiv.swap p q) Y z
        rwa [Equiv.swap_apply_of_ne_of_ne (fun e : z = p => h1 (e ▸ hz)) (fun e : z = q => h2 (e ▸ hz))] at this
      simp only [this]
    simp only [e2, k, neg_mul, sum_neg_distrib] at e
    linarith
  exact (Submodule.starProjection_apply_eq_zero_iff _).2 ((Submodule.mem_orthogonal' _ _).2 o)

/-- the labels of the first pairs -/
def fst2 {j : ℕ} (a : ℕ) (x y : Fin j → H ⊕ M) : Finset (H ⊕ M) :=
  (univ.filter fun l : Fin j => l.val ≤ a).image x ∪ (univ.filter fun l : Fin j => l.val ≤ a).image y

lemma fst2_card {j a : ℕ} (ha : a ≤ 1) (x y : Fin j → H ⊕ M) : (fst2 a x y).card ≤ 4 := by
  have c1 : (univ.filter fun l : Fin j => l.val ≤ a).card ≤ 2 := by
    have : (univ.filter fun l : Fin j => l.val ≤ a).card ≤ (range 2).card :=
      card_le_card_of_injOn (fun l => l.val) (fun l hl => by simp at hl ⊢; omega) fun l _ l' _ e => Fin.ext e
    simpa using this
  have h1 := card_image_le (s := univ.filter fun l : Fin j => l.val ≤ a) (f := x)
  have h2 := card_image_le (s := univ.filter fun l : Fin j => l.val ≤ a) (f := y)
  exact (card_union_le _ _).trans (by omega)

/-- the projection vanishes if the first pairs are free -/
lemma L2_free {a j : ℕ} (ha : a ≤ 1) (hj : a < j) {x y : Fin j → H ⊕ M} (hi : Function.Injective (Sum.elim x y)) (π : Equiv.Perm (H ⊕ M))
    (hπ : ∀ z ∈ fst2 a x y, ¬ (π⁻¹ z).isLeft = true) : L2 S₀ a (Rt π (gf x y : Fs (H ⊕ M) (S₀.card + m))) = 0 := by
  have fr : ∀ l : Fin j, l.val ≤ a → ∃ p q : M, π (Sum.inr p) = x l ∧ π (Sum.inr q) = y l := fun l hl => by
    have c1 := hπ (x l) (mem_union_left _ (mem_image_of_mem _ (by simpa using hl)))
    have c2 := hπ (y l) (mem_union_right _ (mem_image_of_mem _ (by simpa using hl)))
    simp only [Bool.not_eq_true, Sum.isLeft_eq_false, Sum.isRight_iff] at c1 c2
    obtain ⟨p, e1⟩ := c1; obtain ⟨q, e2⟩ := c2
    exact ⟨p, q, by rw [← e1]; exact π.apply_symm_apply _, by rw [← e2]; exact π.apply_symm_apply _⟩
  refine L2_zero S₀ hi π fun J hJ => ?_
  obtain ⟨p0, q0, e0, f0⟩ := fr ⟨0, by omega⟩ (Nat.zero_le _)
  by_cases c0 : p0 ∉ J ∧ q0 ∉ J
  · exact ⟨_, p0, q0, e0, f0, c0.1, c0.2⟩
  have hJ0 : J.Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty] at hc; simp [hc] at c0
  have hJ1 := hJ0.card_pos
  obtain ⟨p1, q1, e1, f1⟩ := fr ⟨1, by omega⟩ (by change 1 ≤ a; omega)
  obtain ⟨w, rfl⟩ := card_eq_one.1 (by omega : J.card = 1)
  have n1 : p1 ≠ p0 := fun e => by
    rw [e, e0] at e1; have := hi (a₁ := Sum.inl _) (a₂ := Sum.inl _) e1; simp at this
  have n2 : p1 ≠ q0 := fun e => by
    rw [e, f0] at e1; have := hi (a₁ := Sum.inr _) (a₂ := Sum.inl _) e1; simp at this
  have n3 : q1 ≠ p0 := fun e => by
    rw [e, e0] at f1; have := hi (a₁ := Sum.inl _) (a₂ := Sum.inr _) f1; simp at this
  have n4 : q1 ≠ q0 := fun e => by
    rw [e, f0] at f1; have := hi (a₁ := Sum.inr _) (a₂ := Sum.inr _) f1; simp at this
  refine ⟨_, p1, q1, e1, f1, ?_, ?_⟩ <;> rw [mem_singleton] <;> intro e <;> apply c0 <;> simp only [mem_singleton] <;> rw [← e]
  · exact ⟨n1.symm, n2.symm⟩
  · exact ⟨n3.symm, n4.symm⟩

/-- a label is rarely in `H` -/
lemma left_rare (hn : 2 * (S₀.card + m) ≤ Fintype.card (H ⊕ M)) {j : ℕ} (x y : Fin j → H ⊕ M) (z : H ⊕ M) (Y : Sl M m) :
    (S₀.card + m) * (univ.filter fun π : Equiv.Perm (H ⊕ M) => gf x y (mv π (ext S₀ Y)) ≠ 0 ∧ (π⁻¹ z).isLeft = true).card ≤
      Fintype.card H * (univ.filter fun π : Equiv.Perm (H ⊕ M) => gf x y (mv π (ext S₀ Y)) ≠ 0).card := by
  refine swap_count (ext S₀ Y) z (S := fun π => gf x y (mv π (ext S₀ Y)) ≠ 0) (B := fun π => (π⁻¹ z).isLeft = true)
    (fun π p q hpq hS => ?_) (fun _ => univ.map Function.Embedding.inl)
    (fun π => univ.filter fun q => (π⁻¹ z ∈ (ext S₀ Y).1 ↔ q ∈ (ext S₀ Y).1))
    (fun _ => by rw [card_map, card_univ]) (fun π hB q hq => ⟨(mem_filter.1 hq).2, ?_⟩) (fun π _ => ?_)
  · beta_reduce; rw [mv_mul, mv_swap _ hpq]; exact hS
  · obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 hB; rw [hp]; exact mem_map_of_mem _ (mem_univ p)
  · by_cases c : π⁻¹ z ∈ (ext S₀ Y).1
    · have : (univ.filter fun q => (π⁻¹ z ∈ (ext S₀ Y).1 ↔ q ∈ (ext S₀ Y).1)) = (ext S₀ Y).1 := by ext q; simp only [c, true_iff, mem_filter, mem_univ, true_and]
      rw [this, (ext S₀ Y).2]
    · have : (univ.filter fun q => (π⁻¹ z ∈ (ext S₀ Y).1 ↔ q ∈ (ext S₀ Y).1)) = (ext S₀ Y).1ᶜ := by
        ext q; simp only [c, false_iff, mem_filter, mem_univ, true_and, mem_compl]
      rw [this, card_compl, (ext S₀ Y).2]; omega

/-- constant of the second stage -/
noncomputable def e2 (H M : Type*) [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M] (S₀ : Finset H) (m : ℕ) : ℝ :=
  1 * Fintype.card (Sl M m) * (4 * (Fintype.card H / ((S₀.card + m : ℕ) : ℝ))) *
    ((Fintype.card (Equiv.Perm (H ⊕ M)) : ℝ) / Fintype.card (Sl (H ⊕ M) (S₀.card + m)))

/-- **Second stage** -/
theorem stage2 {a : ℕ} (ha : a ≤ 1) (had : a ≤ S₀.card + m) (hn : 2 * (S₀.card + m) ≤ Fintype.card (H ⊕ M))
    {h k : Fs (H ⊕ M) (S₀.card + m)} (hh : h ∈ Lv _ _ a) (hk : ∀ u ∈ Lv (H ⊕ M) (S₀.card + m) a, ⟪k, u⟫ = 0) :
    ∑ π : Equiv.Perm (H ⊕ M), ‖L2 S₀ a (Rt π (h + k))‖ ^ 2 ≤
      ∑ π : Equiv.Perm (H ⊕ M), ‖L2 S₀ a (Rt π h)‖ ^ 2 + e2 H M S₀ m * ‖k‖ ^ 2 := by
  have q := form_le (Λ := H ⊕ M) (d := S₀.card + m) (L2 S₀ a) had hn (h := h) (k := k) (ε := e2 H M S₀ m)
  refine q ?_ hh hk
  intro j hj hjd x y hi
  have hd : 0 < S₀.card + m := by omega
  have hd' : (0 : ℝ) < ((S₀.card + m : ℕ) : ℝ) := by exact_mod_cast hd
  have k1 : ∀ π : Equiv.Perm (H ⊕ M), (∀ z ∈ fst2 a x y, ¬ (π⁻¹ z).isLeft = true) → ‖L2 S₀ a (Rt π (gf x y : Fs (H ⊕ M) (S₀.card + m)))‖ ^ 2 ≤ 0 :=
    fun π hπ => by rw [L2_free S₀ ha hj hi π hπ]; simp
  have k2 : ∀ π : Equiv.Perm (H ⊕ M), ‖L2 S₀ a (Rt π (gf x y : Fs (H ⊕ M) (S₀.card + m)))‖ ^ 2 ≤ 1 * ∑ Y : Sl M m, gf x y (mv π (ext S₀ Y)) ^ 2 :=
    fun π => by rw [one_mul]; exact L2_le S₀ a _
  have k3 : ∀ z ∈ fst2 a x y, ∀ Y : Sl M m, ((univ.filter fun π : Equiv.Perm (H ⊕ M) => gf x y (mv π (ext S₀ Y)) ≠ 0 ∧ (π⁻¹ z).isLeft = true).card : ℝ) ≤
      Fintype.card H / ((S₀.card + m : ℕ) : ℝ) * (univ.filter fun π : Equiv.Perm (H ⊕ M) => gf x y (mv π (ext S₀ Y)) ≠ 0).card := fun z _ Y => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd', mul_comm]
    exact_mod_cast left_rare S₀ hn x y z Y
  have k4 := events (ext S₀) x y (L2 S₀ a) (fst2 a x y) (fun z π => (π⁻¹ z).isLeft = true) zero_le_one k1 k2 k3
  refine k4.trans ?_
  have : ((fst2 a x y).card : ℝ) ≤ 4 := by exact_mod_cast fst2_card ha x y
  unfold e2; gcongr
end
end Packets
