module

public import FixedProof.Packets.Swap
public import FixedProof.Packets.Proj

@[expose] public section

/-!
# Words as sets of positions

`sel ω = {(k, ω k)}`. Products of differences over pairs of labels have small means on words, and they have no part of
degree at most one if the labels lie in different packets.
-/

open Finset LastTools
open scoped RealInnerProductSpace

namespace Packets

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r]

/-- the set of the selected positions -/
def sel (ω : κ → Fin r) : Sl (κ × Fin r) (Fintype.card κ) :=
  ⟨univ.map ⟨fun k => (k, ω k), fun _ _ h => (Prod.mk.inj h).1⟩, by rw [card_map, card_univ]⟩

lemma mem_sel (ω : κ → Fin r) (q : κ × Fin r) : q ∈ (sel ω).1 ↔ ω q.1 = q.2 := by
  simp only [sel, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · intro h; exact ⟨q.1, Prod.ext rfl h⟩

lemma mem_mv_sel (π : Equiv.Perm (κ × Fin r)) (ω : κ → Fin r) (z : κ × Fin r) : z ∈ (mv π (sel ω)).1 ↔ ω (π⁻¹ z).1 = (π⁻¹ z).2 := by
  have := mem_mv π (sel ω) (π⁻¹ z)
  have e : π (π⁻¹ z) = z := π.apply_symm_apply z
  rw [e] at this; rw [this, mem_sel]

/-- probability that prescribed positions are selected -/
lemma um_sub_sel (T : Finset (κ × Fin r)) : um (fun ω : κ → Fin r => if ∀ q ∈ T, ω q.1 = q.2 then (1 : ℝ) else 0) ≤ (1 / (r : ℝ)) ^ T.card := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  set f : κ → Fin r → ℝ := fun p c => if ∀ q ∈ T, q.1 = p → c = q.2 then 1 else 0 with hf
  have e : ∀ ω : κ → Fin r, (if ∀ q ∈ T, ω q.1 = q.2 then (1 : ℝ) else 0) = ∏ p, f p (ω p) := fun ω => by
    simp only [hf, prod_boole]
    have : (∀ q ∈ T, ω q.1 = q.2) ↔ ∀ p ∈ (univ : Finset κ), ∀ q ∈ T, q.1 = p → ω p = q.2 :=
      ⟨fun h p _ q hq e => by rw [← e]; exact h q hq, fun h q hq => h _ (mem_univ _) q hq rfl⟩
    by_cases h : ∀ q ∈ T, ω q.1 = q.2
    · rw [ite_eq_left h, ite_eq_left (this.1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (this.2 h')]
  simp only [e]
  refine (show um _ = _ from imean_prod (fun (_ : κ) (_ : Fin r) => 1 / (r : ℝ)) f).trans_le ?_
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _)), ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun p _ => sum_nonneg fun c _ => mul_nonneg (by positivity) (by simp only [hf]; split_ifs <;> norm_num)) fun p _ => ?_
  unfold cmean; rw [← mul_sum]
  rcases (T.filter fun q => q.1 = p).eq_empty_or_nonempty with h | ⟨q, hq⟩
  · rw [h, card_empty, pow_zero]
    have : ∀ c, f p c ≤ 1 := fun c => by simp only [hf]; split_ifs <;> norm_num
    calc _ ≤ 1 / (r : ℝ) * ∑ _c : Fin r, 1 := by gcongr; exact this _
      _ = 1 := by simp [hr.ne']
  · rw [mem_filter] at hq
    by_cases h1 : ∃ c, f p c ≠ 0
    · obtain ⟨c, hc⟩ := h1
      have hc' : ∀ q ∈ T, q.1 = p → c = q.2 := by by_contra hh; exact hc (ite_eq_right hh)
      have c1 : (T.filter fun q => q.1 = p) = {q} := by
        ext q'; rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨a1, a2⟩; exact Prod.ext (a2.trans hq.2.symm) ((hc' q' a1 a2).symm.trans (hc' q hq.1 hq.2))
        · rintro rfl; exact hq
      rw [c1, card_singleton, pow_one]
      refine mul_le_of_le_one_right (by positivity) ?_
      have : ∀ c', f p c' ≤ if c' = q.2 then 1 else 0 := fun c' => by
        simp only [hf]; split_ifs with a1 a2 <;> first | exact absurd (a1 q hq.1 hq.2) a2 | norm_num
      exact (sum_le_sum fun c' _ => this c').trans (by simp)
    · push Not at h1; simp only [h1, sum_const_zero, mul_zero]; positivity

variable {j : ℕ} {x y : Fin j → κ × Fin r}

/-- the test function on words -/
noncomputable def gw (x y : Fin j → κ × Fin r) (π : Equiv.Perm (κ × Fin r)) (ω : κ → Fin r) : ℝ := gf x y (mv π (sel ω))

lemma gw_eq (π : Equiv.Perm (κ × Fin r)) (ω : κ → Fin r) :
    gw x y π ω = ∏ l, ((if ω (π⁻¹ (x l)).1 = (π⁻¹ (x l)).2 then (1 : ℝ) else 0) - if ω (π⁻¹ (y l)).1 = (π⁻¹ (y l)).2 then 1 else 0) := by
  unfold gw; rw [gf_apply]; simp only [mem_mv_sel]

lemma gw_abs (π : Equiv.Perm (κ × Fin r)) (ω : κ → Fin r) : |gw x y π ω| = gw x y π ω ^ 2 := by
  have := gf_sq x y (mv π (sel ω))
  unfold gw; rw [this]; split_ifs with h
  · have h2 : gf x y (mv π (sel ω)) ^ 2 = 1 := by rw [this, ite_eq_left h]
    rw [← sq_abs] at h2; have := abs_nonneg (gf x y (mv π (sel ω)))
    exact le_antisymm (by nlinarith) (by nlinarith)
  · rw [not_not] at h; rw [h, abs_zero]

/-- the test functions are rarely nonzero -/
lemma gw_small (h : Function.Injective (Sum.elim x y)) (π : Equiv.Perm (κ × Fin r)) : um (fun ω => |gw x y π ω|) ≤ (2 / (r : ℝ)) ^ j := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have p : ∀ ω, |gw x y π ω| ≤ ∑ t ∈ (univ : Finset (Fin j)).powerset,
      if ∀ q ∈ univ.image (fun l => π⁻¹ (if l ∈ t then x l else y l)), ω q.1 = q.2 then (1 : ℝ) else 0 := fun ω => by
    rw [gw_eq, abs_prod]
    have a : ∀ l ∈ (univ : Finset (Fin j)), |(if ω (π⁻¹ (x l)).1 = (π⁻¹ (x l)).2 then (1 : ℝ) else 0) - if ω (π⁻¹ (y l)).1 = (π⁻¹ (y l)).2 then 1 else 0| ≤
        (if ω (π⁻¹ (x l)).1 = (π⁻¹ (x l)).2 then (1 : ℝ) else 0) + if ω (π⁻¹ (y l)).1 = (π⁻¹ (y l)).2 then 1 else 0 := fun l _ => by
      split_ifs <;> norm_num
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) a).trans (le_of_eq ?_)
    rw [prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_boole, prod_boole]
    have hh : ((∀ i ∈ t, ω (π⁻¹ (x i)).1 = (π⁻¹ (x i)).2) ∧ ∀ i ∈ univ \ t, ω (π⁻¹ (y i)).1 = (π⁻¹ (y i)).2) ↔
        ∀ q ∈ univ.image (fun l => π⁻¹ (if l ∈ t then x l else y l)), ω q.1 = q.2 := by
      simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩ l
        by_cases c : l ∈ t
        · simp only [c, ite_true]; exact h1 l c
        · simp only [c, ite_false]; exact h2 l c
      · intro h1
        exact ⟨fun l c => by have := h1 l; simpa only [c, ite_true] using this, fun l c => by have := h1 l; simpa only [c, ite_false] using this⟩
    by_cases a1 : ∀ i ∈ t, ω (π⁻¹ (x i)).1 = (π⁻¹ (x i)).2
    · by_cases a2 : ∀ i ∈ univ \ t, ω (π⁻¹ (y i)).1 = (π⁻¹ (y i)).2
      · rw [ite_eq_left a1, ite_eq_left a2, ite_eq_left (hh.1 ⟨a1, a2⟩), one_mul]
      · rw [ite_eq_right a2, ite_eq_right fun h => a2 (hh.2 h).2, mul_zero]
    · rw [ite_eq_right a1, ite_eq_right fun h => a1 (hh.2 h).1, zero_mul]
  refine (World.um_mono p).trans ?_
  rw [um_sum]
  have q : ∀ t ∈ (univ : Finset (Fin j)).powerset, um (fun ω : κ → Fin r =>
      if ∀ q ∈ univ.image (fun l => π⁻¹ (if l ∈ t then x l else y l)), ω q.1 = q.2 then (1 : ℝ) else 0) ≤ (1 / (r : ℝ)) ^ j := fun t _ => by
    refine (um_sub_sel _).trans (le_of_eq ?_)
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro l l' e
    have e := π⁻¹.injective e
    split_ifs at e
    · exact Sum.inl_injective (h (a₁ := Sum.inl l) (a₂ := Sum.inl l') e)
    · exact (Sum.inl_ne_inr (h (a₁ := Sum.inl l) (a₂ := Sum.inr l') e)).elim
    · exact (Sum.inr_ne_inl (h (a₁ := Sum.inr l) (a₂ := Sum.inl l') e)).elim
    · exact Sum.inr_injective (h (a₁ := Sum.inr l) (a₂ := Sum.inr l') e)
  refine (sum_le_sum q).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, div_pow, one_pow]; push_cast; ring

/-- an involution of the words changes means by the sign -/
lemma um_anti {H : (κ → Fin r) → ℝ} {σ : (κ → Fin r) → κ → Fin r} (hσ : Function.Involutive σ) (h : ∀ ω, H (σ ω) = -H ω) : um H = 0 := by
  have e : ∑ ω, H ω = ∑ ω, H (σ ω) := (Equiv.sum_comp hσ.toPerm H).symm
  simp only [h, sum_neg_distrib] at e
  rw [um_eq, show ∑ ω, H ω = 0 by linarith, mul_zero]

/-- exchange of two positions in different packets -/
def exch (a b : κ × Fin r) (ω : κ → Fin r) (k : κ) : Fin r :=
  if k = a.1 then Equiv.swap a.2 b.2 (ω b.1) else if k = b.1 then Equiv.swap a.2 b.2 (ω a.1) else ω k

lemma exch_invol {a b : κ × Fin r} (h : a.1 ≠ b.1) : Function.Involutive (exch a b) := by
  intro ω; funext k; unfold exch
  by_cases h1 : k = a.1
  · subst h1; simp [h.symm]
  · by_cases h2 : k = b.1
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma exch_gw (h : Function.Injective (Sum.elim x y)) (π : Equiv.Perm (κ × Fin r)) (l : Fin j)
    (h1 : (π⁻¹ (x l)).1 ≠ (π⁻¹ (y l)).1)
    (h2 : ∀ i, i ≠ l → (π⁻¹ (x i)).1 ≠ (π⁻¹ (x l)).1 ∧ (π⁻¹ (x i)).1 ≠ (π⁻¹ (y l)).1 ∧ (π⁻¹ (y i)).1 ≠ (π⁻¹ (x l)).1 ∧ (π⁻¹ (y i)).1 ≠ (π⁻¹ (y l)).1)
    (ω : κ → Fin r) : gw x y π (exch (π⁻¹ (x l)) (π⁻¹ (y l)) ω) = -gw x y π ω := by
  rw [gw_eq, gw_eq, ← mul_prod_erase univ _ (mem_univ l), ← mul_prod_erase univ _ (mem_univ l), ← neg_mul]
  set a := π⁻¹ (x l); set b := π⁻¹ (y l)
  congr 1
  · have e1 : exch a b ω a.1 = a.2 ↔ ω b.1 = b.2 := by
      unfold exch; rw [ite_eq_left rfl, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have e2 : exch a b ω b.1 = b.2 ↔ ω a.1 = a.2 := by
      unfold exch; rw [ite_eq_right h1.symm, ite_eq_left rfl, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [e1, e2]; ring
  · refine prod_congr rfl fun i hi => ?_
    obtain ⟨c1, c2, c3, c4⟩ := h2 i (ne_of_mem_erase hi)
    unfold exch; simp only [c1, c2, c3, c4, ite_false]

/-- **No part of low degree** if the labels lie in different packets -/
lemma gw_free (h : Function.Injective (Sum.elim x y)) (hj : 2 ≤ j) (π : Equiv.Perm (κ × Fin r))
    (hs : ∀ s t : Fin j ⊕ Fin j, s ≠ t → (π⁻¹ (Sum.elim x y s)).1 ≠ (π⁻¹ (Sum.elim x y t)).1) : degOne (gw x y π) = 0 := by
  have a1 : ∀ l, (π⁻¹ (x l)).1 ≠ (π⁻¹ (y l)).1 := fun l => hs (Sum.inl l) (Sum.inr l) (by simp)
  have a2 : ∀ l i, i ≠ l → (π⁻¹ (x i)).1 ≠ (π⁻¹ (x l)).1 ∧ (π⁻¹ (x i)).1 ≠ (π⁻¹ (y l)).1 ∧ (π⁻¹ (y i)).1 ≠ (π⁻¹ (x l)).1 ∧ (π⁻¹ (y i)).1 ≠ (π⁻¹ (y l)).1 :=
    fun l i hi => ⟨hs (Sum.inl i) (Sum.inl l) (by simpa using hi), hs (Sum.inl i) (Sum.inr l) (by simp), hs (Sum.inr i) (Sum.inl l) (by simp),
      hs (Sum.inr i) (Sum.inr l) (by simpa using hi)⟩
  have b0 : um (gw x y π) = 0 := um_anti (exch_invol (a1 ⟨0, by omega⟩)) (exch_gw h π _ (a1 _) (a2 _))
  have b1 : ∀ p c, cnd (gw x y π) p c = 0 := by
    intro p c
    obtain ⟨l, h1, h2⟩ : ∃ l : Fin j, p ≠ (π⁻¹ (x l)).1 ∧ p ≠ (π⁻¹ (y l)).1 := by
      by_contra hc
      push Not at hc
      have n01 : (⟨1, by omega⟩ : Fin j) ≠ ⟨0, by omega⟩ := by simp
      obtain ⟨d1, d2, d3, d4⟩ := a2 ⟨0, by omega⟩ ⟨1, by omega⟩ n01
      have k0 := hc ⟨0, by omega⟩; have k1 := hc ⟨1, by omega⟩
      by_cases u0 : p = (π⁻¹ (x ⟨0, by omega⟩)).1 <;> by_cases u1 : p = (π⁻¹ (x ⟨1, by omega⟩)).1
      · exact d1 (u1.symm.trans u0)
      · exact d3 ((k1 u1).symm.trans u0)
      · exact d2 (u1.symm.trans (k0 u0))
      · exact d4 ((k1 u1).symm.trans (k0 u0))
    unfold cnd
    rw [um_anti (exch_invol (a1 l)) fun ω => ?_, mul_zero]
    have : exch (π⁻¹ (x l)) (π⁻¹ (y l)) ω p = ω p := by unfold exch; rw [ite_eq_right h1, ite_eq_right h2]
    rw [this, exch_gw h π l (a1 l) (a2 l)]; split_ifs <;> simp
  unfold degOne; simp [b0, b1]

lemma um_mono_abs (g : (κ → Fin r) → ℝ) (p : κ) (c : Fin r) : |cnd g p c| ≤ r * um fun ω => |g ω| := by
  unfold cnd; rw [abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ((World.um_abs _).trans (World.um_mono fun ω => ?_)) (Nat.cast_nonneg r)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- packets without labels do not contribute -/
lemma c1_irr (π : Equiv.Perm (κ × Fin r)) {p : κ} (hp : ∀ l, (π⁻¹ (x l)).1 ≠ p ∧ (π⁻¹ (y l)).1 ≠ p) (c : Fin r) : c1 (gw x y π) p c = 0 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have e : ∀ c', cnd (gw x y π) p c' = cnd (gw x y π) p c := fun c' => by
    unfold cnd; congr 1; rw [um_eq, um_eq]; congr 1
    let σ : (κ → Fin r) → κ → Fin r := fun ω => Function.update ω p (Equiv.swap c c' (ω p))
    have hσ : Function.Involutive σ := fun ω => by simp only [σ]; simp
    refine (Equiv.sum_comp hσ.toPerm _).symm.trans (sum_congr rfl fun ω _ => ?_)
    change (if σ ω p = c' then gw x y π (σ ω) else 0) = _
    have e1 : σ ω p = c' ↔ ω p = c := by simp only [σ, Function.update_self]; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    have e2 : gw x y π (σ ω) = gw x y π ω := by
      rw [gw_eq, gw_eq]; refine prod_congr rfl fun l _ => ?_
      simp only [σ, Function.update_of_ne (hp l).1, Function.update_of_ne (hp l).2]
    simp only [e1, e2]
  have := sum_cnd (gw x y π) p
  rw [sum_congr rfl fun c' _ => e c', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  unfold c1; rw [mul_left_cancel₀ hr this, sub_self]

/-- **Part of low degree, general bound** -/
lemma gw_low (h : Function.Injective (Sum.elim x y)) (π : Equiv.Perm (κ × Fin r)) :
    degOne (gw x y π) ≤ (2 / (r : ℝ)) ^ j * (1 + 2 * j * (r + 1) ^ 2) * um fun ω => gw x y π ω ^ 2 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hU := gw_small h π
  simp only [← gw_abs]
  set U := um fun ω => |gw x y π ω| with hUd
  have U0 : 0 ≤ U := um_nonneg fun _ => abs_nonneg _
  have m0 : |um (gw x y π)| ≤ U := World.um_abs _
  have m1 : ∀ p c, c1 (gw x y π) p c ^ 2 ≤ ((r + 1) * U) ^ 2 := fun p c => by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    unfold c1; refine (abs_sub _ _).trans ?_
    linarith [um_mono_abs (gw x y π) p c]
  set P : Finset κ := univ.image fun s : Fin j ⊕ Fin j => (π⁻¹ (Sum.elim x y s)).1 with hP
  have cP : P.card ≤ 2 * j := card_image_le.trans (by simp; omega)
  have s0 : ∑ p, (∑ c, c1 (gw x y π) p c ^ 2) / r ≤ 2 * j * ((r + 1) * U) ^ 2 := by
    rw [← sum_subset (subset_univ P) fun p _ hp => ?_]
    · refine (sum_le_card_nsmul P _ (((r + 1) * U) ^ 2) fun p _ => ?_).trans ?_
      · rw [div_le_iff₀ hr]; refine (sum_le_sum fun c _ => m1 p c).trans (le_of_eq ?_); simp; ring
      · rw [nsmul_eq_mul]; have : (P.card : ℝ) ≤ 2 * j := by exact_mod_cast cP
        gcongr
    · have : ∀ c, c1 (gw x y π) p c = 0 := c1_irr π fun l =>
        ⟨fun e => hp (mem_image.2 ⟨Sum.inl l, mem_univ _, e⟩), fun e => hp (mem_image.2 ⟨Sum.inr l, mem_univ _, e⟩)⟩
      simp [this]
  have m2 : um (gw x y π) ^ 2 ≤ U ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) m0 2
  calc degOne (gw x y π) = um (gw x y π) ^ 2 + ∑ p, (∑ c, c1 (gw x y π) p c ^ 2) / r := rfl
    _ ≤ U ^ 2 + 2 * j * ((r + 1) * U) ^ 2 := add_le_add m2 s0
    _ = U * ((1 + 2 * j * (r + 1) ^ 2) * U) := by ring
    _ ≤ (2 / (r : ℝ)) ^ j * ((1 + 2 * j * (r + 1) ^ 2) * U) := by gcongr
    _ = _ := by ring
end
end Packets
