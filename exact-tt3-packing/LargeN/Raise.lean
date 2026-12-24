module

public import LargeN.Defect

@[expose] public section

/-! # 7.4, raising the excess -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

/-- A symmetric set of ordered pairs off the diagonal is even. -/
lemma even_symm (s : Finset (V × V)) (h1 : ∀ p ∈ s, p.1 ≠ p.2) (h2 : ∀ p ∈ s, p.swap ∈ s) :
    Even #s := by
  have : ∑ _p ∈ s, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun p _ => p.swap) (fun _ _ => by decide) (fun p hp _ e => ?_)
      (fun p hp => h2 p hp) (fun p _ => Prod.swap_swap p)
    exact h1 p hp (congrArg Prod.snd e)
  rw [sum_const, nsmul_eq_mul, mul_one] at this
  exact ZMod.natCast_eq_zero_iff_even.1 this

lemma even_exc {A : Finset V} {c : V → Fin 3} {U : V → V → Prop} (hs : ∀ x y, U x y → U y x) :
    Even (exc A c U) := by
  unfold exc
  refine Even.sub ?_ (even_two_mul _)
  refine (Int.even_coe_nat _).2 (even_symm _ (fun p hp => (mem_filter.1 hp).2.1) fun p hp => ?_)
  simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at *
  exact ⟨hp.1.symm, hp.2.1.symm, fun e => hp.2.2.1 (hs _ _ e), hp.2.2.2.symm⟩

/-- The degrees of a packing sum to `6 |D|`. -/
lemma sum_degIn (h : IsTour adj) {A : Finset V} {D : Finset (Finset V)} (hD : IsPack adj A D) :
    ∑ v ∈ A, degIn A (Cov D) v = 6 * #D := by
  rw [← hD.card_cov h, card_filter, sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [degIn, card_filter]
  refine sum_congr rfl fun u _ => ?_
  congr 1; simp only [Cov, eq_iff_iff]; tauto

/-- A large set with small used degrees contains a transitive triple of unused arcs. -/
lemma free_triple (h : IsTour adj) {A S : Finset V} {W : V → V → Prop} {b : ℕ} (hS : S ⊆ A)
    (hs : ∀ x y, W x y → W y x) (hW : ∀ v ∈ A, degIn A W v ≤ b) (hb : 4 * b + 4 ≤ #S) :
    ∃ T ⊆ S, Tr adj T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ W x y := by
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ S, 2 * b + 1 < #{u ∈ S | adj v u} := by
    by_contra hn; push Not at hn
    have := small_out h S (2 * b + 1)
    rw [filter_true_of_mem hn] at this
    omega
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show #{u ∈ A | u ≠ v ∧ W v u} < #{u ∈ S | adj v u} from
      lt_of_le_of_lt (hW v (hS hv)) (by omega))
  obtain ⟨xS, vx⟩ := mem_filter.1 hx
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert x ({u ∈ A | u ≠ v ∧ W v u} ∪ {u ∈ A | u ≠ x ∧ W x u})) <
        #{u ∈ S | adj v u} from by
      have a1 := card_insert_le x ({u ∈ A | u ≠ v ∧ W v u} ∪ {u ∈ A | u ≠ x ∧ W x u})
      have a2 := card_union_le {u ∈ A | u ≠ v ∧ W v u} {u ∈ A | u ≠ x ∧ W x u}
      have a3 : #{u ∈ A | u ≠ v ∧ W v u} ≤ b := hW v (hS hv)
      have a4 : #{u ∈ A | u ≠ x ∧ W x u} ≤ b := hW x (hS xS)
      omega)
  obtain ⟨yS, vy⟩ := mem_filter.1 hy
  simp only [mem_insert, mem_union, mem_filter, not_or, not_and] at hx' hy'
  have n1 : ¬ W v x := hx' (hS xS) (h.ne vx).symm
  have n2 : ¬ W v y := hy'.2.1 (hS yS) (h.ne vy).symm
  have n3 : ¬ W x y := hy'.2.2 (hS yS) hy'.1
  refine ⟨{v, x, y}, ?_, h.tr_out vx vy (Ne.symm hy'.1), ?_⟩
  · intro u; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  · intro p a q b n
    simp only [mem_insert, mem_singleton] at a b
    rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
      first | exact absurd rfl n | assumption | exact fun e => by have := hs _ _ e; contradiction

/-- Invariant of the packing. -/
def RInv (adj : V → V → Prop) (A : Finset V) (c : V → Fin 3) (U : V → V → Prop) (a : ℝ) (R : ℕ)
    (D : Finset (Finset V)) : Prop :=
  IsPack adj A D ∧ (∀ x y, Cov D x y → ¬ U x y) ∧ (∀ T ∈ D, ∀ v ∈ T, c v = 0) ∧
    (∀ v ∈ A, (degIn A (Cov D) v : ℝ) ≤ a) ∧
    exc A c (fun x y => U x y ∨ Cov D x y) = exc A c U + 12 * #D ∧
    exc A c (fun x y => U x y ∨ Cov D x y) ≤ 2 * R

/-- The greedy step. -/
lemma rstep {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) (h : IsTour adj) {A : Finset V}
    {c : V → Fin 3} {U : V → V → Prop} {R : ℕ} {D : Finset (Finset V)}
    (hs : ∀ x y, U x y → U y x) (hn : ⌈10 / η ^ 2⌉₊ ≤ #A)
    (hA : (#A : ℝ) / 4 ≤ #{v ∈ A | c v = 0}) (hU : ∀ v ∈ A, (degIn A U v : ℝ) ≤ 10 * η * #A)
    (hR : (R : ℝ) ≤ 1.05 * #A) (hX : -(η ^ 2 * #A ^ 2 / 400) ≤ (exc A c U : ℝ))
    (hI : RInv adj A c U (3 * η * #A) R D)
    (hl : exc A c (fun x y => U x y ∨ Cov D x y) < 2 * (R : ℤ) - 10) :
    ∃ D', #D' = #D + 1 ∧ RInv adj A c U (3 * η * #A) R D' := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  obtain ⟨b1, b2, b3⟩ := big_n h0 h1 hn
  have sW : ∀ x y, U x y ∨ Cov D x y → U y x ∨ Cov D y x := fun x y =>
    Or.imp (hs x y) Cov.symm
  have hl' : exc A c (fun x y => U x y ∨ Cov D x y) + 12 ≤ 2 * R := by
    obtain ⟨k, hk⟩ := even_exc (A := A) (c := c) sW
    rw [hk] at hl ⊢; omega
  set H := {v ∈ A | 2 * (η * #A) ≤ (degIn A (Cov D) v : ℝ)} with hH
  have hHc : (#H : ℝ) ≤ η * #A := by
    have a1 := markov (A := A) (f := degIn A (Cov D)) (a := 2 * (η * #A))
    rw [sum_degIn h i1] at a1
    have a2 : (exc A c U : ℝ) + 12 * #D ≤ 2 * R := by exact_mod_cast i5 ▸ i6
    have a3 : 10 * (#A : ℝ) ≤ (η * #A) * (η * #A) := by
      have := mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg (α := ℝ) #A)
      linarith [this, (by ring : η ^ 2 * #A * #A = (η * #A) * (η * #A))]
    have a4 : η ^ 2 * #A ^ 2 = (η * #A) * (η * #A) := by ring
    push_cast at a1
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 2 * (η * #A))
    linarith
  set S := {v ∈ A | c v = 0} \ H with hS
  have hSA : S ⊆ A := sdiff_subset.trans (filter_subset _ _)
  have hSc : (#A : ℝ) / 4 - η * #A ≤ #S := by
    have : (#{v ∈ A | c v = 0} : ℝ) ≤ #S + #H := by
      exact_mod_cast tsub_le_iff_right.1 (le_card_sdiff H {v ∈ A | c v = 0})
    linarith
  obtain ⟨T, hTS, hT, hu⟩ := free_triple h (W := fun x y => U x y ∨ Cov D x y)
    (b := ⌊13 * (η * #A)⌋₊) hSA sW (fun v hv => Nat.le_floor (by
      have : (degIn A (fun x y => U x y ∨ Cov D x y) v : ℝ) ≤ degIn A U v + degIn A (Cov D) v := by
        exact_mod_cast degIn_or A U (Cov D) v
      linarith [i4 v hv, hU v hv])) (by
      have := Nat.floor_le (by linarith : 0 ≤ 13 * (η * #A))
      have : (4 * ⌊13 * (η * #A)⌋₊ + 4 : ℝ) ≤ #S := by linarith
      exact_mod_cast this)
  have hTA := hTS.trans hSA
  have hT3 := h.card_tr hT
  have hc : ∀ v ∈ T, c v = 0 := fun v hv => (mem_filter.1 (mem_sdiff.1 (hTS hv)).1).2
  obtain ⟨j1, j2, j3⟩ := add_pack h i1 i2 hTA hT hu
  have j4 := add_exc_int c hTA hT3 hu fun x hx y hy => (hc x hx).trans (hc y hy).symm
  refine ⟨D ∪ {T}, j2, j1, j3, fun T' hT' => ?_, fun v hv => ?_, ?_, by rw [j4]; exact hl'⟩
  · rcases mem_union.1 hT' with a | a
    · exact i3 T' a
    · rw [mem_singleton.1 a]; exact hc
  · have a1 := add_deg (A := A) hT3 D v
    split_ifs at a1 with e
    · have a2 : (degIn A (Cov D) v : ℝ) < 2 * (η * #A) := by
        by_contra hh
        exact (mem_sdiff.1 (hTS e)).2 (mem_filter.2 ⟨hv, not_lt.1 hh⟩)
      have a3 : (degIn A (Cov (D ∪ {T})) v : ℝ) ≤ degIn A (Cov D) v + 2 := by exact_mod_cast a1
      linarith
    · exact (Nat.cast_le.2 a1).trans (by simpa using i4 v hv)
  · rw [j4, i5, j2]; push_cast; ring

/-- 7.4, raising the excess. -/
theorem raise {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10 ^ 9) : RaiseStmt η := by
  refine ⟨⌈10 / η ^ 2⌉₊, fun V adj A c U R h hs hn hA hU hX hR hX' => ?_⟩
  by_contra hno
  have key : ∀ k : ℕ, ∃ D, #D = k ∧ RInv adj A c U (3 * η * #A) R D := by
    intro k
    induction k with
    | zero =>
      refine ⟨∅, rfl, pack_empty A, fun x y e => absurd e (cov_empty x y), by simp, fun v _ => ?_,
        by rw [or_cov_empty]; simp, by rw [or_cov_empty]; exact hX⟩
      simp [degIn, cov_empty]; positivity
    | succ k ih =>
      obtain ⟨D, rfl, hI⟩ := ih
      refine rstep h0 h1 h hs hn hA hU hR hX' hI (not_le.1 fun hl => hno ?_)
      exact ⟨D, hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hl, hI.2.2.2.2.2⟩
  obtain ⟨D, hD, hI⟩ := key (2 * R + (exc A c U).natAbs + 1)
  have a1 := hI.2.2.2.2.1
  have a2 := hI.2.2.2.2.2
  rw [a1, hD] at a2
  push_cast at a2
  have := neg_abs_le (exc A c U)
  have := abs_nonneg (exc A c U)
  linarith

end LargeN
