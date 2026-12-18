module

public import TT

@[expose] public section

/-! Adapted from the companion two-point proof.
 The common-bias product bound, diagonal case and critical power sum. -/
namespace TT

theorem product_bound {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p) (hu : p ≤ P)
    (F : Fin 3 → Family n) (hc : Cross F) :
    (∏ i, mass p (F i)) ≤ p ^ 9 ∧
    ((∏ i, mass p (F i)) = p ^ 9 ↔ Extremal p F) := by
  obtain ⟨c,hc',he⟩ := bias_exponent hp hu
  have hh := endpoint_product hn _ (upper_cross hn hc)
  have h := compare_upper hp hu F hc' he
  have h0 : 0 ≤ ∏ i, mass P (upper (F i)) :=
    Finset.prod_nonneg fun _ _ => mass_nonneg P_pos.le P_lt_one.le _
  have hc0 : 0 < c := by linarith
  have h6 : (P^9)^c = p^9 := by
    rw [← Real.rpow_natCast_mul P_pos.le,mul_comm,Real.rpow_mul_natCast P_pos.le,he]
  have hb := (Real.rpow_le_rpow h0 hh.1 hc0.le).trans_eq h6
  refine ⟨h.trans hb,⟨fun eq => sharp_upper hp hu eq (hh.2 ?_),fun hm => (attain hm).2⟩⟩
  apply le_antisymm hh.1
  apply (Real.rpow_le_rpow_iff (pow_nonneg P_pos.le _) h0 hc0).mp
  exact h6.le.trans (eq.ge.trans h)

theorem diagonal_bound {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p) (hu : p ≤ P)
    (G : Family n) (hg : ThreeWise G) :
    mass p G ≤ p ^ 3 ∧
    (mass p G = p ^ 3 ↔
      (∃ C : Finset (Fin n), C.card = 3 ∧ G = star C) ∨
      (p = P ∧ 6 ≤ n ∧ ∃ C : Finset (Fin n), C.card = 6 ∧ G = five C)) := by
  have h := product_bound hn hp hu (fun _ => G) hg
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Extremal,
    forall_const] at h
  have hx : 0 ≤ mass p G := mass_nonneg hp.le (hu.trans P_lt_one.le) _
  have he : p^9 = (p^3)^3 := by ring
  rw [he] at h
  have hb : mass p G ≤ p^3 := by
    by_contra! hlt
    exact (pow_lt_pow_left₀ hlt (pow_nonneg hp.le 3) (by decide : 3 ≠ 0)).not_ge h.1
  refine ⟨hb,⟨fun eq => h.2.mp (by rw [eq]),fun hm => ?_⟩⟩
  exact le_antisymm hb (le_of_not_gt fun hlt =>
    (pow_lt_pow_left₀ hlt hx (by decide : 3 ≠ 0)).ne (h.2.mpr hm))

theorem critical_sum {n : ℕ} (hn : 3 ≤ n) (F : Fin 3 → Family n)
    (hc : Cross F) (hne : ∀ i, (F i).Nonempty) :
    (∑ i, (mass P (F i) / P ^ 3) ^ ((1 : ℝ) / 5)) ≤ (3 : ℝ) :=
  (endpoint_sum hn F hc hne).1

end TT
