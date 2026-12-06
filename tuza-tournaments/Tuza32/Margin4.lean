module

public import Tuza32.C4Pack
public import Tuza32.C4W
public import Tuza32.C4CertE0
public import Tuza32.C4CertE1

@[expose] public section

/-!
# Tuza 32: `P(n)` for `n ≡ 4 (mod 12)`, `n ≥ 64`, given the design

`n = 12t + 28`, `t ≥ 3`. The design is lean11's `Spec.FSpec n B` (the design triangles `B` of the
star/tripole layout). Anchor `x` with `a = outdeg x ≥ n/2` (else reverse), `a = 2d + 2κ + e`,
`d = 3t + 3`; Lemma B gives `2κ + e ≤ 3t + 14`, and `2a ≥ n` gives `κ ≥ 4`.

* `κ = 4`: the 15 special states with 4 pairs on `O` (`cB*`), no dipole wholly on `O`; weights `WW4`.
* `κ = 5`: the 3 states with 5 pairs on `O` (`cA0 … cA2`); weights `WWs t 5`.
* `κ ≥ 6`: those 3 with `κ - 5` dipoles on `O`, and `cA3` (6 pairs) with `κ - 6`; weights `WWs t κ`.

Each regime: the weights are a convex combination of the per-state table averages (`mix*`), so one state
reaches them; that state gives a packing (`pack_state`); lean10's LP bound and lean8's CertR04 certificate
(`cert_pos_*`) finish exactly as in lean10's `core2`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C4

open Tuza32 Tuza32.Margin Tuza32.Margin.R4

lemma gN_class4 (t : ℕ) : gN (12 * t + 28) = 18 * t ^ 2 + 81 * t + 91 := by
  unfold gN
  have h1 : (12 * t + 28 - 1) ^ 2 = 4 * (36 * t ^ 2 + 162 * t + 182) + 1 := by
    rw [show 12 * t + 28 - 1 = 12 * t + 27 by omega]; ring
  rw [h1]
  generalize t ^ 2 = T
  omega

lemma pick_avg (s : Finset ℕ) (hs : s.Nonempty) (T : ℕ → ℚ) (X : ℚ)
    (h : X * s.card ≤ ∑ j ∈ s, T j) : ∃ j ∈ s, X ≤ T j := by
  by_contra hc
  push_neg at hc
  have := sum_lt_sum_of_nonempty hs hc
  rw [sum_const, nsmul_eq_mul] at this
  linarith

lemma pick4 (X a b c d p q : ℚ) (hp : 0 < p) (hq : 0 < q) (h1 : 3 * p + q = 1)
    (h : X ≤ p * (a + b + c) + q * d) : X ≤ a ∨ X ≤ b ∨ X ≤ c ∨ X ≤ d := by
  by_contra hh
  push_neg at hh
  obtain ⟨ha, hb, hc, hd⟩ := hh
  have e1 := mul_lt_mul_of_pos_left ha hp
  have e2 := mul_lt_mul_of_pos_left hb hp
  have e3 := mul_lt_mul_of_pos_left hc hp
  have e4 := mul_lt_mul_of_pos_left hd hq
  have e : 3 * (p * X) + q * X = X := by linear_combination X * h1
  linarith

/-! ## The certificates by parity -/

lemma certK4 (t : ℚ) (ht : 3 ≤ t) (e b₀ b₁ b₂ b₃ : Bool) : 0 < exprB (WW4 t e) t 4 e b₀ b₁ b₂ b₃ := by
  cases e
  · exact cert_pos_k4_false t ht _ _ _ _
  · exact cert_pos_k4_true t ht _ _ _ _

lemma certK5 (t : ℚ) (ht : 3 ≤ t) (e b₀ b₁ b₂ b₃ : Bool) : 0 < exprB (WWs t 5 e) t 5 e b₀ b₁ b₂ b₃ := by
  cases e
  · exact cert_pos_k5_false t ht _ _ _ _
  · exact cert_pos_k5_true t ht _ _ _ _

lemma certK6 (t : ℚ) (ht : 3 ≤ t) (e b₀ b₁ b₂ b₃ : Bool) : 0 < exprB (WWs t 6 e) t 6 e b₀ b₁ b₂ b₃ := by
  cases e
  · exact cert_pos_k6_false t ht _ _ _ _
  · exact cert_pos_k6_true t ht _ _ _ _

lemma certSt (t k : ℚ) (ht : 3 ≤ t) (hk0 : 7 ≤ k) (e : Bool) (hk1 : 4 * k + 2 * (e.toNat : ℚ) ≤ 28 + 6 * t)
    (b₀ b₁ b₂ b₃ : Bool) : 0 < exprB (WWs t k e) t k e b₀ b₁ b₂ b₃ := by
  cases e
  · exact cert_pos_stable_false t k ht hk0 (by simp at hk1; linarith) _ _ _ _
  · exact cert_pos_stable_true t k ht hk0 (by simp at hk1; linarith) _ _ _ _

/-! ## One special state reaches its table average -/

lemma stateA (t : ℕ) {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    (uO : Bool) (j : ℕ) (hj : j < 4) (κ' : ℕ) (hκ' : κ' ≤ 3 * t + 3) (φ : ℕ → ℚ) (k : ℚ)
    (hk : (κ' : ℚ) = k) :
    ∃ s ∈ St (3 * t + 3) κ', ∑ i ∈ range 4, WAf uO j (t : ℚ) (3 * (t : ℚ) + 3) k i * φ i ≤
      ∑ b ∈ B, φ ((b.filter fun v => labN t uO (cAf j) s v = 1).card) := by
  obtain ⟨s, hs, h⟩ := exists_state t hB uO (cAf j) κ' hκ' φ
  refine ⟨s, hs, ?_⟩
  have hd : ((3 * t + 3 : ℕ) : ℚ) = 3 * (t : ℚ) + 3 := by push_cast; ring
  rw [E_Af uO j hj, hd, hk] at h
  exact h

lemma stateB (t : ℕ) {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    (uO : Bool) (j : ℕ) (hj : j < 15) (φ : ℕ → ℚ) :
    ∃ s ∈ St (3 * t + 3) 0, ∑ i ∈ range 4, WBf uO j (t : ℚ) (3 * (t : ℚ) + 3) 0 i * φ i ≤
      ∑ b ∈ B, φ ((b.filter fun v => labN t uO (cBf j) s v = 1).card) := by
  obtain ⟨s, hs, h⟩ := exists_state t hB uO (cBf j) 0 (by omega) φ
  refine ⟨s, hs, ?_⟩
  have hd : ((3 * t + 3 : ℕ) : ℚ) = 3 * (t : ℚ) + 3 := by push_cast; ring
  rw [E_Bf uO j hj, hd, Nat.cast_zero] at h
  exact h

/-! ## The core -/

theorem core4 (t : ℕ) (ht : 3 ≤ t) {B : Finset (Finset (Fin (12 * t + 28)))}
    (hB : Spec.FSpec (12 * t + 28) B)
    {adj : Fin (12 * t + 28) → Fin (12 * t + 28) → Prop} (hT : IsTournament adj) (x : Fin (12 * t + 28))
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 28 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 28 : ℕ) - 1)|)
    (hx : 12 * t + 28 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ 18 * t ^ 2 + 81 * t + 91 ≤ P.card := by
  have hLB := lemmaB hT x hbal hx
  have hxr := outdeg_add_rev hT x
  set a := outdeg adj x with ha_def
  generalize huO : decide (a % 2 = 1) = uO
  set κ := a / 2 - (3 * t + 3) with hκ
  have hu1 : uO.toNat ≤ 1 := by cases uO <;> decide
  have haκ : a = 6 * t + 6 + 2 * κ + uO.toNat := by
    subst huO
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega
  have hk4 : 4 ≤ κ := by omega
  have hkB : 2 * κ + uO.toNat ≤ 3 * t + 14 := by omega
  have ht' : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have ht0 : (0 : ℚ) ≤ (t : ℚ) := by positivity
  set φ := ff adj x with hφ
  -- class sizes
  have c2 : (univ.filter fun v => col adj x v = 2).card + a + 1 = 12 * t + 28 := by
    have h1 := card_O_add_I (adj := adj) x
    have h2 := card_Oset (adj := adj) x hT
    simp only [Oset, Iset] at h1 h2
    omega
  set b := (univ.filter fun v => col adj x v = 2).card with hb_def
  have ha_q : (a : ℚ) = aa (t : ℚ) (κ : ℚ) uO := by
    have : (a : ℚ) = 6 * (t : ℚ) + 6 + 2 * (κ : ℚ) + (uO.toNat : ℚ) := by
      rw [haκ]; push_cast; ring
    cases uO <;> simp only [aa, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at this ⊢ <;>
      linarith
  have hb_q : (b : ℚ) = bb (t : ℚ) (κ : ℚ) uO := by
    have e : (b : ℚ) + a + 1 = 12 * (t : ℚ) + 28 := by exact_mod_cast c2
    have : (b : ℚ) = 12 * (t : ℚ) + 27 - a := by linarith
    rw [this, ha_q]; cases uO <;> simp only [aa, bb] <;> ring
  have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
  have hb3 : (3 : ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hOa : (Oset adj x).card = a := card_Oset (adj := adj) x hT
  have hIb : (Iset adj x).card = b := rfl
  have hNq : ∀ i ∈ range 4, ((TS adj x i (3 - i)).card : ℚ) = NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [card_TS (adj := adj) x i (3 - i), hOa, hIb]
    push_cast
    rw [mem_range] at hi
    interval_cases i
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 3 - 0 = 3 from rfl,
        cast_choose_three, hb_q]
      rfl
    · simp only [Nat.choose_one_right, show 3 - 1 = 2 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) (κ : ℚ) uO * bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) / 2
      ring
    · simp only [Nat.choose_one_right, show 3 - 2 = 1 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * bb (t : ℚ) (κ : ℚ) uO / 2
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, show 3 - 3 = 0 from rfl,
        cast_choose_three, ha_q]
      rfl
  have hNpos : ∀ i ∈ range 4, (0 : ℚ) < NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [← hNq i hi, card_TS (adj := adj) x i (3 - i), hOa, hIb]
    rw [mem_range] at hi
    have : 0 < a.choose i * b.choose (3 - i) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact_mod_cast this
  have hff : ∀ i ∈ range 4, φ i = (tr adj x i : ℚ) / NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi; rw [hφ]; unfold ff tr; rw [hNq i hi]
  have htrle : ∀ i, (tr adj x i : ℚ) ≤ (TS adj x i (3 - i)).card := fun i => by
    unfold tr; exact_mod_cast card_filter_le _ _
  have hlo : ∀ i ∈ range 4, 1 - UU (t : ℚ) (κ : ℚ) uO i ≤ φ i := by
    intro i hi
    rw [hff i hi]
    apply lo_div (hNpos i hi)
    have hA := ha3
    have hBb := hb3
    rw [mem_range] at hi
    interval_cases i
    · have h1 : tMin b ≤ (tr adj x 0 : ℚ) := by
        have := tMin_le_inside hT (Iset adj x)
        unfold tr; rw [show 3 - 0 = 3 from rfl, TS_zero hT x]; exact this
      have h2 := tMin_ge b
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 0) * NN (t : ℚ) (κ : ℚ) uO 0 = (b : ℚ) * (b - 1) * (b - 3) / 8 := by
        show (1 - (bb (t : ℚ) (κ : ℚ) uO + 1) / (4 * (bb (t : ℚ) (κ : ℚ) uO - 2))) *
          (bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) * (bb (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← hb_q]
        have : (b : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc12 hT x
      have hN1 : ((TS adj x 1 2).card : ℚ) = NN (t : ℚ) (κ : ℚ) uO 1 := hNq 1 (by simp)
      rw [hOa, hIb, hN1] at h1
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 1) * NN (t : ℚ) (κ : ℚ) uO 1 =
          NN (t : ℚ) (κ : ℚ) uO 1 - (a : ℚ) * (b : ℚ) ^ 2 / 4 := by
        show (1 - bb (t : ℚ) (κ : ℚ) uO / (2 * (bb (t : ℚ) (κ : ℚ) uO - 1))) *
          (aa (t : ℚ) (κ : ℚ) uO * bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) / 2) =
          aa (t : ℚ) (κ : ℚ) uO * bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) / 2 - _
        rw [← ha_q, ← hb_q]
        have : (b : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc21 hT x
      have hN2 : ((TS adj x 2 1).card : ℚ) = NN (t : ℚ) (κ : ℚ) uO 2 := hNq 2 (by simp)
      rw [hOa, hIb, hN2] at h1
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 2) * NN (t : ℚ) (κ : ℚ) uO 2 =
          NN (t : ℚ) (κ : ℚ) uO 2 - (b : ℚ) * (a : ℚ) ^ 2 / 4 := by
        show (1 - aa (t : ℚ) (κ : ℚ) uO / (2 * (aa (t : ℚ) (κ : ℚ) uO - 1))) *
          (aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * bb (t : ℚ) (κ : ℚ) uO / 2) =
          aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * bb (t : ℚ) (κ : ℚ) uO / 2 - _
        rw [← ha_q, ← hb_q]
        have : (a : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 : tMin a ≤ (tr adj x 3 : ℚ) := by
        have := tMin_le_inside hT (Oset adj x)
        rw [hOa] at this
        unfold tr; rw [show 3 - 3 = 0 from rfl, TS_three hT x]; exact this
      have h2 := tMin_ge a
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 3) * NN (t : ℚ) (κ : ℚ) uO 3 = (a : ℚ) * (a - 1) * (a - 3) / 8 := by
        show (1 - (aa (t : ℚ) (κ : ℚ) uO + 1) / (4 * (aa (t : ℚ) (κ : ℚ) uO - 2))) *
          (aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * (aa (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← ha_q]
        have : (a : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
  have hhi : ∀ i ∈ range 4, φ i ≤ 1 := by
    intro i hi
    rw [hff i hi, div_le_one (hNpos i hi), ← hNq i hi]
    exact htrle i
  have hL : LL (t : ℚ) (κ : ℚ) uO ≤ ∑ i ∈ range 4, NN (t : ℚ) (κ : ℚ) uO i * φ i := by
    have e1 : ∑ i ∈ range 4, NN (t : ℚ) (κ : ℚ) uO i * φ i = ∑ i ∈ range 4, (tr adj x i : ℚ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hff i hi]; field_simp [(hNpos i hi).ne']
    rw [e1, ← Nat.cast_sum, ← sum_tr hT x]
    have hv : ∀ v, v ≠ x → 6 * t + 13 + 1 + (a - (6 * t + 14)) ≤ outdeg adj v ∨
        outdeg adj v + (a - (6 * t + 14)) ≤ 6 * t + 13 := by
      intro v _
      have h := hbal v
      have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - ((12 * t + 28 : ℕ) - 1) := by push_cast; omega
      rw [abs_of_nonneg hpos] at h
      rcases le_abs'.1 h with h | h <;> push_cast at h <;> omega
    have := trans_avoid_ge hT x (6 * t + 13) (a - (6 * t + 14)) (by ring) hv
    refine le_trans (le_of_eq ?_) this
    have hδ : ((a - (6 * t + 14) : ℕ) : ℚ) = (a : ℚ) - 6 * (t : ℚ) - 14 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hδ, ha_q]
    simp only [LL, mm]
    push_cast; ring
  /- The LP bound and the certificate, for any weights reached by one state. -/
  have key : ∀ (W : ℕ → ℚ) (v : ℚ), ∑ i ∈ range 4, W i * φ i ≤ v →
      ∑ i ∈ range 4, W i = rho (t : ℚ) * ∑ i ∈ range 4, NN (t : ℚ) (κ : ℚ) uO i →
      0 < exprB W (t : ℚ) (κ : ℚ) uO (decide (0 < eps W (t : ℚ) (κ : ℚ) uO 0))
        (decide (0 < eps W (t : ℚ) (κ : ℚ) uO 1)) (decide (0 < eps W (t : ℚ) (κ : ℚ) uO 2))
        (decide (0 < eps W (t : ℚ) (κ : ℚ) uO 3)) →
      gg (t : ℚ) - 1 < mm (t : ℚ) + v := by
    intro W v hv hW hc
    rw [← exprB_eq] at hc
    have hLP := lp_bound φ (NN (t : ℚ) (κ : ℚ) uO) W (UU (t : ℚ) (κ : ℚ) uO) (rho (t : ℚ))
      (LL (t : ℚ) (κ : ℚ) uO) hlo hhi (rho_nonneg _ ht0) hL hW
    have hc' : 0 < mm (t : ℚ) + rho (t : ℚ) * LL (t : ℚ) (κ : ℚ) uO - (gg (t : ℚ) - 1) -
        ∑ i ∈ range 4, (if 0 < W i - rho (t : ℚ) * NN (t : ℚ) (κ : ℚ) uO i
          then (W i - rho (t : ℚ) * NN (t : ℚ) (κ : ℚ) uO i) * UU (t : ℚ) (κ : ℚ) uO i else 0) := hc
    linarith
  /- One state gives a packing. -/
  have hpackC : ∀ (c : ℕ → Bool) (κ' : ℕ) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool)),
      s ∈ St (3 * t + 3) κ' → (∑ i ∈ range 7, (c i).toNat) + κ' = κ →
      ∃ P, IsPacking adj P ∧ ⌈(6 * (t : ℚ) + 13) +
        ∑ b ∈ B, φ ((b.filter fun v => labN t uO c s v = 1).card)⌉ ≤ (P.card : ℤ) := by
    intro c κ' s hs hsum
    have hZ : s.1.card = κ' := (mem_powersetCard.1 (mem_product.1 hs).1).2
    exact pack_state t hB hT x uO c s (by rw [hZ]; omega)
  have hfin : ∀ v : ℚ, gg (t : ℚ) - 1 < mm (t : ℚ) + v →
      (∃ P, IsPacking adj P ∧ ⌈(6 * (t : ℚ) + 13) + v⌉ ≤ (P.card : ℤ)) →
      ∃ P, IsPacking adj P ∧ 18 * t ^ 2 + 81 * t + 91 ≤ P.card := by
    rintro v hv ⟨P, hP, hc⟩
    refine ⟨P, hP, ?_⟩
    have hg : (18 * (t : ℚ) ^ 2 + 81 * t + 91) = gg (t : ℚ) := by simp only [gg, mm]; ring
    have h1 : ((18 * t ^ 2 + 81 * t + 91 : ℕ) : ℤ) - 1 < ⌈(6 * (t : ℚ) + 13) + v⌉ := by
      rw [Int.lt_ceil]; push_cast; simp only [mm] at hv; linarith
    have : ((18 * t ^ 2 + 81 * t + 91 : ℕ) : ℤ) ≤ P.card := by linarith
    exact_mod_cast this
  /- The three regimes. -/
  rcases Nat.lt_or_ge κ 5 with h4 | h5
  · -- κ = 4: the fifteen 4-pair states
    have hk : κ = 4 := by omega
    have hkq : (κ : ℚ) = 4 := by exact_mod_cast hk
    set X := ∑ i ∈ range 4, WW4 (t : ℚ) uO i * φ i with hX
    have hXs : X * ((range 15).card : ℚ) ≤
        ∑ j ∈ range 15, ∑ i ∈ range 4, WBf uO j (t : ℚ) (3 * (t : ℚ) + 3) 0 i * φ i := by
      rw [card_range, sum_comm, hX, sum_mul]
      refine le_of_eq (sum_congr rfl fun i hi => ?_)
      rw [← mixB_f uO i (mem_range.1 hi) (t : ℚ) ht0, ← sum_mul]
      push_cast; ring
    obtain ⟨j, hj, hXj⟩ := pick_avg (range 15) ⟨0, by simp⟩ _ X hXs
    have hj' := mem_range.1 hj
    obtain ⟨s, hs, hsv⟩ := stateB t hB uO j hj' φ
    obtain ⟨P, hP⟩ := hpackC (cBf j) 0 s hs (by rw [sppB j hj']; omega)
    refine hfin _ ?_ ⟨P, hP⟩
    refine key (WW4 (t : ℚ) uO) _ (hXj.trans hsv) ?_ ?_
    · rw [hkq]; exact sumW4 _ uO ht0
    · rw [hkq]; exact certK4 _ ht' uO _ _ _ _
  rcases Nat.lt_or_ge κ 6 with h5' | h6
  · -- κ = 5: the three 5-pair states
    have hk : κ = 5 := by omega
    have hkq : (κ : ℚ) = 5 := by exact_mod_cast hk
    set X := ∑ i ∈ range 4, WWs (t : ℚ) 5 uO i * φ i with hX
    have hXs : X * ((range 3).card : ℚ) ≤
        ∑ j ∈ range 3, ∑ i ∈ range 4, WAf uO j (t : ℚ) (3 * (t : ℚ) + 3) 0 i * φ i := by
      rw [card_range, sum_comm, hX, sum_mul]
      refine le_of_eq (sum_congr rfl fun i hi => ?_)
      rw [← mixA5_f uO i (mem_range.1 hi) (t : ℚ) ht0, ← sum_mul]
      push_cast; ring
    obtain ⟨j, hj, hXj⟩ := pick_avg (range 3) ⟨0, by simp⟩ _ X hXs
    have hj' := mem_range.1 hj
    obtain ⟨s, hs, hsv⟩ := stateA t hB uO j (by omega) 0 (by omega) φ 0 Nat.cast_zero
    obtain ⟨P, hP⟩ := hpackC (cAf j) 0 s hs (by rw [sppA j (by omega), if_neg (by omega)]; omega)
    refine hfin _ ?_ ⟨P, hP⟩
    refine key (WWs (t : ℚ) 5 uO) _ (hXj.trans hsv) ?_ ?_
    · rw [hkq]; exact sumWs _ 5 uO ht0 (by linarith)
    · rw [hkq]; exact certK5 _ ht' uO _ _ _ _
  · -- κ ≥ 6: the three 5-pair states with κ - 5 dipoles, the 6-pair state with κ - 6
    have hkq6 : (6 : ℚ) ≤ κ := by exact_mod_cast h6
    have hkB' : 2 * (κ : ℚ) ≤ 3 * t + 14 := by
      have : 2 * κ ≤ 3 * t + 14 := by omega
      exact_mod_cast this
    have hq : (0 : ℚ) < 9 * t + 17 - κ := by linarith
    set p := (3 * (t : ℚ) + 9 - κ) / (9 * t + 17 - κ) with hp
    set q := 2 * ((κ : ℚ) - 5) / (9 * t + 17 - κ) with hq_def
    have hp0 : 0 < p := div_pos (by linarith) hq
    have hq0 : 0 < q := div_pos (by linarith) hq
    have h1 : 3 * p + q = 1 := by
      rw [hp, hq_def, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hq.ne']; ring
    let T : ℕ → ℚ := fun j => ∑ i ∈ range 4,
      WAf uO j (t : ℚ) (3 * (t : ℚ) + 3) ((κ : ℚ) - (if j = 3 then 6 else 5)) i * φ i
    have hX : ∑ i ∈ range 4, WWs (t : ℚ) κ uO i * φ i ≤ p * (T 0 + T 1 + T 2) + q * T 3 := by
      simp only [T, if_neg (show (0 : ℕ) ≠ 3 by decide), if_neg (show (1 : ℕ) ≠ 3 by decide),
        if_neg (show (2 : ℕ) ≠ 3 by decide), ↓reduceIte, mul_sum, ← sum_add_distrib]
      refine le_of_eq (sum_congr rfl fun i hi => ?_)
      rw [← mixA_f uO i (mem_range.1 hi) (t : ℚ) κ ht0 hq.ne', hp, hq_def]
      ring
    have hsel : ∃ j, j < 4 ∧ ∑ i ∈ range 4, WWs (t : ℚ) κ uO i * φ i ≤ T j := by
      rcases pick4 _ _ _ _ _ p q hp0 hq0 h1 hX with h | h | h | h
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, by omega, h⟩
      · exact ⟨2, by omega, h⟩
      · exact ⟨3, by omega, h⟩
    obtain ⟨j, hj, hXj⟩ := hsel
    have hspp := sppA j hj
    set κ' := κ - (if j = 3 then 6 else 5) with hκ'
    have hκ'q : (κ' : ℚ) = (κ : ℚ) - (if j = 3 then 6 else 5) := by
      rw [hκ', Nat.cast_sub (by split_ifs <;> omega)]
      split_ifs <;> norm_num
    obtain ⟨s, hs, hsv⟩ := stateA t hB uO j hj κ' (by split_ifs at hκ' <;> omega) φ _ hκ'q
    obtain ⟨P, hP⟩ := hpackC (cAf j) κ' s hs (by rw [hspp]; split_ifs at hκ' ⊢ <;> omega)
    refine hfin _ ?_ ⟨P, hP⟩
    refine key (WWs (t : ℚ) κ uO) _ (hXj.trans hsv) (sumWs _ _ uO ht0 hq.ne') ?_
    rcases Nat.lt_or_ge κ 7 with h6' | h7
    · have hkq : (κ : ℚ) = 6 := by exact_mod_cast (show κ = 6 by omega)
      rw [hkq]; exact certK6 _ ht' uO _ _ _ _
    · apply certSt _ _ ht' (by exact_mod_cast h7) uO
      have : 4 * κ + 2 * uO.toNat ≤ 28 + 6 * t := by omega
      exact_mod_cast this

/-- **`P(n)` for `n ≡ 4 (mod 12)`, `n ≥ 64`, given the design.** Every tournament on `12t + 28`
vertices (`t ≥ 3`) has at least `g(12t + 28)` arc-disjoint transitive triangles, for any design `B`
in lean11's `FSpec` shape. -/
theorem P_class4 (t : ℕ) (ht : 3 ≤ t) (B : Finset (Finset (Fin (12 * t + 28))))
    (hB : Spec.FSpec (12 * t + 28) B) : NuLB (12 * t + 28) (gN (12 * t + 28)) := by
  rw [gN_class4]
  intro adj hT
  obtain ⟨x, -, hxmin⟩ := exists_min_image (univ : Finset (Fin (12 * t + 28)))
    (fun v => |2 * (outdeg adj v : ℤ) - ((12 * t + 28 : ℕ) - 1)|) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 28 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 28 : ℕ) - 1)| := fun v => hxmin v (mem_univ v)
  by_cases hx : 12 * t + 28 ≤ 2 * outdeg adj x
  · exact core4 t ht hB hT x hbal hx
  · have hr := outdeg_add_rev hT x
    have hbal' : ∀ v, |(2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 28 : ℕ) - 1))| ≤
        |2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 28 : ℕ) - 1)| := by
      intro v
      have hv := outdeg_add_rev hT v
      have e1 : (2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 28 : ℕ) - 1)) =
          -(2 * (outdeg adj x : ℤ) - ((12 * t + 28 : ℕ) - 1)) := by push_cast; omega
      have e2 : (2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 28 : ℕ) - 1)) =
          -(2 * (outdeg adj v : ℤ) - ((12 * t + 28 : ℕ) - 1)) := by push_cast; omega
      rw [e1, e2, abs_neg, abs_neg]
      exact hbal v
    obtain ⟨P, hP, hc⟩ := core4 t ht hB hT.rev x hbal' (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', hc'.symm ▸ hc⟩

end Tuza32.Margin.C4

end
