module

public import Alspach.BFMSmall

@[expose] public section

/-!
# BFM, part 8: the bases `Γ(3, k, 0)` (`C₃ □ C_k`) and `Γ(3, 2h, h)`

BFM stop the reduction at `α = 3` when `c = 0` or `c = k/2` (the reduced graph has loops or
double edges) and reduce along the other generator instead. Here:

* `fam_of_bases`: two consecutive bases with the row property give all larger `α` (Lemma 1).
* `Γ(K, 3, 0) ≅ Γ(3, K, 0)` by `(i, j) ↦ (j, i)` (`torusHD`), bases `Γ(3,3,0)`, `Γ(4,3,0)`.
* `Γ(h, 6, 3) ≅ Γ(3, 2h, h)` by `(i, 3q + r) ↦ (r, i + q h)` (`halfHD`), bases `Γ(2,6,3)`,
  `Γ(3,6,3)`.
Both isomorphisms swap the edge kinds; the row property becomes property P.
-/

namespace Alspach
namespace BFM

theorem B_of_lt {α k : ℕ} (c : ZMod k) (v : Vx α k) (h : v.1.val + 1 < α) :
    B c v = (⟨v.1.val + 1, h⟩, v.2) := by
  simp [B, h]

theorem B_of_last {α k : ℕ} (c : ZMod k) (v : Vx α k) (h : v.1.val + 1 = α) :
    B c v = (⟨0, by omega⟩, v.2 + c) := by
  simp [B, show ¬ (v.1.val + 1 < α) by omega]

theorem fam_of_bases {k : ℕ} [NeZero k] {c : ZMod k} (K0 : ℕ)
    (h0 : ∃ H : HD (K0 + 1) k c, RowP H) (h1 : ∃ H : HD (K0 + 2) k c, RowP H) :
    ∀ K, K0 + 1 ≤ K → ∃ H : HD K k c, RowP H := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro hK
    by_cases e0 : K = K0 + 1
    · subst e0; exact h0
    by_cases e1 : K = K0 + 2
    · subst e1; exact h1
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 3 := ⟨K - 3, by omega⟩
    obtain ⟨H, hH⟩ := ih (m + 1) (by omega) (by omega)
    exact ⟨lemma1 H, lemma1_row H (fun j => j.val % 3 = 2) hH⟩

section Torus

variable {K : ℕ} [NeZero K]

def tf (v : Vx K 3) : Vx 3 K := (⟨v.2.val, ZMod.val_lt v.2⟩, ((v.1.val : ℕ) : ZMod K))
def tg (w : Vx 3 K) : Vx K 3 := (⟨w.2.val, ZMod.val_lt w.2⟩, ((w.1.val : ℕ) : ZMod 3))

theorem tgf (v : Vx K 3) : tg (tf v) = v := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  exact vx_ext _ _ (by simp [tf, ZMod.val_natCast, Nat.mod_eq_of_lt hi]) (by simp [tf])

theorem tfg (w : Vx 3 K) : tf (tg w) = w := by
  obtain ⟨⟨i, hi⟩, j⟩ := w
  exact vx_ext _ _ (by simp [tg, ZMod.val_natCast, Nat.mod_eq_of_lt hi]) (by simp [tg])

theorem z3_succ : ∀ j : ZMod 3, (j.val + 1 < 3 ∧ (j + 1).val = j.val + 1) ∨
    (j.val + 1 = 3 ∧ (j + 1).val = 0) := by decide +kernel

theorem tA (v : Vx K 3) : tf (A v) = B (0 : ZMod K) (tf v) := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  rcases z3_succ j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [B_of_lt (0 : ZMod K) (tf ((⟨i, hi⟩ : Fin K), j)) h1]
    exact vx_ext _ _ h2 rfl
  · rw [B_of_last (0 : ZMod K) (tf ((⟨i, hi⟩ : Fin K), j)) h1]
    exact vx_ext _ _ h2 (by show ((i : ℕ) : ZMod K) = ((i : ℕ) : ZMod K) + 0; rw [add_zero])

theorem tB (v : Vx K 3) : tf (B (0 : ZMod 3) v) = A (tf v) := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  by_cases h : i + 1 < K
  · rw [B_lt' (0 : ZMod 3) i hi h]
    exact vx_ext _ _ rfl (by show ((i + 1 : ℕ) : ZMod K) = ((i : ℕ) : ZMod K) + 1; push_cast; ring)
  · rw [B_last' (0 : ZMod 3) i hi (by omega)]
    have e : ((i + 1 : ℕ) : ZMod K) = 0 := by
      rw [show i + 1 = K by omega]; exact ZMod.natCast_self K
    push_cast at e
    exact vx_ext _ _ (by show (j + 0).val = j.val; rw [add_zero])
      (by show ((0 : ℕ) : ZMod K) = ((i : ℕ) : ZMod K) + 1; push_cast; linear_combination -e)

/-- `C₃ □ C_K` as `Γ(3, K, 0)`: a Hamilton decomposition with property P, for `K ≥ 3`. -/
theorem torusHD (hK : 3 ≤ K) : Nonempty (HD 3 K 0) := by
  obtain ⟨H, hH⟩ := fam_of_bases (k := 3) (c := 0) 2 ⟨G330HD, G330_row⟩ ⟨G430HD, G430_row⟩ K
    (by omega)
  refine ⟨swapHD H tf tg tgf tfg tA tB ?_⟩
  intro b
  obtain ⟨v, h1, h2⟩ := hH b
  refine ⟨v, ?_, h2⟩
  show v.2.val + 1 = 3
  have := ZMod.val_lt v.2
  omega

end Torus

section Half

variable {h : ℕ} [NeZero h] [NeZero (2 * h)]

def mf (v : Vx h 6) : Vx 3 (2 * h) :=
  (⟨v.2.val % 3, Nat.mod_lt _ (by norm_num)⟩, ((v.1.val + v.2.val / 3 * h : ℕ) : ZMod (2 * h)))
def mg (w : Vx 3 (2 * h)) : Vx h 6 :=
  (⟨w.2.val % h, Nat.mod_lt _ (NeZero.pos h)⟩, ((w.1.val + 3 * (w.2.val / h) : ℕ) : ZMod 6))

theorem mgf (v : Vx h 6) : mg (mf v) = v := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  have hJ := ZMod.val_lt j
  have hq : j.val / 3 ≤ 1 := by omega
  have hx : i + j.val / 3 * h < 2 * h := by
    have : j.val / 3 * h ≤ 1 * h := Nat.mul_le_mul_right h hq
    omega
  have hv : ((i + j.val / 3 * h : ℕ) : ZMod (2 * h)).val = i + j.val / 3 * h := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have hp : 0 < h := NeZero.pos h
  have e1 : (i + j.val / 3 * h) % h = i := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have e2 : (i + j.val / 3 * h) / h = j.val / 3 := by
    rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, zero_add]
  refine vx_ext _ _ ?_ ?_
  · show (((i + j.val / 3 * h : ℕ) : ZMod (2 * h))).val % h = i
    rw [hv, e1]
  · show (((j.val % 3 + 3 * ((((i + j.val / 3 * h : ℕ) : ZMod (2 * h))).val / h)) : ℕ) : ZMod 6) = j
    rw [hv, e2, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem mfg (w : Vx 3 (2 * h)) : mf (mg w) = w := by
  obtain ⟨⟨i, hi⟩, j⟩ := w
  have hJ := ZMod.val_lt j
  have hp : 0 < h := NeZero.pos h
  have hq : j.val / h ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hp]; omega
  have hy : i + 3 * (j.val / h) < 6 := by omega
  have hv : ((i + 3 * (j.val / h) : ℕ) : ZMod 6).val = i + 3 * (j.val / h) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]
  have e1 : (i + 3 * (j.val / h)) % 3 = i := by omega
  have e2 : (i + 3 * (j.val / h)) / 3 = j.val / h := by omega
  refine vx_ext _ _ ?_ ?_
  · show (((i + 3 * (j.val / h) : ℕ) : ZMod 6)).val % 3 = i
    rw [hv, e1]
  · show ((j.val % h + (((i + 3 * (j.val / h) : ℕ) : ZMod 6)).val / 3 * h : ℕ) : ZMod (2 * h)) = j
    rw [hv, e2, Nat.mod_add_div', ZMod.natCast_zmod_val]

theorem z6_succ : ∀ j : ZMod 6,
    (j.val % 3 + 1 < 3 ∧ (j + 1).val % 3 = j.val % 3 + 1 ∧ (j + 1).val / 3 = j.val / 3) ∨
    (j.val = 2 ∧ (j + 1).val = 3) ∨ (j.val = 5 ∧ (j + 1).val = 0) := by decide +kernel

theorem z6_add3 : ∀ j : ZMod 6, (j + 3).val % 3 = j.val % 3 ∧
    ((j.val / 3 = 0 ∧ (j + 3).val / 3 = 1) ∨ (j.val / 3 = 1 ∧ (j + 3).val / 3 = 0)) := by
  decide +kernel

theorem two_h_zero : ((2 * h : ℕ) : ZMod (2 * h)) = 0 := ZMod.natCast_self _

theorem mA (v : Vx h 6) : mf (A v) = B ((h : ℕ) : ZMod (2 * h)) (mf v) := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  rcases z6_succ j with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [B_of_lt ((h : ℕ) : ZMod (2 * h)) (mf ((⟨i, hi⟩ : Fin h), j)) h1]
    refine vx_ext _ _ h2 ?_
    show ((i + (j + 1).val / 3 * h : ℕ) : ZMod (2 * h)) = ((i + j.val / 3 * h : ℕ) : ZMod (2 * h))
    rw [h3]
  · rw [B_of_last ((h : ℕ) : ZMod (2 * h)) (mf ((⟨i, hi⟩ : Fin h), j))
      (by show j.val % 3 + 1 = 3; omega)]
    refine vx_ext _ _ (by show (j + 1).val % 3 = 0; rw [h2]) ?_
    show ((i + (j + 1).val / 3 * h : ℕ) : ZMod (2 * h)) =
      ((i + j.val / 3 * h : ℕ) : ZMod (2 * h)) + ((h : ℕ) : ZMod (2 * h))
    rw [h1, h2, show (3 : ℕ) / 3 = 1 from rfl, show (2 : ℕ) / 3 = 0 from rfl]
    push_cast; ring
  · rw [B_of_last ((h : ℕ) : ZMod (2 * h)) (mf ((⟨i, hi⟩ : Fin h), j))
      (by show j.val % 3 + 1 = 3; omega)]
    refine vx_ext _ _ (by show (j + 1).val % 3 = 0; rw [h2]) ?_
    show ((i + (j + 1).val / 3 * h : ℕ) : ZMod (2 * h)) =
      ((i + j.val / 3 * h : ℕ) : ZMod (2 * h)) + ((h : ℕ) : ZMod (2 * h))
    rw [h1, h2, show (0 : ℕ) / 3 = 0 from rfl, show (5 : ℕ) / 3 = 1 from rfl]
    have e := two_h_zero (h := h)
    push_cast at e ⊢
    linear_combination -e

theorem mB (v : Vx h 6) : mf (B (3 : ZMod 6) v) = A (mf v) := by
  obtain ⟨⟨i, hi⟩, j⟩ := v
  by_cases hl : i + 1 < h
  · rw [B_lt' (3 : ZMod 6) i hi hl]
    refine vx_ext _ _ rfl ?_
    show ((i + 1 + j.val / 3 * h : ℕ) : ZMod (2 * h)) = ((i + j.val / 3 * h : ℕ) : ZMod (2 * h)) + 1
    push_cast; ring
  · rw [B_last' (3 : ZMod 6) i hi (by omega)]
    obtain ⟨h1, h2⟩ := z6_add3 j
    refine vx_ext _ _ h1 ?_
    show ((0 + (j + 3).val / 3 * h : ℕ) : ZMod (2 * h)) = ((i + j.val / 3 * h : ℕ) : ZMod (2 * h)) + 1
    have e1 : ((i + 1 : ℕ) : ZMod (2 * h)) = ((h : ℕ) : ZMod (2 * h)) := by
      congr 1; omega
    have e := two_h_zero (h := h)
    push_cast at e e1
    rcases h2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · rw [q1, q2]; push_cast; linear_combination -e1
    · rw [q1, q2]; push_cast; linear_combination -e1 - e

/-- `Γ(3, 2h, h)`: a Hamilton decomposition with property P, for `h ≥ 2`. -/
theorem halfHD (hh : 2 ≤ h) : Nonempty (HD 3 (2 * h) ((h : ℕ) : ZMod (2 * h))) := by
  obtain ⟨H, hH⟩ := fam_of_bases (k := 6) (c := 3) 1 ⟨G263HD, G263_row⟩ ⟨G363HD, G363_row⟩ h
    (by omega)
  refine ⟨swapHD H mf mg mgf mfg mA mB ?_⟩
  intro b
  obtain ⟨v, h1, h2⟩ := hH b
  refine ⟨v, ?_, h2⟩
  show v.2.val % 3 + 1 = 3
  omega

end Half

end BFM
end Alspach
