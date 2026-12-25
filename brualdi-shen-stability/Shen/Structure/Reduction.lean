module

public import LongBoard
public import Shen.Structure.Scale

@[expose] public section
namespace BrualdiShen
open Staircase

/-- The varying-density crossing implication in the many-cell range. -/
def CrossingTheorem : Prop :=
  ∃ M : ℕ, ∀ {r c : ℕ}, 0 < r → 0 < c → Even r → Even c → M ≤ r →
    r ≤ c^10 → c < r^100 → ∀ A : Board r c, Balanced A →
      (radius r)^4 * (c:ℝ)^3 < ((robustTriples A ((radius r)^4)).card : ℝ) → Tiles A

theorem sparse_increase {r c : ℕ} (A : Board r c) {a b : ℝ} (hab : a ≤ b)
    (h : ((robustTriples A a).card : ℝ) ≤ a * (c:ℝ)^3) :
    ((robustTriples A b).card : ℝ) ≤ b * (c:ℝ)^3 := by
  classical
  have hs : robustTriples A b ⊆ robustTriples A a := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro u v hu hv
    exact (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)).trans
      ((Finset.mem_filter.mp hp).2 u v hu hv)
  exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    (h.trans (mul_le_mul_of_nonneg_right hab (by positivity)))

theorem stability_of_crossing (cross : CrossingTheorem) :
    ∃ M : ℕ, ∀ {m n : ℕ}, 0 < m → 0 < n → Even m → Even n → m ≤ n → M ≤ m →
      ∀ A : Board m n, Balanced A → ¬ Tiles A →
        2*n < m^6 ∧ ∃ B : Board m n, Balanced B ∧ Paired B ∧ SignedStaircase B ∧
          m * edits A B ^ 400000 ≤ (390*m*n)^400000 := by
  obtain ⟨M,hM⟩ := cross
  refine ⟨max M 2, ?_⟩
  intro m n hm hn em en hmn hmin A ha ht
  have hshort : 2*n < m^6 := lt_of_not_ge (fun h => ht (long_board hm hn em en hmn A ha h))
  have h6 : n < m^6 := by omega
  have h100 : n < m^100 := h6.trans_le (Nat.pow_le_pow_right hm (by decide))
  have hm10 : m ≤ n^10 := hmn.trans (Nat.le_self_pow (by decide) _)
  have hn10 : n ≤ m^10 := h6.le.trans (Nat.pow_le_pow_right hm (by decide))
  have hm100 : m < n^100 := hmn.trans_lt
    (h100.trans_le (Nat.pow_le_pow_left hmn _))
  have hM' : M ≤ m := le_trans (le_max_left _ _) hmin
  have hc := le_of_not_gt (mt (hM hm hn em en hM' hm10 h100 A ha) ht)
  have hr := le_of_not_gt (mt (hM hn hm en em (hM'.trans hmn) hn10 hm100
    (transpose A) ha.transpose) (fun h => ht h.transpose))
  have hab := pow_le_pow_left₀ (radius_pos hn).le (radius_anti hm hmn) 4
  obtain ⟨B,hb,hp,hs,he⟩ := Restore.stable_of_sparse hm hn em en ha
    (radius_pos hm) (radius_le hm) hc (sparse_increase _ hab hr)
  exact ⟨hshort,B,hb,hp,hs,edit_power hm he⟩

end BrualdiShen
