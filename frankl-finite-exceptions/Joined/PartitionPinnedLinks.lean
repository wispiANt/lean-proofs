module

public import Joined.PartitionSurvival

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partition_same_link_survival_mean {V W : Finset ℕ} {h k l x y : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 2 ≤ h) (hk : 0 < k)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, 0 ≤ F A B) :
    let U := (V.erase y).erase x
    let b := avg (V.erase y) (k-1) (fun A => avg W l (F (insert y A)))
    let T := avg U (k-1) (fun A => avg W l (fun B =>
      avg (sdiff U A) (k-1) (fun C => avg (sdiff W B) l (F (insert y C)))))
    ((h : ℝ)-1) * T ≤ h*b := by
  have hxy' : x ∈ V.erase y := mem_erase.mpr ⟨hxy,hx⟩
  have h₁ := card_erase_of_mem hy
  have h₂ := card_erase_of_mem hxy'
  rw [hV] at h₁
  have hv : (k-1)+(k-1) ≤ ((V.erase y).erase x).card := by
    have hh' := Nat.mul_le_mul_right k hh
    omega
  have hw : l+l ≤ W.card := by rw [hW]; nlinarith
  dsimp only
  rw [partition_product_deletion_mean hv hw (fun A B => F (insert y A) B)]
  have ha := partition_product_avoid_mean (W := W) (l := l) hxy'
    (show k-1 ≤ ((V.erase y).erase x).card by omega)
    (fun A B => F (insert y A) B) (fun A B => hF _ B)
  have hpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hnum : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hden : ((V.erase y).card : ℝ) = (h : ℝ)*k - 1 := by
    rw [h₁, Nat.cast_sub (by nlinarith : 1 ≤ h*k), Nat.cast_mul, Nat.cast_one]
  have hde : 0 < ((V.erase y).card : ℝ) := by exact_mod_cast (card_pos.mpr ⟨x,hxy'⟩)
  have hratio : ((k-1 : ℕ) : ℝ) / (V.erase y).card ≤ 1 / (h : ℝ) := by
    apply (div_le_div_iff₀ hde hpos).mpr
    rw [hnum,hden]
    norm_num
    nlinarith [show (1 : ℝ) ≤ h by exact_mod_cast (show 1 ≤ h by omega)]
  have htest : 0 ≤ avg ((V.erase y).erase x) (k-1) (fun A => avg W l (F (insert y A))) :=
    avg_nonneg fun _ _ _ => avg_nonneg fun B _ _ => hF _ B
  have hbound := (mul_le_mul_of_nonneg_right (sub_le_sub_left hratio 1) htest).trans ha
  have hm := mul_le_mul_of_nonneg_left hbound hpos.le
  rw [← mul_assoc, show (h : ℝ) * (1-1/h) = h-1 by field_simp] at hm
  exact hm

/-- With at most two labels pinned or excluded, the general product
concentration bound applies with scale `h-3`. -/
theorem partition_pinned_scale {h k a b n : ℕ} (hh : 4 ≤ h) (hk : 0 < k)
    (ha : a ≤ k) (hb : b ≤ k) (hn : h*k-2 ≤ n) :
    a + b ≤ n ∧ a < n ∧
      ((h : ℝ)-3)^2 * ((a : ℝ)*b) ≤ ((n : ℝ)-a)*((n : ℝ)-b) := by
  have hk₀ : 1 ≤ k := hk
  have h₁ : 4*k ≤ h*k := Nat.mul_le_mul_right k hh
  have h₁' : 2*k ≤ n := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have h₂ : k < 2*k := by omega
    omega
  · have hz₀ : 0 ≤ (h : ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast (show (3 : ℕ) ≤ h by omega))
    have hn₀ : h*k ≤ n+2 := by omega
    have hn' : (h : ℝ)*k ≤ (n : ℝ)+2 := by exact_mod_cast hn₀
    have ha' : (a : ℝ) ≤ k := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ k := by exact_mod_cast hb
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
    have hK : ((h : ℝ)-3)*k ≤ (n : ℝ)-k := by linarith
    have hA := (mul_le_mul_of_nonneg_left ha' hz₀).trans (hK.trans (sub_le_sub_left ha' _))
    have hB := (mul_le_mul_of_nonneg_left hb' hz₀).trans (hK.trans (sub_le_sub_left hb' _))
    have hP := mul_le_mul hA hB (mul_nonneg hz₀ (by positivity))
      ((mul_nonneg hz₀ (by positivity : 0 ≤ (a : ℝ))).trans hA)
    calc
      _ = (((h : ℝ)-3)*a) * (((h : ℝ)-3)*b) := by ring
      _ ≤ _ := hP

end WindowCompare
