module

public import Sumset.Witnesses

@[expose] public section

open Finset
open scoped Pointwise
namespace Sumsets.Packing
variable {k h q : ℕ}

def J (k : ℕ) : ℤ := 2^k * (k.factorial : ℤ)

lemma Jpos : 0 < J k := by
  have := Nat.factorial_pos k
  unfold J
  positivity

lemma choose_lower (hq : 2*k ≤ q) : (q:ℤ)^k ≤ J k * q.choose k := by
  have h₁ : (q + 1 - k)^k ≤ k.factorial * q.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial q k
  have h₂ : q^k ≤ 2^k * (q+1-k)^k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  unfold J
  rw [mul_assoc]
  exact_mod_cast h₂.trans (Nat.mul_le_mul_left _ h₁)

lemma Apos (hk : 4 ≤ k) : 0 < A k := by
  have := Cpos (k := k)
  have : 0 < k := by omega
  unfold A B
  positivity

lemma Epos (hk : 4 ≤ k) : 0 < E k := by
  have := Cpos (k := k)
  have : 0 < k := by omega
  unfold E B
  positivity

def cutoff (k : ℕ) : ℤ :=
  2*k + 2 + L k * (1+k.factorial) * E k + J k * (E k + A k)

theorem frequency (hk : 4 ≤ k) (hh : 2 ≤ h)
    (hq : cutoff k * (h:ℤ)^(2*k-4) < q) :
    ∀ ℓ < h, ∀ y ∉ (range h).image (P h k),
      sizeCount h k q y < sizeCount h k q (P h k ℓ) := by
  have hL := Lpos (k := k)
  have hE := Epos hk
  have hJ := Jpos (k := k)
  have hA := Apos hk
  have hc : 2*(k:ℤ)+2 ≤ cutoff k := by
    unfold cutoff
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hh' : 1 ≤ (h:ℤ) := by omega
  have ht : 1 ≤ (h:ℤ)^(2*k-4) := one_le_pow₀ hh'
  have h₀ := mul_le_mul hc ht (by omega) (by omega)
  have hkq : 2*k ≤ q := by omega
  have hq' : 2 ≤ q := by omega
  have h₂ : 2*(h:ℤ)^2 ≤ q :=
    (mul_le_mul (by omega : (2:ℤ) ≤ cutoff k)
      (pow_le_pow_right₀ hh' (by omega : 2 ≤ 2*k-4)) (by positivity) (by omega)).trans hq.le
  have h₃ : (h:ℤ) ≤ q := by nlinarith
  have hbad := multiple_incidence hk (by omega) h₂
  have hf := failures_upper hk (by omega : 0 < q) (by omega : h ≤ q)
  intro ℓ hℓ y hy
  by_contra! H
  have hx := H.trans (outside (by omega) (by omega) hy)
  have hx' := Int.ofNat_le.mpr hx
  by_cases hl : ℓ = 0
  · subst ℓ
    rw [show P h k 0 = M h k by simp [P,Mpred]] at hx'
    have heq := congrArg (Nat.cast : ℕ → ℤ) (partition h k q)
    rw [Nat.cast_add] at heq
    have hch := choose_lower hkq
    have hbe : ((bad h k q).card : ℤ) ≤ E k * (q:ℤ)^(k-1) * (h:ℤ)^(2*k-4) :=
      hbad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by omega : 1 ≤ (q:ℤ)) (by omega : k-2 ≤ k-1)) hE.le) (by positivity))
    have hfe := hf.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hh' (by omega : k-2 ≤ 2*k-4)) (by positivity))
    have hc' : J k * (E k + A k) ≤ cutoff k := by
      unfold cutoff
      exact le_add_of_nonneg_left (by positivity)
    have hlt := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_right hc' (by positivity)).trans_lt hq)
      (show (0:ℤ) < (q:ℤ)^(k-1) by positivity)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)] at hlt
    rw [← heq] at hch
    linarith only [hlt,hch,mul_le_mul_of_nonneg_left (add_le_add (hx'.trans hbe) hfe) hJ.le]
  · let s := h-ℓ+1
    have hs : 2 ≤ s := by unfold s; omega
    have hsh : s ≤ h := by unfold s; omega
    rw [show P h k ℓ = M h k - M (h-s) k by
      simpa only [show h-s+1 = ℓ by unfold s; omega] using P_eq_of_weight h k s] at hx'
    have hc' : L k * (1+k.factorial) * E k ≤ cutoff k := by
      unfold cutoff
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hlt := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_right hc' (by positivity)).trans_lt hq)
      (show (0:ℤ) < (q:ℤ)^(k-2) by positivity)
    rw [← pow_succ',show k-2+1 = k-1 by omega] at hlt
    have hu := mul_le_mul_of_nonneg_left (add_le_add hbad
      (mul_le_mul_of_nonneg_left (hx'.trans hbad) (Int.natCast_nonneg k.factorial))) hL.le
    linarith only [lower_at_weight hk hq' hs hsh,hu,hlt]

theorem gap_pattern_improved (hk : 4 ≤ k) :
    ∃ c : ℕ, 0 < c ∧ ∀ h q : ℕ, 2 ≤ h → c*h^(2*k-4) < q →
      ((range h).image (P h k)).card = h ∧
      ∀ ℓ < h, ∀ y ∉ (range h).image (P h k),
        sizeCount h k q y < sizeCount h k q (P h k ℓ) := by
  refine ⟨(cutoff k).toNat+1, by omega,fun h q hh hq => ⟨?_,frequency hk hh ?_⟩⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    rcases lt_trichotomy i j with hij|hij|hij
    · exact ((P_strictAnti h k (by omega) hij (by omega)).ne he.symm).elim
    · exact hij
    · exact ((P_strictAnti h k (by omega) hij (by omega)).ne he).elim
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show cutoff k ≤ ((cutoff k).toNat+1:ℕ) by omega) (by positivity)) (by exact_mod_cast hq)

def threshold (k : ℕ) : ℤ := 2 + 2 * D k * E k
def cost (k : ℕ) : ℤ := 2 * D k * k.factorial

lemma threshold_ge (hk : 4 ≤ k) : 2 ≤ threshold k := by
  have := Dpos hk
  have := Epos hk
  unfold threshold
  exact le_add_of_nonneg_right (by positivity)

lemma cost_pos (hk : 4 ≤ k) : 0 < cost k := by
  have := Dpos hk
  have := Nat.factorial_pos k
  unfold cost
  positivity

theorem failures_lower (hk : 4 ≤ k) (hh : k ≤ h) (hq : threshold k * (h:ℤ)^(k-2) ≤ q) :
    (q:ℤ)^(k-1) * (h:ℤ)^(k-2) ≤ cost k * failures h k q := by
  have hg := threshold_ge hk
  have h₂ : 2 * (h:ℤ)^2 ≤ q := (mul_le_mul hg
    (pow_le_pow_right₀ (by omega : 1 ≤ (h:ℤ)) (by omega : 2 ≤ k-2))
    (by positivity) (by omega)).trans hq
  have hq' : 2 ≤ q := by nlinarith [show (4:ℤ) ≤ h by omega]
  have hD := Dpos hk
  have hbad := multiple_incidence hk (by omega) h₂
  have H := transfer (q := q) (h := h) (by omega) (heavy h k) (fun _ hd => mem_filter.mp hd)
    (fun X => (h • X).card ≠ M h k)
    (fun d hd x hz _ => (fail_iff (by omega : 1 ≤ k) x).mpr ⟨d,(mem_filter.mp hd).1,hz⟩)
  have hi := Int.ofNat_le.mpr H
  rw [Nat.cast_add,Nat.cast_mul] at hi
  have hl := (heavy_lower hk hq' hh).trans (mul_le_mul_of_nonneg_left hi hD.le)
  have he : 2 * D k * E k * (h:ℤ)^(k-2) ≤ q :=
    (mul_le_mul_of_nonneg_right (show 2 * D k * E k ≤ threshold k by unfold threshold; omega)
      (by positivity)).trans hq
  have hh' := mul_le_mul_of_nonneg_right he
    (show (0:ℤ) ≤ (q:ℤ)^(k-2)*(h:ℤ)^(k-2) by positivity)
  rw [show 2*k-4 = (k-2)+(k-2) by omega,pow_add] at hbad
  rw [← mul_assoc (q:ℤ),← pow_succ',show k-2+1 = k-1 by omega] at hh'
  unfold cost failures
  linarith only [hl,hh',mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2*D k by positivity)]

end Sumsets.Packing
