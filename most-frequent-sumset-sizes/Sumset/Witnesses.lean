module

public import Sumset.Transfer

@[expose] public section

open Finset
open scoped Pointwise

namespace Sumsets.Packing

variable {k h q s : ℕ}

/-- Distinct primitive witnesses at one weight, including both endpoints i=0,s-1. -/
private def witness (m s i : ℕ) : Row (m+4) :=
  Fin.cons 1 (Fin.cons ((s:ℤ)-1) (Fin.cons (-(i:ℤ)) (Fin.cons ((i:ℤ)-s) (fun _ => 0))))

private lemma witnesses (hk : 4 ≤ k) (hs : 2 ≤ s) (hsh : s ≤ h) :
    ∃ T : Finset (Row k), T.card = s ∧
      ∀ d ∈ T, d ∈ coeffVectors h k ∧ weight d = s := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+4 := ⟨k-4,by omega⟩
  refine ⟨(range s).image (witness m s),?_,?_⟩
  · rw [card_image_of_injective,card_range]
    intro i j hij
    have H := congrFun hij (Fin.succ (Fin.succ (0 : Fin (m+2))))
    simp only [witness,Fin.cons_succ,Fin.cons_zero] at H
    omega
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hi' := mem_range.mp hi
    have hw : weight (witness m s i) = s := by
      simp [weight,witness,Fin.sum_univ_succ]
      omega
    have h₀ : witness m s i 0 = 1 := by simp [witness]
    refine ⟨mem_coeffVectors.mpr ⟨?_,?_,hw.le.trans hsh,gcd_eq_one_of_entry h₀,
      ⟨0,by rw [h₀]; decide,fun j hj => (Fin.not_lt_zero j hj).elim⟩⟩,hw⟩
    · intro e
      rw [e] at h₀
      simp at h₀
    · simp [witness,Fin.sum_univ_succ]
      ring

theorem lower_at_weight (hk : 4 ≤ k) (hq : 2 ≤ q) (hs : 2 ≤ s) (hsh : s ≤ h) :
    (q:ℤ)^(k-1) ≤ L k * ((bad h k q).card + (k.factorial:ℤ) *
      sizeCount h k q (M h k - M (h-s) k)) := by
  obtain ⟨T,hT,hd⟩ := witnesses hk hs hsh
  have hc := transfer (q := q) (h := h) (by omega) T
    (fun d hm => ⟨(hd d hm).1,hs.trans (hd d hm).2.ge⟩)
    (fun X => (h • X).card = M h k - M (h-s) k) (by
      intro d hm x hz hu
      rw [card_nsmul_image,gap_size_lemma (by omega : 1 ≤ k) x (hd d hm).1 hz hu,(hd d hm).2])
  have hi := Int.ofNat_le.mpr hc
  rw [Nat.cast_add,Nat.cast_mul] at hi
  apply le_trans _ (mul_le_mul_of_nonneg_left hi Lpos.le)
  rw [inc_card,mul_sum]
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < s by omega)
  rw [mul_sum]
  conv_lhs => rw [← hT,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hm
  have hu := short_of_coeff (hd d hm).1
  have hw := (hd d hm).2
  have hds : short s d := by
    refine ⟨hu.1,rad_le _ (by positivity) (fun i => ?_),hu.2.2⟩
    have := le_weight d i
    have := neg_le_weight hu.2.2 i
    rw [abs_le]
    omega
  exact (zeros_lower (by omega) hq (by omega) hds).trans (le_of_eq (by ring))

/-- All admissible rows of weight at least two. -/
def heavy (h k : ℕ) := (coeffVectors h k).filter fun d => 2 ≤ weight d

private def balance (x : Row k) : Row (k+1) := Fin.cons (-(∑ i, x i)) x

private lemma balanced {m : ℕ} (hk : 3 ≤ k) (hm : k*m ≤ h) {x : Row k} (hx : x ∈ tuples m k) :
    ∃ d ∈ heavy h (k+1), ∃ a ∈ coeffs h d, balance x = a • d := by
  have hx' (i) := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have hs : ∑ i, balance x i = 0 := by simp [balance, Fin.sum_univ_succ]
  have hw : weight (balance x) ≤ h := by
    have hp : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => (show 0 ≤ x i by have := hx' i; omega)
    simp only [weight,balance,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Int.toNat_of_nonpos (neg_nonpos.mpr hp),zero_add]
    have H : ∑ i, (x i).toNat ≤ ∑ _ : Fin k, m := sum_le_sum fun i _ => by
      have := hx' i
      omega
    simpa using H.trans (by simpa using hm : (∑ _ : Fin k, m) ≤ h)
  have hn : balance x ≠ 0 := by
    intro e
    let i : Fin k := ⟨0,by omega⟩
    have := congrFun e i.succ
    simp [balance] at this
    have := hx' i
    omega
  obtain ⟨d,hd,a,ha,he⟩ := exists_coeffVector_of hn hs hw
  have hd' := mem_coeffVectors.mpr hd
  have H := short_of_coeff hd'
  have h2 : 2 ≤ weight d := by
    have hl : ∑ _ : Fin k, (1:ℕ) ≤ ∑ i : Fin k, ((d i.succ).toNat + (-d i.succ).toNat) := by
      apply sum_le_sum
      intro i _
      have h' := congrFun he i.succ
      simp [balance] at h'
      have hi : d i.succ ≠ 0 := by
        intro hi
        rw [hi,mul_zero] at h'
        have := hx' i
        omega
      omega
    have hw' := weight_neg_eq hd.2.1
    simp only [weight,Fin.sum_univ_succ,Pi.neg_apply] at hw' ⊢
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hl
    omega
  refine ⟨d,mem_filter.mpr ⟨hd',h2⟩,a,?_,he⟩
  obtain ⟨i,hi⟩ := pivot d H.1
  have hl := le_weight (balance x) i
  have hr := neg_le_weight hs i
  have hz : |balance x i| ≤ h := abs_le.mpr (by omega)
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,hi] at hz
  rw [coeffs,mem_Icc,← abs_le,Int.le_ediv_iff_mul_le H.1]
  omega

def D (k : ℕ) : ℤ := (2*(k:ℤ))^(k-1) * 9 * L k

lemma Dpos (hk : 4 ≤ k) : 0 < D k := by
  have : 0 < k := by omega
  have := Lpos (k := k)
  unfold D
  positivity

/- Count all positive rows, charging at most 9h/radius(d) multiples to each
primitive direction. The single-row lower bound absorbs exactly this factor. -/
theorem heavy_lower (hk : 4 ≤ k) (hq : 2 ≤ q) (hh : k ≤ h) :
    (q:ℤ)^(k-1) * (h:ℤ)^(k-2) ≤ D k * (inc q (heavy h k)).card := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  let m := h/l
  have hl : 0 < l := by omega
  have hm : l*m ≤ h := Nat.mul_div_le _ _
  let S := heavy h (l+1)
  have hcover : (tuples m l).image balance ⊆
      S.biUnion fun d => (coeffs h d).image fun a => a • d := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨d,hd,a,ha,he⟩ := balanced (by omega) hm hx
    exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨a,ha,he.symm⟩⟩
  have hinj : Function.Injective (balance (k := l)) := by
    intro x y hxy
    funext i
    simpa [balance] using congrFun hxy i.succ
  have hcnt : (tuples m l).card ≤ ∑ d ∈ S, (coeffs h d).card := by
    rw [← card_image_of_injective _ hinj]
    exact (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have hi := Int.ofNat_le.mpr hcnt
  rw [tuples_card,Nat.cast_sum] at hi
  have hz : (q:ℤ)^l * (m:ℤ)^l ≤ 9 * (h:ℤ) * L (l+1) * (inc q S).card := by
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (q:ℤ)^l)).trans ?_
    rw [inc_card,mul_sum,mul_sum]
    apply sum_le_sum
    intro d hd
    have hu := short_of_coeff (mem_filter.mp hd).1
    obtain ⟨r,hr⟩ : ∃ r : ℕ, radius d = r := ⟨(radius d).toNat,by have := hu.1; omega⟩
    have hd' : short r d := ⟨hu.1,hr.le,hu.2.2⟩
    have hs := zeros_lower (by omega : 1 ≤ l+1) hq (by have := hu.1; omega) hd'
    rw [← hr,Nat.add_sub_cancel] at hs
    apply (mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg (coeffs h d).card)).trans
    have H := mul_le_mul_of_nonneg_right (coeffs_card hu)
      (mul_nonneg (Lpos (k := l+1)).le (Int.natCast_nonneg (zeros q d).card))
    convert H using 1 <;> ring
  have hmh : h ≤ 2*(l+1)*m := by
    have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hl).mpr (by omega)
    have hm2 : h < l*(m+1) := Nat.lt_mul_div_succ _ hl
    nlinarith
  have hmh' : (h:ℤ) ≤ 2*((l+1:ℕ):ℤ)*m := by exact_mod_cast hmh
  unfold D
  rw [Nat.add_sub_cancel]
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < h by omega)
  rw [mul_assoc,← pow_succ,show l+1-2+1 = l by omega]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmh' l)
    (show 0 ≤ (q:ℤ)^l by positivity)).trans
  rw [mul_pow]
  have H := mul_le_mul_of_nonneg_left hz (show 0 ≤ (2*((l+1:ℕ):ℤ))^l by positivity)
  unfold S at H
  convert H using 1 <;> ring

end Sumsets.Packing
