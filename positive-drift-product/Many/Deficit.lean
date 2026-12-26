module

-- Trimmed copy for the unequal-bias theorem: price structure and common-weight cover removed; `means` made public.
-- Adapted from EF.WeightedCharge and WeightedDeficit (Apache-2.0).
-- Retain the gain definition and loss accounting. New geometric majorants follow separately.
public import Many.Density
public import Many.Ratios

@[expose] public section

open Finset
noncomputable section
namespace ThreeWise.Weighted
variable {k n h : ℕ} {E : Family n} {q d B C : ℝ}

def gain (q : ℝ) (E : Family n) (k : ℕ) :=
  ∑ i ∈ range n, (count E (k+(i+1)):ℝ)*q^(k+(i+1))

end ThreeWise.Weighted
open Finset EMC
noncomputable section
namespace ThreeWise.Weighted
open EF (weight)
open EF.Weighted (rel rel_nn)
open General (others)
variable {n k r : ℕ} {E : Family n} {G : Fin r → Family n} {K : Fin r → ℕ}
variable {q w c : ℝ}

theorem top_le (hq : 0 < q) (n k : ℕ) : bin n k*q^k ≤ EF.S q n k := by
  unfold EF.S bin
  exact single_le_sum (f := fun j => (n.choose j:ℝ)*q^j) (fun _ _ => by positivity) (by simp)

theorem top_lower (hq : 0 < q) (h : k < n) {x : ℝ} (hx : 0 ≤ x)
    (he : (k:ℝ) ≤ x*((n:ℝ)-k)) :
    (1-x/q)*EF.S q n k ≤ bin n k*q^k := by
  induction k with
  | zero =>
    simp [EF.S,bin]
    positivity
  | succ k ih =>
    have hp : 0 < (n:ℝ)-(k+1:ℕ) := sub_pos.mpr (by exact_mod_cast h)
    have hh := downward h (show 1 ≤ k+1 by omega)
    rw [Nat.add_sub_cancel,pow_one] at hh
    have le : odds n (k+1) ≤ x := (div_le_iff₀ hp).mpr he
    have b := hh.trans (mul_le_mul_of_nonneg_left le (bin_pos h.le).le)
    have aux : bin n k*q^k ≤ (x/q)*(bin n (k+1)*q^(k+1)) := by
      rw [pow_succ,div_mul_eq_mul_div,le_div_iff₀ hq]
      linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ q^k*q by positivity)]
    have he' : (k:ℝ) ≤ x*((n:ℝ)-k) := by push_cast at he;linarith
    rw [EF.Weighted.S_succ]
    change (1-x/q)*(EF.S q n k+bin n (k+1)*q^(k+1)) ≤ _
    linarith only [ih (by omega) he',aux]

theorem loss (hq : 0 < q) (E : Family n) (hk : k ≤ n)
    (ht : w*EF.S q n k ≤ bin n k*q^k) :
    EF.weight q E ≤ EF.S q n k - w*EF.S q n k*missing E k + gain q E k := by
  have h0 := bin_pos hk
  have eq : bin n k * missing E k = bin n k - count E k := by
    change bin n k * (1 - (count E k:ℝ)/bin n k) = _
    rw [mul_sub,mul_one,mul_div_cancel₀ _ h0.ne']
  have hlow : ∑ i ∈ range k, (count E i:ℝ)*q^i ≤ ∑ i ∈ range k, bin n i*q^i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (count_le E i) (pow_nonneg hq.le _)
  have hs := EF.Weighted.layers q E (show n ≤ k+n by omega)
  rw [show k+n+1 = k+1+n by omega,sum_range_add,sum_range_succ] at hs
  have s : EF.S q n k = (∑ i ∈ range k, bin n i*q^i) + bin n k*q^k := sum_range_succ _ _
  have hgain : gain q E k = ∑ i ∈ range n, (count E (k+1+i):ℝ)*q^(k+1+i) := by
    simp [gain,add_assoc,add_comm 1]
  rw [hs,hgain]
  have h := mul_le_mul_of_nonneg_right ht (missing_nonneg E hk)
  rw [s] at h ⊢
  linarith only [h,hlow,congrArg (fun z => z*q^k) eq]

theorem means {α : Type} (T : Finset α) (f : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hp : 1 ≤ ∏ i ∈ T, f i) : (T.card:ℝ) ≤ ∑ i ∈ T, f i := by
  classical
  induction T using Finset.strongInductionOn generalizing f with
  | _ T ih =>
    by_cases all : ∀ i ∈ T, 1 ≤ f i
    · simpa using sum_le_sum all
    push Not at all
    obtain ⟨i,hi,hi'⟩ := all
    have ex : ∃ j ∈ T, 1 ≤ f j := by
      by_contra! hn
      have hpos (k) (hk : k ∈ T) : 0 < f k :=
        lt_of_le_of_ne (hf k) (Ne.symm (prod_ne_zero_iff.mp ((by norm_num : (0:ℝ) < 1).trans_le hp).ne' k hk))
      have hlt := prod_lt_prod₀ hpos (fun j hj => (hn j hj).le) ⟨i,hi,hn i hi⟩
      simp at hlt
      linarith
    obtain ⟨j,hj,hj'⟩ := ex
    have hji : j ≠ i := by rintro rfl; linarith
    let g := Function.update f j (f i*f j)
    have gj : g j = f i*f j := Function.update_self ..
    have gn (k) : 0 ≤ g k := by
      by_cases e : k = j
      · subst k;rw [gj];exact mul_nonneg (hf _) (hf _)
      simpa [g,e] using hf k
    have hmem := mem_erase.mpr ⟨hji,hj⟩
    have off (k) (hk : k ∈ (T.erase i).erase j) : g k = f k :=
      Function.update_of_ne (mem_erase.mp hk).1 _ _
    have hp' : 1 ≤ ∏ k ∈ T.erase i, g k := by
      rw [← mul_prod_erase _ g hmem,gj,prod_congr rfl off,mul_assoc,
        mul_prod_erase _ f hmem,mul_prod_erase _ f hi]
      exact hp
    have hh := ih _ (erase_ssubset hi) g gn hp'
    rw [← add_sum_erase _ g hmem,gj,sum_congr rfl off] at hh
    rw [← add_sum_erase _ f hi,← add_sum_erase _ f hmem,← card_erase_add_one hi,
      Nat.cast_add,Nat.cast_one]
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hi'.le) (sub_nonneg.mpr hj')]

end ThreeWise.Weighted
