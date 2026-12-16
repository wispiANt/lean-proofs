module

public import Width.Log

@[expose] public section

noncomputable section
open Real Finset FT
namespace Width
variable {ι : Type} {q N a P L : ℝ} {d : ℕ}

def mass (q : ℝ) (d : ℕ) (N x : ℝ) := B q d x / B q d N

lemma mass_pos (hq : 1 < q) (hn : ↑d ≤ N) {x : ℝ} (hx : ↑d ≤ x) :
    0 < mass q d N x := div_pos (pos hq hx) (pos hq hn)

lemma mass_mono (hq : 1 < q) (hd : 0 < d) (hn : ↑d ≤ N) {x y : ℝ} (hx : ↑d ≤ x)
    (h : x < y) : mass q d N x < mass q d N y :=
  div_lt_div_of_pos_right (mono hq hd hx h) (pos hq hn)

lemma mass_chord (hq : 1 < q) (hn : ↑d ≤ N) {x y z : ℝ} (hx : ↑d ≤ x)
    (hy : x ≤ y) (hz : y ≤ z) :
    (z-y)*log (mass q d N x) + (y-x)*log (mass q d N z) ≤
      (z-x)*log (mass q d N y) := by
  unfold mass
  rw [log_div (pos hq hx).ne' (pos hq hn).ne',
      log_div (pos hq ((hx.trans hy).trans hz)).ne' (pos hq hn).ne',
      log_div (pos hq (hx.trans hy)).ne' (pos hq hn).ne']
  exact chord_ratio hq hx hy hz _

/-- All hypotheses about the original widths used in the scalar proof.
The pivot has width x and the remaining slots are indexed by I. -/
structure Data (I : Finset ι) (q : ℝ) (d : ℕ) (N x : ℝ) (w : ι → ℝ) : Prop where
  hq : 1 < q
  hd : 0 < d
  hm : 2 ≤ I.card
  lo : ↑d ≤ N - (I.card+1 : ℝ)
  hx : ↑d ≤ x
  small : x < N-1
  least : ∀ i ∈ I, x ≤ w i
  high : ∀ i ∈ I, w i ≤ N
  sum : N-1-x ≤ ∑ i ∈ I, (w i-(N-1))

namespace Data
variable {I : Finset ι} {x : ℝ} {w : ι → ℝ} (H : Data I q d N x w)
local notation "m" => (I.card : ℝ)
local notation "D" => mass q d N
include H

lemma low : N-(m+1) ≤ x := by
  have h := H.sum.trans (sum_le_sum (g := fun _ => (1:ℝ))
    (fun i hi => by linarith [H.high i hi]))
  rw [sum_const,nsmul_eq_mul] at h
  linarith

lemma top : D N = 1 := div_self (pos H.hq (H.hx.trans (by linarith [H.small]))).ne'

lemma long :
    log (D (N-(m+1))) ≤ log (D x) + ∑ i ∈ I, log (D (w i)) := by
  have hn : ↑d ≤ N := by linarith [H.hx,H.small]
  have hn' : 0 < m+1 := by positivity
  let p := log (D (N-(m+1)))
  have hp : p ≤ 0 := log_nonpos (mass_pos H.hq hn H.lo).le
    ((mass_mono H.hq H.hd hn H.lo (by linarith : N-(m+1) < N)).le.trans_eq H.top)
  have h (u : ℝ) (hu : N-(m+1) ≤ u) (hu' : u ≤ N) :
      (1-(u-(N-1)))*p ≤ (m+1)*log (D u) := by
    have t := mass_chord H.hq hn H.lo hu hu'
    rw [H.top,log_one] at t
    unfold p
    linarith only [t]
  have hh := sum_le_sum (s := I) (fun i hi =>
    h (w i) (H.low.trans (H.least i hi)) (H.high i hi))
  rw [← sum_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hn'
  change (m+1)*p ≤ _
  linarith only [hh,h x H.low (by linarith [H.small]),
    mul_le_mul_of_nonpos_right H.sum hp]

lemma short {c θ : ℝ} (hc : ↑d ≤ c) (hc' : c < N-1) (hcx : c ≤ x)
    (ht : 0 < θ) (ht' : θ < 1)
    (hs : (m-θ)*(log (D (N-1))-log (D c)) ≤ m*(N-1-c)*(-log (D (N-1)))) :
    (1-θ)*(log (D (N-1))-log (D x)) ≤
      ∑ i ∈ I, (log (D (w i))-log (D (N-1))) := by
  have hn : ↑d ≤ N := by linarith [H.hx,H.small]
  have hm : (2:ℝ) ≤ m := by exact_mod_cast H.hm
  let A := log (D (N-1))
  let X := log (D x)
  have hA : A ≤ 0 := log_nonpos (mass_pos H.hq hn (by linarith [H.hx,H.small])).le
    ((mass_mono H.hq H.hd hn (show ↑d ≤ N-1 by linarith [H.hx,H.small])
      (by linarith : N-1 < N)).le.trans_eq H.top)
  have hX : X < A := log_lt_log (mass_pos H.hq hn H.hx)
    (mass_mono H.hq H.hd hn H.hx H.small)
  have neg (u : ℝ) (hu : x ≤ u) (hu' : u ≤ N-1) :
      (m-θ)*(log (D u)-A) ≥ m*(u-(N-1))*(-A) := by
    have hh := mass_chord H.hq hn hc (hcx.trans hu) hu'
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hc')
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ m-θ by linarith),
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu')]
  have nn (i) (hi : i ∈ I) :
      m*((w i-(N-1))*(-A)) + (if w i < N-1 then θ*(X-A) else 0) ≤
        m*(log (D (w i))-A) := by
    split
    next h =>
      have hx : X ≤ log (D (w i)) := by
        rcases (H.least i hi).eq_or_lt with e|e
        · rw [← e]
        · exact (log_lt_log (mass_pos H.hq hn H.hx) (mass_mono H.hq H.hd hn H.hx e)).le
      linarith only [neg _ (H.least i hi) h.le,mul_le_mul_of_nonneg_left hx ht.le]
    next h =>
      have hh := mass_chord H.hq hn (H.hx.trans H.small.le) (le_of_not_gt h) (H.high i hi)
      rw [H.top,log_one] at hh
      unfold A
      linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ m)]
  have he : ∃ i ∈ I, N-1 ≤ w i := by
    by_contra! h
    have hh := H.sum.trans (sum_nonpos fun i hi => sub_nonpos.mpr (h i hi).le)
    linarith [H.small]
  obtain ⟨i,hi,hw⟩ := he
  have hcard : ((I.filter fun j => w j < N-1).card:ℝ) ≤ m-1 := by
    have hh := card_lt_card (show (I.filter fun j => w j < N-1) ⊂ I from
      ⟨filter_subset _ _,fun h => (not_lt.mpr hw) (mem_filter.mp (h hi)).2⟩)
    have : ((I.filter fun j => w j < N-1).card:ℝ)+1 ≤ m := by exact_mod_cast hh
    linarith
  have hh := sum_le_sum nn
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum] at hh
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
  change m*((1-θ)*(A-X)) ≤ m*∑ i ∈ I, (log (D (w i))-A)
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right H.sum (neg_nonneg.mpr hA)) (by linarith : 0 ≤ m)
  have h2 := mul_le_mul_of_nonpos_right hcard
    (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hX.le))
  have h3 : (m-θ)*(X-A) ≥ m*(x-(N-1))*(-A) := neg x le_rfl H.small.le
  linarith only [hh,h1,h2,h3]

end Data
end Width
