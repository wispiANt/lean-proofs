module
public import Loom.Pairs
public import Loom.Exact
public import Loom.Covers
import Loom.Moments
@[expose] public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {m r : ℕ}
  {H : Fin m → Family V} {w : Fin m → Finset V → ℝ}
noncomputable def fact (H : Family V) (w : Finset V → ℝ) (e : Finset V) :=
  ∑ g ∈ H, w g * ((e ∩ g).card : ℝ) * (((e ∩ g).card : ℝ)-1)
noncomputable def delta (r : ℕ) : ℝ := (r : ℝ) - threshold r

structure Data (r : ℕ) (H : Fin m → Family V) (w : Fin m → Finset V → ℝ) : Prop where
  hs : System r H
  pos : ∀ i, ∀ e ∈ H i, 0 < w i e
  cap : ∀ i v, load (H i) (w i) v ≤ 1
  mass : ∀ i, ∑ e ∈ H i, w i e = threshold r

namespace Data
variable (d : Data r H w)
include d
theorem dn (i : Fin m) (e : Finset V) : 0 ≤ edgeDefect H w i e :=
  sum_nonneg fun v _ => sub_nonneg.mpr (d.cap i v)

theorem cross_sum {i j} (_ij : i ≠ j) {e} (he : e ∈ H i) :
    ∑ g ∈ H j, w j g * (((e ∩ g).card : ℝ)-1) = delta r - edgeDefect H w j e := by
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, ← load_sum, d.mass, edgeDefect, sum_sub_distrib, sum_const,
    nsmul_eq_mul, d.hs.1 i e he, delta]
  ring

theorem opposite {i j} (ij : i ≠ j) {e} (he : e ∈ H i) (k : ℝ)
    (hk : ∀ g ∈ H j, ((e ∩ g).card : ℝ) ≤ k) :
    fact (H j) (w j) e ≤ k*(delta r - edgeDefect H w j e) := by
  rw [← d.cross_sum ij he, mul_sum]
  refine sum_le_sum fun g hg => ?_
  have one : (1 : ℝ) ≤ (e ∩ g).card := by exact_mod_cast card_pos.mpr (d.hs.2 i j ij e he g hg)
  linarith only [mul_le_mul_of_nonneg_right (hk g hg)
    (mul_nonneg (d.pos j g hg).le (sub_nonneg.mpr one))]

theorem own {i j} (ij : i ≠ j) {e f} (he : e ∈ H i) (hf : f ∈ H j)
    (hr : 2 ≤ r) :
    fact (H i) (w i) e ≤ ((r : ℝ)-1)*
      (delta r + r - (e ∩ f).card - edgeDefect H w i e + w i e) := by
  let u := e ∪ f
  have re := d.hs.1 i e he
  have rf := d.hs.1 j f hf
  have rn : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have aux (g) (hg : g ∈ H i) :
      w i g * ((e ∩ g).card : ℝ) * (((e ∩ g).card : ℝ)-1) ≤
        ((r : ℝ)-1)*(w i g * ((u ∩ g).card : ℝ) - w i g + if g = e then w i g else 0) := by
    have hu : (1 : ℝ) ≤ (u ∩ g).card := by
      exact_mod_cast card_pos.mpr ((d.hs.2 j i ij.symm f hf g hg).mono
        (inter_subset_inter_right subset_union_right))
    have hw := d.pos i g hg
    have leu : ((e ∩ g).card : ℝ) ≤ (u ∩ g).card := by
      exact_mod_cast card_le_card (inter_subset_inter_right subset_union_left)
    by_cases ge : g = e
    · subst g
      simp only [inter_self, re, ite_true] at leu ⊢
      linarith only [mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr leu))
        (show 0 ≤ (r : ℝ)-1 by linarith)]
    rw [ite_eq_right ge]
    have lt : (e ∩ g).card < r := by
      by_contra! h
      exact ge ((eq_of_subset_of_card_le inter_subset_right (by rw [d.hs.1 i g hg]; exact h)).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by rw [re]; exact h)))
    have le : ((e ∩ g).card : ℝ)+1 ≤ r := by exact_mod_cast lt
    have h1 := mul_nonneg (show (0 : ℝ) ≤ (e ∩ g).card by positivity) (sub_nonneg.mpr leu)
    have h2 := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hu)
    linarith only [mul_nonneg hw.le h1,mul_nonneg hw.le h2]
  have h := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← load_sum, d.mass,
    sum_ite_eq', ite_eq_left he] at h
  have hd : edgeDefect H w i e ≤ edgeDefect H w i u :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun v _ _ => sub_nonneg.mpr (d.cap i v))
  unfold edgeDefect at hd
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,re] at hd
  have card : (u.card : ℝ) + (e ∩ f).card = (r : ℝ)+r := by
    exact_mod_cast (show u.card + (e ∩ f).card = r+r by rw [card_union_add_card_inter,re,rf])
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [edgeDefect, sum_sub_distrib, sum_const, nsmul_eq_mul,re,delta]
  linarith
end Data
end Loom
