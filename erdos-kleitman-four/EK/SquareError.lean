module

public import EK.SquareVariance
public import EK.CountingCore

@[expose] public section


open Finset EMC Equiv EK.Counting
noncomputable section
namespace EK.Square

def quartic (u f z : ℝ) := (z^2+u*z+f)^2

/-- Value and derivative matching at -r give an exact quadratic remainder. -/
theorem majorant {a b r u f h l : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hv : a*r^2-b*r = l+h*(r^2-u*r+f)^2)
    (hd : b-2*a*r = 2*h*(r^2-u*r+f)*(u-2*r))
    (hp : h*r^2*(u-r)^2 ≤ h*f^2+l) (z : ℝ) :
    a*z^2+b*z ≤ l+h*quartic u f z := by
  have e : r^2*(l+h*quartic u f z-(a*z^2+b*z)) =
      (z+r)^2 * (h*r^2*(z+u-r)^2 + (h*f^2+l-h*r^2*(u-r)^2)) := by
    unfold quartic
    linear_combination (z^2+2*r*z)*hv + (r*z^2+r^2*z)*hd
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hr)
  rw [e]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (by positivity) (sub_nonneg.mpr hp))

namespace Params
variable (p : Params)

def z₂ (k : ℝ) := p.A₂*(1/9-V k*(1/(k+1)+1/(3*k)))
def z₁ := -p.A₁/3

lemma split_correction (k x y w z : ℝ) (hz : x+y+w = -z) :
    p.correction x+p.correction y+p.correction w =
    3*(p.A₀+(p.z₂ k*z^2+p.z₁*z))+
    p.A₂*((x+z/3)^2+penalty k z + ((y+z/3)^2+penalty k z) +
      ((w+z/3)^2+penalty k z)) := by
  unfold correction z₂ z₁ penalty
  linear_combination (p.A₁-2*p.A₂*z/3)*hz

end Params

variable {k : ℕ} {F : Family k} {A B C D : Block k}

lemma rem_lin (c : Point k → ℝ) (hc : ∑ i, c i = 0)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    lin c A+lin c B+lin c C = -lin c (rem A B C) := by
  unfold lin rem
  rw [← sum_union ab, ← sum_union (disjoint_union_left.mpr ⟨ac,bc⟩)]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm, sum_sdiff (subset_univ _)]; exact hc)

def paid (F : Family k) (c : Point k → ℝ) (D X : Block k) :=
  ind (univ \ F) D * cost k c D X

lemma paid_avg (hk : 0 < k) (F : Family k) (c : Point k → ℝ) (hc : ∑ i, c i = 0)
    (hd : D.card = k+1) (ha : A.card = k) (da : Disjoint D A) :
    avg univ (fun σ : Perm (Point k) => paid F c (act σ D) (act σ A)) ≤
      (V k * ∑ i, c i^2) * avg (layer (k+1) univ) (ind (univ \ F)) := by
  rw [avg2 hd ha da (paid F c), ← avg_mul_left]
  apply avg_mono
  intro X hx
  have h := cost_bound hk (by simp [Point]) c hc (mem_powersetCard.mp hx).2
  unfold paid
  rw [avg_mul_left, mul_comm (ind _ _)]
  apply mul_le_mul_of_nonneg_right h
  unfold ind
  split <;> norm_num

def weighted (F : Family k) (p : Params) (c : Point k → ℝ) (A B C : Block k) :=
  tri F A B C * p.correction (lin c A)

lemma point_error (hk : 0 < k) (hf : NoFour F) (p : Params) (hp : p.Valid)
    (c : Point k → ℝ) (hc : ∑ i, c i = 0)
    (ca : A.card = k) (cb : B.card = k) (cc : C.card = k)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    {g : ℝ → ℝ} {l : ℝ} (hg : ∀ z, 0 ≤ g z)
    (hmaj : ∀ z, p.z₂ k*z^2+p.z₁*z ≤ l+g z) :
    weighted F p c A B C + weighted F p c B C A + weighted F p c C A B ≤
      3*((p.A₀+l)*tri F A B C + g (lin c (rem A B C))) +
      p.A₂*(paid F c (rem A B C) A + paid F c (rem A B C) B + paid F c (rem A B C) C) := by
  let D := rem A B C
  have aux : tri F A B C = 0 ∨ (tri F A B C = 1 ∧ ind (univ \ F) D = 1) := by
    by_cases h : A ∈ F ∧ B ∈ F ∧ C ∈ F
    · obtain ⟨ha,hb,hc⟩ := h
      have hd : D ∉ F := bad_rem hf ha hb hc (ca.symm ▸ hk) (cb.symm ▸ hk) (cc.symm ▸ hk)
        ab ac bc
      simp [tri, pair, ind, ha,hb,hc,hd]
    · left
      unfold tri pair ind
      split_ifs <;> first | simp; done | tauto
  have rot (X Y Z : Block k) : tri F Y Z X = tri F X Y Z := by unfold tri pair; ring
  unfold weighted
  rw [rot A B C, rot B C A, rot A B C]
  have hn := p.A₂_nonneg hp
  rcases aux with h | ⟨h,hd⟩
  · have n (X : Block k) : 0 ≤ paid F c (rem A B C) X := by
      apply mul_nonneg
      · unfold ind; split <;> norm_num
      · exact add_nonneg (sq_nonneg _) (penalty_nonneg hk _)
    simp only [h, zero_mul, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg (by norm_num) (hg _))
      (mul_nonneg hn (add_nonneg (add_nonneg (n _) (n _)) (n _)))
  · change ind (univ \ F) (rem A B C) = 1 at hd
    simp only [h, one_mul, mul_one, paid, hd]
    rw [p.split_correction k _ _ _ _ (rem_lin c hc ab ac bc)]
    unfold cost
    linarith only [hmaj (lin c (rem A B C))]

lemma three_avg (f : Block k → Block k → Block k → ℝ)
    (ca : A.card = k) (cb : B.card = k) (cc : C.card = k)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    avg univ (fun σ : Perm (Point k) => f (act σ A) (act σ B) (act σ C)) = three f :=
  avg3 ca cb cc ab ac bc f

set_option maxHeartbeats 500000 in
theorem error_avg (hk : 0 < k) (hf : NoFour F) (p : Params) (hp : p.Valid)
    (c : Point k → ℝ) (hc : ∑ i, c i = 0)
    {g : ℝ → ℝ} {l : ℝ} (hg : ∀ z, 0 ≤ g z)
    (hmaj : ∀ z, p.z₂ k*z^2+p.z₁*z ≤ l+g z) :
    three (weighted F p c) ≤
    (p.A₀+l)*three (tri F) + p.A₂*V k*(∑ i, c i^2)*avg (layer (k+1) univ) (ind (univ \ F)) +
    avg (layer (k+1) univ) (fun X => g (lin c X)) := by
  obtain ⟨A,B,C,D,r⟩ := rows k
  have hr : (rem A B C).card = k+1 := by
    rw [rem_card r.ab r.ac r.bc,r.ca,r.cb,r.cc]
    omega
  have hd : Disjoint (A ∪ B ∪ C) (rem A B C) := disjoint_sdiff
  simp only [disjoint_union_left] at hd
  have ha := paid_avg hk F c hc hr r.ca hd.1.1.symm
  have hb := paid_avg hk F c hc hr r.cb hd.1.2.symm
  have ht := paid_avg hk F c hc hr r.cc hd.2.symm
  have e := avg_mono (A := univ) (fun (σ : Perm (Point k)) _ =>
    point_error hk hf p hp c hc (r.act σ).ca (r.act σ).cb (r.act σ).cc
      (r.act σ).ab (r.act σ).ac (r.act σ).bc hg hmaj)
  simp only [← act_rem, avg_add, avg_mul_left] at e
  rw [three_avg _ r.ca r.cb r.cc r.ab r.ac r.bc,
    three_avg _ r.cb r.cc r.ca r.bc r.ab.symm r.ac.symm,
    three_avg _ r.cc r.ca r.cb r.ac.symm r.bc.symm r.ab,
    three_avg _ r.ca r.cb r.cc r.ab r.ac r.bc, avg1 hr (fun X => g (lin c X))] at e
  have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) ht) (p.A₂_nonneg hp)
  linarith only [h,e]

end EK.Square
