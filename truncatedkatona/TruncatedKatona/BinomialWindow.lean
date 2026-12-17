module
public import TruncatedKatona.BinomialCount
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Finset Real TruncatedKatona
namespace KatonaLower

private theorem block (x w : ℝ) (hx : 0 ≤ x) (hw : 2 ≤ w) :
    ∃ I : Finset ℕ, w/2 ≤ I.card ∧ ∀ i ∈ I, x ≤ i ∧ (i:ℝ) ≤ x+w := by
  refine ⟨Ico ⌈x⌉₊ (⌈x⌉₊ + ⌊w⌋₊), ?_, ?_⟩
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    linarith [Nat.lt_floor_add_one w]
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  have H : (i:ℝ) + 1 ≤ (⌈x⌉₊ : ℝ) + (⌊w⌋₊ : ℝ) :=
    by exact_mod_cast (show i+1 ≤ ⌈x⌉₊ + ⌊w⌋₊ from h₂)
  exact ⟨(Nat.le_ceil x).trans (by exact_mod_cast h₁),
    by linarith [Nat.ceil_lt_add_one hx, Nat.floor_le (show 0 ≤ w by linarith)]⟩

private theorem local_bound {h i : ℕ} {B : ℝ} (hp : 0 < (h:ℝ)-i)
    (hl : (h:ℝ)/2 ≤ i) (hb : ((i:ℝ)-h/2)^2 ≤ B*(h-(i:ℝ))) :
    exp (-B) / (2*√h) ≤ atom h i := by
  have hi : i < h := by exact_mod_cast (sub_pos.mp hp)
  refine le_trans ?_ (atom_lower h i (by omega) hl hi)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [exp_le_exp, neg_div, neg_le_neg_iff]
  exact (div_le_iff₀ hp).mpr hb

private theorem inner_bound {m i : ℕ} (hm : 8 ≤ √m)
    (hi : (m:ℝ)/2-2*√m ≤ i) (hi' : (i:ℝ) ≤ m/2-√m) :
    exp (-16) / (2*√m) ≤ atom m i := by
  have hsq := sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have hsm : 8*√m ≤ m := by nlinarith
  have him : i ≤ m := by exact_mod_cast (show (i:ℝ) ≤ m by linarith)
  rw [← atom_symm m i him]
  apply local_bound
  · rw [Nat.cast_sub him]; linarith
  · rw [Nat.cast_sub him]; linarith
  · rw [Nat.cast_sub him]
    have hh : ((m:ℝ)-i-m/2)^2 ≤ (2*√m)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith

private theorem outer_bound {n h j : ℕ} {w d B : ℝ} (hn : h ≤ n)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hp : 0 < (h:ℝ)/2-d-4*w)
    (hcost : (d+4*w)^2 ≤ B*((h:ℝ)/2-d-4*w))
    (hj : (h:ℝ)/2+d+3*w ≤ j) (hj' : (j:ℝ) ≤ h/2+d+4*w) :
    exp (-B) / (2*√n) ≤ atom h j := by
  have hh : 0 < (h:ℝ) := by linarith
  refine le_trans (div_le_div_of_nonneg_left (exp_pos (-B)).le
    (show 0 < 2*√h by positivity) (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (show (h:ℝ) ≤ n by exact_mod_cast hn)) (by norm_num))) ?_
  apply local_bound (by linarith) (by linarith)
  refine le_trans (pow_le_pow_left₀ (by linarith) (show (j:ℝ)-h/2 ≤ d+4*w by linarith) 2) ?_
  exact hcost.trans (mul_le_mul_of_nonneg_left (by linarith) hb)

private theorem combined_lower {n m t : ℕ} {B : ℝ} {I J : Finset ℕ}
    (hn : 0 < n) (hm : 0 < m) (hI : √m/2 ≤ I.card) (hJ : √m/2 ≤ J.card)
    (hi : ∀ i ∈ I, exp (-16) / (2*√m) ≤ atom m i)
    (hj : ∀ j ∈ J, exp (-B) / (2*√n) ≤ atom (n-m) j)
    (hs : 16*((t:ℝ)-1)*√n < exp (-16-B)*m) :
    ((t:ℝ)-1)/√m < (∑ i ∈ I, atom m i) * (∑ j ∈ J, atom (n-m) j) := by
  have h₁ := card_nsmul_le_sum I _ _ hi
  have h₂ := card_nsmul_le_sum J _ _ hj
  rw [nsmul_eq_mul] at h₁ h₂
  have h₃ := (mul_le_mul_of_nonneg_right hI (by positivity)).trans h₁
  have h₄ := (mul_le_mul_of_nonneg_right hJ (by positivity)).trans h₂
  refine lt_of_lt_of_le ?_ (mul_le_mul h₃ h₄ (by positivity) (h₃.trans' (by positivity)))
  rw [sub_eq_add_neg (-16 : ℝ) B, exp_add] at hs
  field_simp
  nlinarith [congrArg (fun x : ℝ => exp (-16) * exp (-B) * x)
    (sq_sqrt (Nat.cast_nonneg (α := ℝ) m))]

theorem finite_loss (n m t k : ℕ) (d B : ℝ)
    (ht : 2 ≤ t) (htn : t ≤ n) (hmn : m ≤ n) (hc : ∃ r, m = t+2*r)
    (hm : 8 ≤ √m) (hmt : (t:ℝ)/2 < √m)
    (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hp : 0 < ((n:ℝ)-m)/2-d-4*√m)
    (hcost : (d+4*√m)^2 ≤ B*(((n:ℝ)-m)/2-d-4*√m))
    (hk : (coreSize n t + t)/2 ≤ k) (hk' : (k:ℝ) ≤ ((n:ℝ)+t)/2+d)
    (hs : 16*((t:ℝ)-1)*√n < exp (-16-B)*m) :
    ¬Wins n t k := by
  let C := univ.filter fun i : Fin n => i.val < m
  have he : C.card = m := by unfold C; rw [Fin.card_filter_val_lt, min_eq_right hmn]
  have hm' : 0 < m := by obtain ⟨r,hr⟩ := hc; omega
  have hsm : 8*√m ≤ m := by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨I,hI,hi⟩ := block ((m:ℝ)/2-2*√m) (√m) (by linarith) (by linarith)
  obtain ⟨J,hJ,hj⟩ := block (((n-m : ℕ):ℝ)/2+d+3*√m) (√m) (by positivity) (by linarith)
  apply loss C I J t k ht htn (by rwa [he]) hk
  · rw [he]
    intro i hi'
    have h₁ := (hi i hi').2
    have h₂ : 2*i+2 ≤ m+t := by
      exact_mod_cast (show 2*(i:ℝ)+2 ≤ m+t by linarith [(Nat.cast_nonneg (α := ℝ) t)])
    omega
  · intro i hi' j hj'
    have h₁ := (hi i hi').1
    have h₂ := (hj j hj').1
    rw [Nat.cast_sub hmn] at h₂
    exact_mod_cast (show (k:ℝ) < (i:ℝ)+j by linarith)
  · rw [he]
    refine combined_lower (by omega) hm' hI hJ ?_ ?_ hs
    · intro i hi'
      exact inner_bound hm (hi i hi').1 (by linarith [(hi i hi').2])
    · intro j hj'
      refine outer_bound (Nat.sub_le n m) (sqrt_nonneg m) hd hb ?_ ?_
        (hj j hj').1 (by linarith [(hj j hj').2])
      · rwa [Nat.cast_sub hmn]
      · rwa [Nat.cast_sub hmn]
end KatonaLower
