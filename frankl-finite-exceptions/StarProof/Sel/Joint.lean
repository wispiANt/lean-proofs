module

public import StarProof.Part.Last
public import StarProof.Slices.Tails

@[expose] public section

open Finset
namespace Sel
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {U V C : Finset ℕ} {R : Finset ι} {d c l : ℕ}

/-- `StarProofLastStretch.exp_moment` with blocks of different sizes -/
theorem exp_moment {δ : ι → ℕ} {L : List ι} {ψ : ι → Finset ℕ → ℝ} (hc : c ≤ V.card) (hl : sz δ L ≤ c)
    (hψ : ∀ i ∈ L, Inc V (ψ i)) :
    avg V c (fun C => Real.exp ((L.map fun i => avg C (δ i) (ψ i)).sum)) ≤
      (L.map fun i => avg V (δ i) (fun A => Real.exp (ψ i A))).prod := by
  have h1 : avg V c (fun C => Real.exp ((L.map fun i => avg C (δ i) (ψ i)).sum)) ≤
      avg V c (fun C => pr (fun _ => 1) δ (fun i A => Real.exp (ψ i A)) L C) :=
    avg_mono fun C _ hCc => jensen (d := δ) ψ L C (by rw [hCc]; exact hl)
  refine h1.trans ?_
  have h2 := pr_tower δ (fun i A => Real.exp (ψ i A)) L V (V.card - c) (by omega)
  rw [avg_compl (by omega) (fun C => pr (fun _ => 1) δ (fun i A => Real.exp (ψ i A)) L C),
    show V.card - (V.card - c) = c by omega] at h2
  rw [h2]
  exact pr_le_inc L V (by omega) (fun _ _ _ => (Real.exp_pos _).le)
    fun i hi A hA x hx y hy hyA hxy => Real.exp_le_exp.mpr (hψ i hi A hA x hx y hy hyA hxy)

/-- the mean over the `a`-subsets of a set increases with the set -/
theorem sub_inc {h : Finset ℕ → ℝ} (hh : Inc V h) (a : ℕ) : Inc V (fun P => avg P a h) := by
  intro A hA x hx y hy hyA hxy
  have hxW : x ∉ A.erase x := notMem_erase _ _
  have hyW : y ∉ A.erase x := fun e => hyA (mem_of_mem_erase e)
  have hW : A.erase x ⊆ V := (erase_subset _ _).trans hA
  have hc := card_erase_add_one hx
  by_cases ha : a ≤ (A.erase x).card + 1
  · have := Parts.swap hxW hyW (Parts.inc_pair hh (hA hx) hy hW hxW hyW hxy) ha
    rwa [insert_erase hx] at this
  · have e : ∀ B : Finset ℕ, B.card < a → avg B a h = 0 := fun B hB => by
      unfold avg; rw [powersetCard_eq_empty.mpr hB]; simp
    simp only
    rw [e _ (by omega), e _ (by rw [card_insert_of_notMem hyW]; omega)]

/-- one full block: `f` missing, `y` the missing share with the last point -/
theorem factor {θ φ f y : ℝ} (hφ : 0 ≤ φ) (hθ : 0 ≤ θ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (θ * f - φ * (1 - y)) ≤ 1 + (Real.exp θ - 1) * f - (1 - Real.exp (-φ)) * (1 - y) := by
  have h1 := exp_chord (θ := θ) hf0 hf1
  have h2 := exp_chord (θ := -φ) (y := 1 - y) (by linarith) (by linarith)
  have h3 : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
  have h4 : 0 ≤ 1 - Real.exp (-φ) := by
    have : Real.exp (-φ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
  have h5 := mul_le_mul h1 h2 (Real.exp_pos _).le (by have := mul_nonneg h3 hf0; linarith)
  have h6 := mul_nonneg (mul_nonneg h3 hf0) (mul_nonneg h4 (by linarith : 0 ≤ 1 - y))
  linarith

/-- **(3)**, without the event -/
theorem joint (hl : 2 ≤ l) (hRl : R.card = l) (hd : 1 ≤ d) (hc : c + 1 = l * d) (hcU : c ≤ U.card)
    {f h : ι → Finset ℕ → ℝ} (hf0 : ∀ i A, 0 ≤ f i A) (hf1 : ∀ i A, f i A ≤ 1) (hh0 : ∀ i A, 0 ≤ h i A)
    (hh1 : ∀ i A, h i A ≤ 1) (hfi : ∀ i ∈ R, Inc U (f i)) (hhi : ∀ i ∈ R, Inc U (h i)) {θ φ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    avg U c (fun C => Real.exp (θ * (((l:ℝ)-1)/l * ∑ i ∈ R, avg C d (f i)) - φ * ∑ i ∈ R, (1 - avg C (d-1) (h i)))) ≤
      Real.exp ((Real.exp θ - 1) * ∑ i ∈ R, avg U d (f i) - (1 - Real.exp (-φ)) * ∑ i ∈ R, (1 - avg U (d-1) (h i))) := by
  classical
  have hl0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hT0 : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
  have h2d : 2 * d ≤ l * d := Nat.mul_le_mul_right _ hl
  have hdc : d ≤ c := by omega
  set B := Real.exp ((Real.exp θ - 1) * ∑ i ∈ R, avg U d (f i) - (1 - Real.exp (-φ)) * ∑ i ∈ R, (1 - avg U (d-1) (h i))) with hB
  -- the short block is `j`
  set Y : ι → Finset ℕ → ℝ := fun j C => ∑ i ∈ R, (if i = j then 0 else θ * avg C d (f i)) - φ * ∑ i ∈ R, (1 - avg C (d-1) (h i)) with hY
  have key : ∀ j ∈ R, avg U c (fun C => Real.exp (Y j C)) ≤ B := by
    intro j hj
    set δ : ι → ℕ := fun i => if i = j then d - 1 else d with hδ
    set ψ : ι → Finset ℕ → ℝ := fun i P => if i = j then -(φ * (1 - h i P)) else θ * f i P - φ * (1 - avg P (d-1) (h i)) with hψ
    have hsz : sz δ R.toList = c := by
      have e1 : sz δ R.toList = ∑ i ∈ R, δ i := by unfold sz; exact sum_map_toList R δ
      have e2 : ∑ i ∈ R, δ i + 1 = R.card * d := by
        rw [← add_sum_erase _ _ hj, sum_congr rfl fun i hi => (by simp [hδ, (mem_erase.mp hi).1] : δ i = d), sum_const,
          card_erase_of_mem hj, hRl]
        obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l-1, by omega⟩
        simp only [hδ, ite_true, smul_eq_mul, Nat.add_sub_cancel, Nat.add_mul]; omega
      rw [e1]; rw [hRl] at e2; omega
    have h1 := exp_moment (V := U) (c := c) (δ := δ) (L := R.toList) (ψ := ψ) hcU hsz.le fun i hi => by
      have hiR := mem_toList.mp hi
      intro A hA x hx y hy hyA hxy
      have a1 := hhi i hiR A hA x hx y hy hyA hxy
      have a2 := hfi i hiR A hA x hx y hy hyA hxy
      have a3 := sub_inc (hhi i hiR) (d-1) A hA x hx y hy hyA hxy
      simp only [hψ]
      split_ifs
      · nlinarith
      · simp only at a3; nlinarith
    simp only [sum_map_toList, prod_map_toList] at h1
    have e : ∀ C ⊆ U, C.card = c → ∑ i ∈ R, avg C (δ i) (ψ i) = Y j C := by
      intro C _ hCc
      simp only [hY]
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · simp only [hδ, hψ, hij, ite_true]
        rw [avg_congr (g := fun P => (-φ) * (1 - h j P)) fun _ _ _ => by ring, avg_mul_left, avg_sub, avg_const (by omega)]
        ring
      · simp only [hδ, hψ, hij, ite_false]
        rw [avg_sub, avg_mul_left, avg_mul_left, avg_sub, avg_const (by omega), avg_tower (by omega) (by omega)]
    rw [avg_congr fun C hC hCc => by rw [e C hC hCc]] at h1
    refine h1.trans ?_
    rw [hB, mul_sum, mul_sum, ← sum_sub_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => avg_nonneg fun _ _ _ => (Real.exp_pos _).le) fun i _ => ?_
    have hx0 : 0 ≤ avg U d (f i) := avg_nonneg fun _ _ _ => hf0 i _
    by_cases hij : i = j
    · simp only [hδ, hψ, hij, ite_true]
      have h2 : avg U (d-1) (fun A => Real.exp (-(φ * (1 - h j A)))) ≤
          avg U (d-1) (fun A => 1 + (Real.exp (-φ) - 1) * (1 - h j A)) := by
        refine avg_mono fun A _ _ => ?_
        have := exp_chord (θ := -φ) (y := 1 - h j A) (by linarith [hh1 j A]) (by linarith [hh0 j A])
        rwa [neg_mul] at this
      rw [avg_add, avg_const (by omega), avg_mul_left, avg_sub, avg_const (by omega)] at h2
      subst hij
      refine h2.trans (le_trans ?_ (Real.add_one_le_exp _))
      have := mul_nonneg hT0 hx0
      linarith
    · simp only [hδ, hψ, hij, ite_false]
      have h2 : avg U d (fun A => Real.exp (θ * f i A - φ * (1 - avg A (d-1) (h i)))) ≤
          avg U d (fun A => 1 + (Real.exp θ - 1) * f i A - (1 - Real.exp (-φ)) * (1 - avg A (d-1) (h i))) := by
        refine avg_mono fun A _ hAc => factor hφ hθ (hf0 i A) (hf1 i A) (avg_nonneg fun _ _ _ => hh0 i _)
          (avg_le (by omega) fun _ _ _ => hh1 i _)
      rw [avg_sub, avg_add, avg_const (by omega), avg_mul_left, avg_mul_left, avg_sub, avg_const (by omega),
        avg_tower (by omega) (by omega)] at h2
      refine h2.trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
      ring
  -- average over the short index
  have hconv : ∀ C, Real.exp (θ * (((l:ℝ)-1)/l * ∑ i ∈ R, avg C d (f i)) - φ * ∑ i ∈ R, (1 - avg C (d-1) (h i))) ≤
      ∑ j ∈ R, (1/(l:ℝ)) * Real.exp (Y j C) := by
    intro C
    have h1 := convexOn_exp.map_sum_le (t := R) (w := fun _ => 1/(l:ℝ)) (p := fun j => Y j C) (fun _ _ => by positivity)
      (by rw [sum_const, hRl, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [← mul_sum]
    have e1 : ∑ j ∈ R, ∑ i ∈ R, (if i = j then 0 else θ * avg C d (f i)) = ((l:ℝ) - 1) * (θ * ∑ i ∈ R, avg C d (f i)) := by
      have e2 : ∀ j ∈ R, ∑ i ∈ R, (if i = j then 0 else θ * avg C d (f i)) = θ * ∑ i ∈ R, avg C d (f i) - θ * avg C d (f j) := by
        intro j hj
        rw [mul_sum, ← add_sum_erase _ _ hj, ← add_sum_erase _ (fun i => θ * avg C d (f i)) hj, ite_eq_left rfl,
          sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1]
        ring
      rw [sum_congr rfl e2, sum_sub_distrib, sum_const, hRl, nsmul_eq_mul, ← mul_sum]; ring
    have e3 : ∑ j ∈ R, Y j C = ((l:ℝ) - 1) * (θ * ∑ i ∈ R, avg C d (f i)) - l * (φ * ∑ i ∈ R, (1 - avg C (d-1) (h i))) := by
      rw [← e1, ← hRl, ← nsmul_eq_mul (R.card), ← sum_const, ← sum_sub_distrib]
    rw [e3]; field_simp
  refine (avg_mono fun C _ _ => hconv C).trans ?_
  rw [avg_sum]
  refine (sum_le_sum fun j hj => ?_).trans_eq (?_ : ∑ j ∈ R, (1/(l:ℝ)) * B = B)
  · rw [avg_mul_left]; exact mul_le_mul_of_nonneg_left (key j hj) (by positivity)
  · rw [sum_const, hRl, nsmul_eq_mul]; field_simp

end Sel
