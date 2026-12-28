module

public import Joined.Location.ClipScores
public import Joined.Location.Payment
public import Joined.Location.PrefixSaturation

@[expose] public section

namespace Location

open Finset

noncomputable def signedPrefixPayment {L : ℕ} (v : Fin L → ℝ) (r A B ρ : ℝ) (i : Fin L) : ℝ :=
  (B-A)/L+ρ*v i/r

private theorem centered_variance_from_constant {L : ℕ} (hL : 0 < L) (f : Fin L → ℝ) (c : ℝ) :
    (∑ j,(f j-(∑ k,f k)/(L:ℝ))^2) ≤ ∑ j,(f j-c)^2 := by
  classical
  let u (j : Fin L) := f j-c
  let m := (∑ j,u j)/(L:ℝ)
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hM : ((univ : Finset (Fin L)).card:ℝ)*m = ∑ j,u j := by
    simp only [m,card_univ,Fintype.card_fin]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hL'
  have he (j : Fin L) : u j-m = f j-(∑ k,f k)/(L:ℝ) := by
    unfold u m
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have h := centered_clip_displacement (univ : Finset (Fin L)) (fun _ => 0) u m (by simp) hM
  simpa only [sub_zero,he,u] using h

private theorem positive_part_payment_energy {L : ℕ} (hL : 0 < L) (r ρ c : ℝ)
    (hr : 0 < r) (v : Fin L → ℝ) :
    let p i := max 0 (c+ρ*v i/r)
    r*(∑ i,(p i-(∑ j,p j)/(L:ℝ))^2) ≤ ρ^2*((∑ i,(v i)^2)/r) := by
  intro p
  have he (i : Fin L) : |p i-max 0 c| ≤ |ρ*v i/r| := by
    unfold p
    simpa only [max_comm (0:ℝ),add_sub_cancel_left] using
      abs_max_sub_max_le_abs (c+ρ*v i/r) c 0
  calc
    _ ≤ r*(∑ i,(p i-max 0 c)^2) :=
      mul_le_mul_of_nonneg_left (centered_variance_from_constant hL p (max 0 c)) hr.le
    _ ≤ r*(∑ i,(ρ*v i/r)^2) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact sum_le_sum fun i _ => by
        rw [← sq_abs (p i-max 0 c),← sq_abs (ρ*v i/r)]
        exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (he i)
    _ = _ := by
      simp only [div_pow,mul_pow,← sum_div,← mul_sum]
      field_simp

/-- The residual masses of §19.1(2) can be topped up uniformly
exactly when all prefix budgets hold. -/
theorem additional_payment_weights {L : ℕ} (hL : 0 < L) (v : Fin L → ℝ) (hv : Monotone v)
    (hV : ∑ i,v i = 0) (r A B ρ : ℝ) (hr : 0 < r) (hA : 0 ≤ A)
    (hρ : 0 ≤ ρ)
    (hBudget : ∀ j : Fin L, let x := ((j.val+1:ℕ):ℝ)/L
      ρ*(-(∑ i ∈ univ.filter (fun i => i ≤ j),v i)/r) ≤ A*(1-x)+B*x) :
    ∃ a b : Fin L → ℝ, (∀ x, 0 ≤ a x ∧ 0 ≤ b x) ∧ Antitone a ∧ Monotone b ∧
      (∑ i,a i) = A ∧ (∑ i,b i) = B ∧
      (∀ x y, v x = v y → a x = a y ∧ b x = b y) ∧
      (∑ i,v i*(b i-a i)) = ρ*((∑ i,(v i)^2)/r) ∧
      r*(∑ i,(a i-A/L)^2) ≤ ρ^2*((∑ i,(v i)^2)/r) ∧
      r*(∑ i,(b i-B/L)^2) ≤ ρ^2*((∑ i,(v i)^2)/r) := by
  classical
  let w := signedPrefixPayment v r A B ρ
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hw : Monotone w := by
    intro x y hxy
    exact add_le_add (le_refl _) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hv hxy) hρ) hr.le)
  have htotal : (∑ i,w i) = B-A := by
    unfold w signedPrefixPayment
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,
      ← sum_div,← mul_sum,hV,mul_zero,zero_div,add_zero]
    field_simp
  have hPref (j : Fin L) : -(∑ i ∈ univ.filter (fun i => i ≤ j),w i) ≤ A := by
    let S : Finset (Fin L) := univ.filter (fun i => i ≤ j)
    have hCard : S.card = j.val+1 := by
      change (univ.filter (fun i : Fin L => i ≤ j)).card = _
      have h : univ.filter (fun i : Fin L => i ≤ j) = Iic j := by ext i; simp
      rw [h,Fin.card_Iic]
    have h := hBudget j
    let x := ((j.val+1:ℕ):ℝ)/L
    change ρ*(-(∑ i ∈ S,v i)/r) ≤ A*(1-x)+B*x at h
    have he : (∑ i ∈ S,w i) = (B-A)*x+ρ*(∑ i ∈ S,v i)/r := by
      unfold w signedPrefixPayment
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,hCard,← sum_div,← mul_sum]
      unfold x
      ring
    change -(∑ i ∈ S,w i) ≤ A
    rw [he]
    rw [neg_div, mul_neg, ← mul_div_assoc] at h
    nlinarith only [h]
  have h := (signed_weight_prefix_budgets w A B hw hA htotal).2 hPref
  let a₀ i := max 0 (-w i)
  let b₀ i := max 0 (w i)
  let a i := a₀ i+(A-(∑ j,a₀ j))/(L:ℝ)
  let b i := b₀ i+(B-(∑ j,b₀ j))/(L:ℝ)
  have h₁ : 0 ≤ A-(∑ j,a₀ j) := sub_nonneg.mpr h.1
  have h₂ : 0 ≤ B-(∑ j,b₀ j) := sub_nonneg.mpr h.2
  have hasum : (∑ i,a i) = A := by
    unfold a
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp
    ring
  have hbsum : (∑ i,b i) = B := by
    unfold b
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp
    ring
  refine ⟨a,b,fun x => ⟨add_nonneg (le_max_left _ _) (div_nonneg h₁ hL'.le),
    add_nonneg (le_max_left _ _) (div_nonneg h₂ hL'.le)⟩,
    fun x y hxy => add_le_add (max_le_max_left _ (neg_le_neg (hw hxy))) (le_refl _),
    fun x y hxy => add_le_add (max_le_max_left _ (hw hxy)) (le_refl _),
    hasum,hbsum,?_,?_,?_,?_⟩
  · intro x y he
    have hwe : w x = w y := by unfold w signedPrefixPayment; rw [he]
    unfold a b a₀ b₀
    rw [hwe]
    exact ⟨rfl,rfl⟩
  · let c := (B-(∑ j,b₀ j))/(L:ℝ)-(A-(∑ j,a₀ j))/(L:ℝ)+(B-A)/L
    have he (i : Fin L) : b i-a i = c+ρ*v i/r := by
      have h₃ : b₀ i-a₀ i = w i := by
        unfold a₀ b₀
        by_cases hi : 0 ≤ w i
        · rw [max_eq_right hi,max_eq_left (neg_nonpos.mpr hi),sub_zero]
        · have h' := le_of_not_ge hi
          rw [max_eq_left h',max_eq_right (neg_nonneg.mpr h'),zero_sub,neg_neg]
      unfold a b c
      rw [show b₀ i=w i+a₀ i by linarith only [h₃]]
      unfold w signedPrefixPayment
      ring
    simp only [he,mul_add,sum_add_distrib,← sum_mul,hV,zero_mul,zero_add]
    have hh (i : Fin L) : v i*(ρ*v i/r) = (ρ/r)*(v i)^2 := by ring
    simp only [hh,← mul_sum]
    ring
  · have he (i : Fin L) : a i-A/L = a₀ i-(∑ j,a₀ j)/(L:ℝ) := by unfold a; ring
    simp only [he]
    have h := positive_part_payment_energy hL r (-ρ) (-(B-A)/L) hr v
    dsimp only at h
    have he (i : Fin L) : a₀ i = max 0 (-(B-A)/L + -ρ*v i/r) := by
      unfold a₀ w signedPrefixPayment
      congr 1
      ring
    rw [← neg_sq ρ]
    simpa only [he] using h
  · have he (i : Fin L) : b i-B/L = b₀ i-(∑ j,b₀ j)/(L:ℝ) := by unfold b; ring
    simp only [he]
    exact positive_part_payment_energy hL r ρ ((B-A)/L) hr v

end Location
