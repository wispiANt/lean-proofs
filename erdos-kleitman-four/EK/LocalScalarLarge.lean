module

public import EK.LocalScalar

@[expose] public section


open Finset EMC EMC.Cert
noncomputable section
namespace EK.LocalSpec
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

private theorem large_data (hk : 64 ≤ k) :
    b k < 1 ∧ ceilingD k < 2/3 ∧ top k < 1/2 ∧
    (C k-ρ k)/gap k < 1 ∧ N k*D k < 2 := by
  obtain ⟨hr,hc,hc',hg,_⟩ := rho_bounds (by omega : 3 ≤ k)
  have hx : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hx' : 0 < (k:ℝ) := by linarith
  obtain ⟨hp,hp',h₂,h₀⟩ := p_bounds hx'
  have hn : 193 ≤ N k := by unfold N; linarith
  have hn₀ : 0 < N k := by linarith
  have hb₀ : 0 < b k := by unfold b; exact one_div_pos.mpr (mul_pos (by positivity) (by linarith))
  have hb : N k * b k < 6 := by
    have hh : ρ k < 1/2 := by unfold ρ; field_simp; linarith
    have hc₀ : C k < 5/6 := by unfold C; linarith
    have hh' : 0 < 1 - C k := by linarith
    unfold b N
    field_simp
    linarith
  have hb' : b k < 1/30 := by nlinarith
  have ht : top k < 35/100 := by unfold top D; linarith
  have hu : t k < 1/3 := by
    have h1 : 0 < (k:ℝ)*2-1 := by linarith
    have h2 : 0 < 2*(k:ℝ)-1 := by linarith
    unfold t d
    field_simp
    nlinarith
  have hv : (C k-ρ k)/gap k < 1 := by
    rw [div_lt_one hg]
    unfold C gap
    nlinarith
  refine ⟨by linarith, ?_, by linarith, hv, by unfold D; linarith⟩
  have hi : 1/N k < 1/100 := (div_lt_iff₀ hn₀).mpr (by linarith)
  have hi' : 0 < 1/N k := by positivity
  have h₁ : 0 < N k - 1 := by linarith
  have h₃ : 0 < 1/(N k - 1) := by positivity
  have h₄ : (1-2*p₁ k)/(N k - 1) < 1 := (div_lt_one h₁).mpr (by linarith)
  have h₅ : (1-1/(N k-1))*(C k-ρ k)/gap k + (1-2*p₁ k)/(N k-1) < 2 := by
    rw [mul_div_assoc]
    linarith only [mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hc.le) hg.le)
      (by linarith : 1-1/(N k-1) ≤ 1), h₄,hv]
  have hl : low k < 1/4 := by
    unfold low
    rw [div_lt_iff₀ h₀,div_lt_iff₀ (by linarith : 0 < 1-b k)]
    refine lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₅ hb₀) hp) ?_
    nlinarith [mul_lt_mul_of_pos_right hp' hb₀,
      mul_lt_mul_of_pos_right h₂ (by linarith : 0 < 1-b k)]
  unfold ceilingD
  rw [max_lt_iff,div_lt_iff₀ (by linarith : 0 < 1-1/N k),
    div_lt_iff₀ (by linarith : 0 < 1-p₁ k)]
  constructor <;> linarith

private theorem small_coeff {n P u q x : ℝ} (hn : 193 ≤ n) (hp : 2/9 < P)
    (hu : 0 ≤ u) (hu' : u < 2/3) (hq : n*q < 2) (hq' : 0 ≤ q)
    (hs : n*P*(u*(1-u)) ≤ (n-2)*q+x*(1-x)) : u < 12/n := by
  have hn₀ : 0 < n := by linarith
  have h : n*(u*(1-u)) < 81/8 := by
    linarith only [mul_le_mul_of_nonneg_right hp.le
      (show 0 ≤ n*(u*(1-u)) from mul_nonneg hn₀.le (mul_nonneg hu (by linarith))),
      hs,hq,hq',sq_nonneg (x-1/2)]
  have hu₀ : u < 1/10 := by
    by_contra! h₀
    have h₁ : 9/100 ≤ u*(1-u) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (show 0 ≤ 9/10-u by linarith)]
    linarith only [h,mul_le_mul hn h₁ (by norm_num) hn₀.le]
  rw [lt_div_iff₀ hn₀]
  linarith only [h,mul_nonneg (mul_nonneg hn₀.le hu) (sub_nonneg.mpr hu₀.le)]

/-- Local supersaturation in the entire large range, without a shift hypothesis. -/
theorem large_case (hk : 64 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) :
    C k * (z k G - p₁ k) ≤ J k G := by
  by_contra! hf
  have hk' : 3 ≤ k := by omega
  have h := failure hk' hn hg hf
  have hx : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hx' : 0 < (k:ℝ) := by linarith
  have hn' : 193 ≤ N k := by unfold N; linarith
  have hn₀ : 0 < N k := by linarith
  obtain ⟨hr,hr',hp,hp'⟩ := p_bounds hx'
  obtain ⟨hb,hd,ht,hg',hD⟩ := large_data hk
  have hw : N k * ω k G < 2 := by
    refine lt_trans (mul_lt_mul_of_pos_left ?_ hn₀) hD
    exact (quad_bound hk' h).trans_lt ((mul_lt_of_lt_one_right h.pos hg').trans h.small)
  have h₀ : 0 ≤ ω k G := Spec.nonneg _ _
  have hi (i : α) : |coeff k G i| < 12/N k :=
    small_coeff hn' hp (abs_nonneg _) (coarse hk' hn hg h hb hd i) hw h₀ (S_rewrite hk' hn hg i)
  have hs : N k*(∑ i, coeff k G i^2) ≤ 144 := by
    have hsum : (∑ i, coeff k G i^2) ≤ ∑ _i : α, (12/N k)^2 :=
      sum_le_sum (fun i _ => sq_le_sq.mpr ((hi i).le.trans (le_abs_self _)))
    refine (mul_le_mul_of_nonneg_left hsum hn₀.le).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,hn]
    push_cast
    change N k*(N k*(12/N k)^2) ≤ 144
    field_simp
    norm_num
  have hvar : p₁ k*(1-p₁ k) ≤ z k G*(1-z k G) := by
    have ht' : z k G < top k := by unfold top; linarith only [h.small]
    nlinarith only [mul_nonneg h.pos.le (show 0 ≤ 1-z k G-p₁ k by linarith)]
  have hid : N k*(p₁ k*(1-p₁ k)) = p k*(N k-1) := by
    unfold N p p₁
    field_simp
    ring
  have hv := variance hk' hn hg
  rw [sum_sq hn hk'] at hv
  linarith only [hw,hid,mul_le_mul_of_nonneg_left hs hp'.le,
    mul_le_mul_of_nonneg_left hvar hn₀.le,congrArg (fun v => N k * v) hv,
    mul_le_mul (show (48:ℝ) ≤ N k-145 by linarith) hp.le (by norm_num) (by linarith)]

end EK.LocalSpec
