module

public import Joined.Mean.RowLikelihood
public import Joined.NodeDesignChoice

@[expose] public section

/-! The likelihood of one cell for the two kinds of weights: the logarithm of its sixth
moment is `O((αS)² + 1/S²)`, for the full and the marked weights alike. -/

open Finset Window WindowTree Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

/-- The sixth centered exponential moment of one cell likelihood is at most `exp V`. -/
def CellMoment {n : ℕ} (S : Row n) (w : Fin n → ℝ) (j i : ℕ) (V : ℝ) : Prop :=
  let ℓ := logCellLikelihood univ w j i
  (𝔼 π : Equiv.Perm (Fin n), Real.exp (6 * (ℓ (π • S) - 𝔼 π : Equiv.Perm (Fin n), ℓ (π • S)))) ≤
    Real.exp V

theorem CellMoment.mono {n : ℕ} {S : Row n} {w : Fin n → ℝ} {j i : ℕ} {V V' : ℝ}
    (h : CellMoment S w j i V) (hV : V ≤ V') : CellMoment S w j i V' :=
  le_trans h (Real.exp_le_exp.mpr hV)

/-- The general size bound: `lam` bounds the exchange rate, `E` the energy of the weights. -/
theorem cell_moment {n : ℕ} (S : Row n) (w : Fin n → ℝ) {ε osc lam E B : ℝ} {j i : ℕ}
    (hε : 0 < ε) (hosc : 0 ≤ osc) (hw : ∀ x, ε ≤ w x) (hwidth : ∀ x y, |w x - w y| ≤ osc)
    (hj : j + 1 ≤ n - S.card) (hi : i + 1 ≤ S.card)
    (hlam : 6 * (j / (ε * (((n - S.card : ℕ) : ℝ) - j)) + i / (ε * ((S.card : ℝ) - i))) ≤ lam)
    (hB : lam * osc ≤ B) (hE : ∑ x, (w x - 1)^2 ≤ E) :
    CellMoment S w j i (S.card * ((1 + Real.exp B + B) * (lam^2 * E / (n + 1 - S.card : ℕ)))) := by
  have h := cell_mgf S w ε osc 6 j i (by norm_num) hε hosc hw hwidth hj hi
  have hj' : (j:ℝ) < ((n - S.card : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hj)
  have hi' : (i:ℝ) < S.card := by exact_mod_cast (Nat.lt_of_succ_le hi)
  set L := 6 * (j / (ε * (((n - S.card : ℕ) : ℝ) - j)) + i / (ε * ((S.card : ℝ) - i)))
  have hL : 0 ≤ L := by
    have h₁ : 0 < ε * (((n - S.card : ℕ) : ℝ) - j) := mul_pos hε (sub_pos.mpr hj')
    have h₂ : 0 < ε * ((S.card : ℝ) - i) := mul_pos hε (sub_pos.mpr hi')
    positivity
  have hLB : L * osc ≤ B := (mul_le_mul_of_nonneg_right hlam hosc).trans hB
  have h0 : 0 ≤ L * osc := mul_nonneg hL hosc
  have hB₀ : 0 ≤ B := h0.trans hLB
  have hE₀ : 0 ≤ ∑ x, (w x - 1)^2 := sum_nonneg fun x _ => sq_nonneg _
  refine le_trans h (Real.exp_le_exp.mpr ?_)
  have hexp := Real.exp_le_exp.mpr hLB
  have hsq : L^2 ≤ lam^2 := pow_le_pow_left₀ hL hlam 2
  gcongr

private theorem rate_le {x ε lam D : ℝ} (hε : 0 < ε) (hD : 0 < D) (h : x ≤ lam*D) :
    x/(ε*D) ≤ lam/ε := by
  rw [div_le_div_iff₀ (mul_pos hε hD) hε]
  calc _ ≤ lam*D*ε := mul_le_mul_of_nonneg_right h hε.le
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **One cell of a design.** `j` designated labels outside the cell and `i` inside, with
`j` at most the total number and `i` at most the share of one row. -/
theorem design_cell (C β : ℝ) (hC : 0 ≤ C) (hβ : 0 < β) (_ : β ≤ 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {n r g a j i : ℕ} (S : Row n), 16 ≤ r → 96 ≤ g → 19*(r*g) ≤ 20*n →
      19*g ≤ 20*S.card → 20*S.card ≤ 21*g → j ≤ a → r*i ≤ 3*a+r →
      ∀ α s : ℝ, 0 ≤ α → α ≤ 1/36 → 1 ≤ s → (a:ℝ)+r ≤ α*(r*g) →
      ∀ w c : Fin n → ℝ, NodeWeights r g a s β w c → (∀ x, |c x| ≤ C) →
      ∑ x, c x^2 ≤ r*s^2 → CellMoment S w j i (R*((α*s)^2+(1/s)^2)) := by
  let B₁ := 48/36/β*(4*C)
  let B₂ := 72*C
  let R₁ := 9*(1+Real.exp B₁+B₁)*(48/β)^2
  let R₂ := 3*(1+Real.exp B₂+B₂)*72^2
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hR₁ : 0 ≤ R₁ := by positivity
  have hR₂ : 0 ≤ R₂ := by positivity
  refine ⟨R₁+R₂,by positivity,?_⟩
  intro n r g a j i S hr hg hn hS hS' hj hi α s hα hα' hs hsize w c hw hc hss
  have hrR : (16:ℝ) ≤ r := by exact_mod_cast hr
  have hgR : (96:ℝ) ≤ g := by exact_mod_cast hg
  have hnR : 19*((r:ℝ)*g) ≤ 20*n := by exact_mod_cast hn
  have hSR : 19*(g:ℝ) ≤ 20*S.card := by exact_mod_cast hS
  have hSR' : 20*(S.card:ℝ) ≤ 21*g := by exact_mod_cast hS'
  have hjR : (j:ℝ) ≤ a := by exact_mod_cast hj
  have hiR : (r:ℝ)*i ≤ 3*a+r := by exact_mod_cast hi
  have hrg : 16*(g:ℝ) ≤ r*g := mul_le_mul_of_nonneg_right hrR (by linarith)
  have hle : S.card ≤ n := by simpa using card_le_univ S
  have hsub : ((n-S.card:ℕ):ℝ) = n-S.card := by rw [Nat.cast_sub hle]
  have hi₃ : (i:ℝ) ≤ 3*α*g := by
    have : (r:ℝ)*i ≤ r*(3*α*g) := by
      calc _ ≤ 3*((a:ℝ)+r) := by linarith
        _ ≤ 3*(α*(r*g)) := by linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left this (by linarith)
  have hroom : (r*g:ℝ)*(4/5) ≤ (n:ℝ)-S.card := by linarith
  have hjg : (j:ℝ) ≤ α*(r*g) := by linarith
  have hαrg : α*(r*g:ℝ) ≤ (r*g)/36 := by
    linarith [mul_le_mul_of_nonneg_right hα' (by positivity : 0 ≤ (r*g:ℝ))]
  have hαg : α*(g:ℝ) ≤ g/36 := by
    linarith [mul_le_mul_of_nonneg_right hα' (by positivity : 0 ≤ (g:ℝ))]
  have hden : (r*g:ℝ)/2 ≤ ((n+1-S.card:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hj₁ : j+1 ≤ n-S.card := by
    have : (j:ℝ)+1 ≤ ((n-S.card:ℕ):ℝ) := by rw [hsub]; linarith
    exact_mod_cast this
  have hi₁ : i+1 ≤ S.card := by
    have : (i:ℝ)+1 ≤ S.card := by linarith
    exact_mod_cast this
  have hinv : 0 ≤ (1/s)^2 := sq_nonneg _
  have hsq : 0 ≤ (α*s)^2 := sq_nonneg _
  rcases hw with ⟨h₁,h₂⟩|⟨hm,u,hu,hdev,rfl⟩
  · simp only [Nat.cast_ofNat] at h₂
    have hwid (x y) : |w x-w y| ≤ 4*C := by
      have h := abs_sub (w x-1) (w y-1)
      rw [show w x-1-(w y-1) = w x-w y by ring] at h
      linarith [h₂ x,h₂ y,hc x,hc y]
    have hen : ∑ x,(w x-1)^2 ≤ 4*(r*s^2) := by
      calc _ ≤ ∑ x,4*c x^2 := sum_le_sum fun x _ => by
              have := pow_le_pow_left₀ (abs_nonneg _) (h₂ x) 2
              rw [sq_abs,mul_pow,sq_abs] at this
              linarith
        _ ≤ _ := by rw [← mul_sum]; linarith
    have hlam : 6*(j/(β*(((n-S.card:ℕ):ℝ)-j))+i/(β*((S.card:ℝ)-i))) ≤ 48*α/β := by
      have e₁ : (j:ℝ)/(β*(((n-S.card:ℕ):ℝ)-j)) ≤ 4*α/β := by
        have h₃ : (r*g:ℝ)/4 ≤ (n:ℝ)-S.card-j := by linarith
        rw [hsub]
        refine rate_le hβ (by linarith) ?_
        calc (j:ℝ) ≤ 4*α*((r*g:ℝ)/4) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
      have e₂ : (i:ℝ)/(β*((S.card:ℝ)-i)) ≤ 4*α/β := by
        have h₃ : (g:ℝ)*(3/4) ≤ (S.card:ℝ)-i := by linarith
        refine rate_le hβ (by linarith) ?_
        calc (i:ℝ) ≤ 4*α*(g*(3/4)) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
      calc _ ≤ 6*(4*α/β+4*α/β) := by linarith
        _ = _ := by ring
    refine (cell_moment S w hβ (by positivity) h₁ hwid hj₁ hi₁ hlam (B := B₁) ?_ hen).mono ?_
    · unfold B₁
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_div_iff_of_pos_right hβ]; linarith
    · have key : (S.card:ℝ)*((48*α/β)^2*(4*(r*s^2))/((n+1-S.card:ℕ):ℝ)) ≤ 9*(48/β)^2*(α*s)^2 := by
        have h₃ : (48*α/β)^2*(4*(r*s^2))/((n+1-S.card:ℕ):ℝ) ≤ (48*α/β)^2*(4*(r*s^2))/((r*g:ℝ)/2) := by
          gcongr
        have h₄ : (48*α/β)^2*(4*(r*s^2))/((r*g:ℝ)/2) = 8*(48/β)^2*(α*s)^2/g := by
          field_simp
          ring
        calc _ ≤ (21/20*g:ℝ)*(8*(48/β)^2*(α*s)^2/g) :=
              mul_le_mul (by linarith) (h₃.trans_eq h₄) (by positivity) (by positivity)
          _ = 42/5*((48/β)^2*(α*s)^2) := by field_simp; ring
          _ ≤ _ := by
            have : 0 ≤ (48/β)^2*(α*s)^2 := by positivity
            linarith
      have hF : 0 ≤ 1+Real.exp B₁+B₁ := by positivity
      calc _ = (1+Real.exp B₁+B₁)*((S.card:ℝ)*((48*α/β)^2*(4*(r*s^2))/((n+1-S.card:ℕ):ℝ))) := by ring
        _ ≤ (1+Real.exp B₁+B₁)*(9*(48/β)^2*(α*s)^2) := mul_le_mul_of_nonneg_left key hF
        _ = R₁*(α*s)^2 := by ring
        _ ≤ _ := by linarith [mul_nonneg hR₁ hinv,mul_nonneg hR₂ hinv,mul_nonneg hR₂ hsq]
  · have hmR : (a:ℝ) ≤ r := by exact_mod_cast hm
    have hs₀ : 0 < s := by linarith
    have hs2 : 1 ≤ s^2 := one_le_pow₀ hs
    have hi4 : (i:ℝ) ≤ 4 := by
      have : (r:ℝ)*i ≤ r*4 := by linarith
      exact le_of_mul_le_mul_left this (by linarith)
    have huC (x) : u x ≤ C := (hdev x).trans (hc x)
    have hwid (x y) : |(1+1/s^2*(g:ℝ)*u x)-(1+1/s^2*(g:ℝ)*u y)| ≤ 1/s^2*g*C := by
      rw [show (1+1/s^2*(g:ℝ)*u x)-(1+1/s^2*(g:ℝ)*u y) = 1/s^2*g*(u x-u y) by ring,abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1/s^2*(g:ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_le]
      constructor <;> linarith [hu x,hu y,huC x,huC y]
    have hen : ∑ x,((1+1/s^2*(g:ℝ)*u x)-1)^2 ≤ (1/s^2*g)^2*(r*s^2) := by
      calc _ ≤ ∑ x,(1/s^2*(g:ℝ))^2*c x^2 := sum_le_sum fun x _ => by
              have := pow_le_pow_left₀ (hu x) (hdev x) 2
              rw [sq_abs] at this
              calc _ = (1/s^2*(g:ℝ))^2*u x^2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hss (sq_nonneg _)
    have hlam : 6*(j/(1*(((n-S.card:ℕ):ℝ)-j))+i/(1*((S.card:ℝ)-i))) ≤ 72/g := by
      have e₁ : (j:ℝ)/(1*(((n-S.card:ℕ):ℝ)-j)) ≤ 4/g := by
        rw [hsub,one_mul,div_le_div_iff₀ (by linarith) (by linarith)]
        have := mul_le_mul_of_nonneg_right (hjR.trans hmR) (by linarith : 0 ≤ (g:ℝ))
        linarith
      have e₂ : (i:ℝ)/(1*((S.card:ℝ)-i)) ≤ 8/g := by
        rw [one_mul,div_le_div_iff₀ (by linarith) (by linarith)]
        have := mul_le_mul_of_nonneg_right hi4 (by linarith : 0 ≤ (g:ℝ))
        linarith
      calc _ ≤ 6*(4/(g:ℝ)+8/g) := by linarith
        _ = _ := by ring
    refine (cell_moment S _ one_pos (by positivity) (fun x => by
      have := hu x
      have : 0 ≤ 1/s^2*(g:ℝ)*u x := by positivity
      linarith) hwid hj₁ hi₁ hlam (B := B₂) ?_ hen).mono ?_
    · unfold B₂
      calc 72/(g:ℝ)*(1/s^2*g*C) = 72*C*(1/s^2) := by field_simp
        _ ≤ 72*C*1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr hs2) (by positivity)
        _ = _ := mul_one _
    · have key : (S.card:ℝ)*((72/(g:ℝ))^2*((1/s^2*g)^2*(r*s^2))/((n+1-S.card:ℕ):ℝ)) ≤ 3*72^2*(1/s)^2 := by
        have h₃ : (72/(g:ℝ))^2*((1/s^2*g)^2*(r*s^2))/((n+1-S.card:ℕ):ℝ) ≤
            (72/(g:ℝ))^2*((1/s^2*g)^2*(r*s^2))/((r*g:ℝ)/2) := by gcongr
        have h₄ : (72/(g:ℝ))^2*((1/s^2*g)^2*(r*s^2))/((r*g:ℝ)/2) = 2*72^2*(1/s)^2/g := by
          field_simp
        calc _ ≤ (21/20*g:ℝ)*(2*72^2*(1/s)^2/g) :=
              mul_le_mul (by linarith) (h₃.trans_eq h₄) (by positivity) (by positivity)
          _ = 21/10*(72^2*(1/s)^2) := by field_simp; ring
          _ ≤ _ := by linarith
      have hF : 0 ≤ 1+Real.exp B₂+B₂ := by positivity
      calc _ = (1+Real.exp B₂+B₂)*((S.card:ℝ)*((72/(g:ℝ))^2*((1/s^2*g)^2*(r*s^2))/((n+1-S.card:ℕ):ℝ))) := by ring
        _ ≤ (1+Real.exp B₂+B₂)*(3*72^2*(1/s)^2) := mul_le_mul_of_nonneg_left key hF
        _ = R₂*(1/s)^2 := by ring
        _ ≤ _ := by linarith [mul_nonneg hR₁ hinv,mul_nonneg hR₁ hsq,mul_nonneg hR₂ hsq]

end WindowMean
