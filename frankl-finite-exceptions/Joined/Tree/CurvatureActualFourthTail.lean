module

public import Joined.Tree.CurvatureConditionalJumpTail
public import Joined.Tree.CurvaturePositionalPairing
public import Joined.Tree.ExchangeTail

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem curvature_positional_cubic_expect {Ω : Type*} [Fintype Ω]
    (Z Z₁ Δ : Ω → ℝ) (u κ V : ℝ) (hu : 0 < u) (hκ : 0 < κ)
    (hstep : ∀ x, |Δ x| ≤ u/2)
    (hid : (2*κ)*(𝔼 x : Ω, Z₁ x*(max 0 (Z x-u))^3) =
      𝔼 x : Ω, Δ x*((max 0 (Z x+Δ x-u))^3-(max 0 (Z x-u))^3))
    (hcond : (𝔼 x : Ω, (Δ x)^2*(if u/2 < Z x then (Z x)^2 else 0)) ≤ V) :
    (𝔼 x : Ω, Z₁ x*(max 0 (Z x-u))^3) ≤ 6*V/κ := by
  have hB (x : Ω) : Δ x*((max 0 (Z x+Δ x-u))^3-(max 0 (Z x-u))^3) ≤
      12*((Δ x)^2*(if u/2 < Z x then (Z x)^2 else 0)) := by
    have hx := mul_le_mul_of_nonneg_left (cubic_step_bound (Z x) (Δ x) u hu (hstep x))
      (abs_nonneg (Δ x))
    calc
      _ ≤ |Δ x*((max 0 (Z x+Δ x-u))^3-(max 0 (Z x-u))^3)| := le_abs_self _
      _ ≤ |Δ x| * (12* |Δ x| * (if u/2 < Z x then (Z x)^2 else 0)) := by rw [abs_mul]; exact hx
      _ = _ := by
        rw [show |Δ x| * (12* |Δ x| * (if u/2 < Z x then (Z x)^2 else 0)) =
          12*(|Δ x|^2*(if u/2 < Z x then (Z x)^2 else 0)) by ring,sq_abs]
  have hBound : (𝔼 x : Ω, 12*((Δ x)^2*(if u/2 < Z x then (Z x)^2 else 0))) ≤ 12*V := by
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left hcond (by norm_num : (0 : ℝ) ≤ 12)
  have h := (expect_le_expect (fun x _ => hB x)).trans hBound
  rw [← hid] at h
  apply (le_div_iff₀ hκ).mpr
  linarith

/-- The positive cubic exchange test for the first actual part.
The conditional drift scale cancels against its jump variance. -/
theorem curvature_part_cubic_tail {n N k : ℕ} {A : Row n} (hA : A ∈ slice n k)
    (B : Row N) (hk : 0 < k) (hkn : k < n)
    (s t : Fin n) (hs : s ∈ A) (ht : t ∉ A)
    (c : Fin n → ℝ) (d : Fin N → ℝ) (hc : Centered c)
    (M m u : ℝ) (hM : 0 ≤ M) (hB : ∀ x, |c x| ≤ M)
    (T : Equiv.Perm (Fin n) × Equiv.Perm (Fin N) → ℝ) (hT : ∀ p, |T p-m| ≤ 2*M)
    (hu : 0 < u) (hu' : 40*M ≤ u) :
    let Ω := Equiv.Perm (Fin n) × Equiv.Perm (Fin N)
    let Z₁ (p : Ω) := score c (p.1 • A)
    let Z₂ (p : Ω) := score d (p.2 • B)
    let Z (p : Ω) := Z₁ p+Z₂ p
    (𝔼 p : Ω, Z₁ p*(max 0 (Z p-u))^3) ≤
      108*(𝔼 p : Ω, (T p-m-Z p)^2)*(𝔼 p : Ω, (Z₁ p)^2) := by
  intro Ω Z₁ Z₂ Z
  let κ := (n : ℝ)/(k*((n : ℝ)-k))
  let Δ (p : Ω) := c (p.1 t)-c (p.1 s)
  let H (z : ℝ) := (max 0 (z-u))^3
  let R := 𝔼 p : Ω, (T p-m-Z p)^2
  let E := 𝔼 p : Ω, (Δ p)^2
  let V := 𝔼 p : Ω, (Z₁ p)^2
  have hκ : 0 < κ := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
    exact div_pos hn (mul_pos hk' (sub_pos.mpr hkn'))
  have hswap (F : Ω → ℝ) : (𝔼 p : Ω, F p) =
      𝔼 q : Equiv.Perm (Fin N), 𝔼 p : Equiv.Perm (Fin n), F (p,q) := by
    dsimp only [Ω]
    rw [← univ_product_univ,expect_product]
    exact expect_comm _ _ _
  have hjump : E = (2*κ)*V := by
    change (𝔼 p : Ω, (Δ p)^2) = (2*κ)*(𝔼 p : Ω, (Z₁ p)^2)
    rw [hswap (fun p => (Δ p)^2),hswap (fun p => (Z₁ p)^2)]
    simp only [Δ,Z₁,Fintype.expect_const]
    exact curvature_positional_jump_square hA hk hkn s t hs ht c hc
  have hid : (2*κ)*(𝔼 p : Ω, Z₁ p*H (Z p)) =
      𝔼 p : Ω, Δ p*(H (Z p+Δ p)-H (Z p)) := by
    rw [hswap (fun p => Z₁ p*H (Z p)),hswap (fun p => Δ p*(H (Z p+Δ p)-H (Z p))),mul_expect]
    refine expect_congr rfl fun q _ => ?_
    have hp := curvature_positional_pairing hA hk hkn s t hs ht c hc (score d (q • B)) H
    dsimp only at hp
    rw [mul_comm]
    exact (eq_div_iff (by positivity : 2*κ ≠ 0)).mp hp
  have hs' (p : Ω) : |Δ p| ≤ u/2 := (abs_sub _ _).trans (by linarith only [hB (p.1 t),hB (p.1 s),hu',hM])
  have hQ : (𝔼 p : Ω, (Δ p)^2*(if u/2 < Z p then (Z p)^2 else 0)) ≤ 9*R*E :=
    curvature_part_jump_tail A B c d M m (u/2) hM hB s t (fun h => ht (h ▸ hs)) T hT
      (by linarith only [hu'])
  refine (curvature_positional_cubic_expect Z Z₁ Δ u κ (9*R*E) hu hκ hs' hid hQ).trans_eq ?_
  rw [hjump]
  field_simp
  <;> ring

end WindowTree

namespace WindowTree

/-- Apply the cubic test in both parts of the actual central-order
experiment. No comparison of the two population sizes is used. -/
theorem curvature_product_cubic_tail {n N k l : ℕ} {A : Row n} {B : Row N}
    (hA : A ∈ slice n k) (hB : B ∈ slice N l) (hk : 0 < k) (hkn : k < n)
    (hl : 0 < l) (hlN : l < N) (c : Fin n → ℝ) (d : Fin N → ℝ)
    (hc : Centered c) (hd : Centered d) (M m u : ℝ) (hM : 0 ≤ M)
    (hcM : ∀ x, |c x| ≤ M) (hdM : ∀ y, |d y| ≤ M)
    (T : Equiv.Perm (Fin n) × Equiv.Perm (Fin N) → ℝ) (hT : ∀ p, |T p-m| ≤ 2*M)
    (hu : 0 < u) (hu' : 40*M ≤ u) :
    let Ω := Equiv.Perm (Fin n) × Equiv.Perm (Fin N)
    let Z₁ (p : Ω) := score c (p.1 • A)
    let Z₂ (p : Ω) := score d (p.2 • B)
    let Z (p : Ω) := Z₁ p+Z₂ p
    (𝔼 p : Ω, Z p*(max 0 (Z p-u))^3) ≤
      108*(𝔼 p : Ω, (T p-m-Z p)^2)*((𝔼 p : Ω, (Z₁ p)^2)+(𝔼 p : Ω, (Z₂ p)^2)) := by
  intro Ω Z₁ Z₂ Z
  have hneA : A.Nonempty := card_pos.mp ((mem_powersetCard.mp hA).2.symm ▸ hk)
  have hneB : B.Nonempty := card_pos.mp ((mem_powersetCard.mp hB).2.symm ▸ hl)
  have hneAc : Aᶜ.Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin,(mem_powersetCard.mp hA).2]
    omega
  have hneBc : Bᶜ.Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin,(mem_powersetCard.mp hB).2]
    omega
  obtain ⟨s,hs⟩ := hneA
  obtain ⟨t,ht⟩ := hneAc
  obtain ⟨x,hx⟩ := hneB
  obtain ⟨y,hy⟩ := hneBc
  have h₁ := curvature_part_cubic_tail hA B hk hkn s t hs (mem_compl.mp ht) c d hc
    M m u hM hcM T hT hu hu'
  have h₂ := curvature_part_cubic_tail hB A hl hlN x y hx (mem_compl.mp hy) d c hd
    M m u hM hdM (fun p => T p.swap) (fun p => hT p.swap) hu hu'
  let H (q : ℝ) := (max 0 (q-u))^3
  have hSwap (F : Ω → ℝ) :
      (𝔼 p : Equiv.Perm (Fin N) × Equiv.Perm (Fin n), F p.swap) = 𝔼 p : Ω, F p :=
    expect_equiv (Equiv.prodComm _ _) (by simp) (fun _ _ => rfl)
  have h₂' : (𝔼 p : Ω, Z₂ p*H (Z p)) ≤
      108*(𝔼 p : Ω, (T p-m-Z p)^2)*(𝔼 p : Ω, (Z₂ p)^2) := by
    rw [← hSwap (fun p => Z₂ p*H (Z p)),← hSwap (fun p => (T p-m-Z p)^2),
      ← hSwap (fun p => (Z₂ p)^2)]
    simpa only [Z,Z₁,Z₂,H,Prod.fst_swap,Prod.snd_swap,add_comm (score c _)] using h₂
  have he : (𝔼 p : Ω, Z p*H (Z p)) =
      (𝔼 p : Ω, Z₁ p*H (Z p))+(𝔼 p : Ω, Z₂ p*H (Z p)) := by
    rw [← expect_add_distrib]
    exact expect_congr rfl fun p _ => by dsimp only [Z]; ring
  rw [show (𝔼 p : Ω, Z p*(max 0 (Z p-u))^3) = _ from he,mul_add]
  exact add_le_add h₁ h₂'

/-- The actual fourth tail of the centered two-part score. -/
theorem curvature_actual_score_fourth_tail {n N k l : ℕ} {A : Row n} {B : Row N}
    (hA : A ∈ slice n k) (hB : B ∈ slice N l) (hk : 0 < k) (hkn : k < n)
    (hl : 0 < l) (hlN : l < N) (c : Fin n → ℝ) (d : Fin N → ℝ)
    (hc : Centered c) (hd : Centered d) (M m u : ℝ) (hM : 0 ≤ M)
    (hcM : ∀ x, |c x| ≤ M) (hdM : ∀ y, |d y| ≤ M)
    (T : Equiv.Perm (Fin n) × Equiv.Perm (Fin N) → ℝ) (hT : ∀ p, |T p-m| ≤ 2*M)
    (hu : 0 < u) (hu' : 40*M ≤ u) :
    let Ω := Equiv.Perm (Fin n) × Equiv.Perm (Fin N)
    let Z₁ (p : Ω) := score c (p.1 • A)
    let Z₂ (p : Ω) := score d (p.2 • B)
    let Z (p : Ω) := Z₁ p+Z₂ p
    (𝔼 p : Ω, if 2*u < |Z p| then (Z p)^4 else 0) ≤
      1728*(𝔼 p : Ω, (T p-m-Z p)^2)*((𝔼 p : Ω, (Z₁ p)^2)+(𝔼 p : Ω, (Z₂ p)^2)) := by
  classical
  intro Ω Z₁ Z₂ Z
  let W := 108*(𝔼 p : Ω, (T p-m-Z p)^2)*((𝔼 p : Ω, (Z₁ p)^2)+(𝔼 p : Ω, (Z₂ p)^2))
  have hplus : (𝔼 p : Ω, Z p*(max 0 (Z p-u))^3) ≤ W :=
    curvature_product_cubic_tail hA hB hk hkn hl hlN c d hc hd M m u hM hcM hdM T hT hu hu'
  have hNc : Centered (fun x => -c x) := by rw [Centered,sum_neg_distrib,show ∑ x,c x = 0 from hc,neg_zero]
  have hNd : Centered (fun y => -d y) := by rw [Centered,sum_neg_distrib,show ∑ x,d x = 0 from hd,neg_zero]
  have hminus : (𝔼 p : Ω, (-Z p)*(max 0 (-Z p-u))^3) ≤ W := by
    have H := curvature_product_cubic_tail hA hB hk hkn hl hlN (fun x => -c x) (fun y => -d y)
      hNc hNd M (-m) u hM (fun x => by simpa only [abs_neg] using hcM x)
      (fun y => by simpa only [abs_neg] using hdM y) (fun p => -T p)
      (fun p => by rw [show -T p - -m = -(T p-m) by ring,abs_neg]; exact hT p) hu hu'
    have hZ (p : Ω) : score (fun x => -c x) (p.1 • A)+score (fun y => -d y) (p.2 • B) = -Z p := by
      simp only [Z,Z₁,Z₂,score,sum_neg_distrib,neg_add]
    have hZ₁ (p : Ω) : score (fun x => -c x) (p.1 • A) = -Z₁ p := by
      simp only [Z₁,score,sum_neg_distrib]
    have hZ₂ (p : Ω) : score (fun y => -d y) (p.2 • B) = -Z₂ p := by
      simp only [Z₂,score,sum_neg_distrib]
    dsimp only at H
    simp only [hZ₁,hZ₂,← neg_add,neg_sq] at H
    change (𝔼 p : Ω, (-Z p)*(max 0 (-Z p-u))^3) ≤
      108*(𝔼 p : Ω, (-T p - -m - -Z p)^2)*((𝔼 p : Ω, (Z₁ p)^2)+(𝔼 p : Ω, (Z₂ p)^2)) at H
    have hn (p : Ω) : -T p - -m - -Z p = -(T p-m-Z p) := by ring
    simpa only [hn,neg_sq,W] using H
  let w (_ : Ω) := (Fintype.card Ω : ℝ)⁻¹
  have hW (F : Ω → ℝ) : (∑ x, w x*F x) = 𝔼 x : Ω, F x := by
    rw [expect_eq_sum_div_card,card_univ,div_eq_inv_mul,mul_sum]
  have H := curvature_fourth_tail univ w Z u W W hu.le (fun _ _ => by positivity)
    (by rw [hW]; exact hplus) (by rw [hW]; exact hminus)
  rw [hW] at H
  exact H.trans_eq (by dsimp only [W]; ring)

end WindowTree
